"""Regenerate and independently verify the LRAT proof for each anchored case."""
import argparse
import concurrent.futures
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path
from cnf import build


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def certify(n,k,d,faces,reduced,existing):
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        cnf=root/'problem.cnf'
        proof=root/'proof.lrat'
        if existing is None:
            formula=build(n,True,faces,True,reduce=reduced,anchor=(k,d))
            formula.write(cnf)
        else:
            cnf=existing/f'{n}-{k}-{d}.cnf'
        with (root/'solver.log').open('w') as out:
            result=subprocess.run(['cadical','--lrat','--no-binary',str(cnf),str(proof)],stdout=out,stderr=subprocess.STDOUT)
        if result.returncode!=20:
            raise RuntimeError(f'Case {n},{k},{d} did not refute')
        checked=subprocess.run(['lean','--run',str(Path(__file__).resolve().parent/'CheckLRAT.lean'),str(cnf),str(proof)],capture_output=True,text=True,check=True)
        with cnf.open() as stream:
            _,_,variables,clauses=stream.readline().split()
        return {'dimension':n,'length':k,'distance':d,'faces':faces,'reduce':reduced,
                'variables':int(variables),'clauses':int(clauses),'cnf_sha256':digest(cnf),
                'lrat_sha256':digest(proof),'lean_checker':checked.stdout.strip()}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('--workers',type=int,default=2)
    parser.add_argument('--faces',type=int,default=1)
    parser.add_argument('--reduce',action='store_true')
    parser.add_argument('--existing',type=Path)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as executor:
        futures=[executor.submit(certify,args.n,k,d,args.faces,args.reduce,args.existing) for k in range(2,args.n) for d in range(1,k)]
        results=[]
        for future in concurrent.futures.as_completed(futures):
            result=future.result();results.append(result)
            print(json.dumps(result),flush=True)
            args.output.write_text(json.dumps(sorted(results,key=lambda r:(r['length'],r['distance'])),indent=2)+'\n')
