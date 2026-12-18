"""Independently check binary LRAT refutations for completed anchored cases."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def sha256(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def certify(n, record, folder):
    k,d=record['length'],record['distance']
    cnf=folder/f'{n}-{k}-{d}.cnf'
    with tempfile.TemporaryDirectory() as tmp:
        proof=Path(tmp)/'proof.lrat'
        log=Path(tmp)/'solver.log'
        with log.open('w') as out:
            result=subprocess.run(['cadical','--lrat','--binary',str(cnf),str(proof)],stdout=out,stderr=subprocess.STDOUT)
        if result.returncode!=20:
            raise RuntimeError(f'Expected refutation for {n},{k},{d}, got {result.returncode}')
        checked=subprocess.run(['lean','--run',str(Path(__file__).resolve().parent/'CheckLRAT.lean'),str(cnf),str(proof)],capture_output=True,text=True,check=True)
        return {**record,'dimension':n,'cnf_sha256':sha256(cnf),'lrat_sha256':sha256(proof),
                'proof_format':'binary','lean_checker':checked.stdout.strip()}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('folders',type=Path,nargs='+')
    parser.add_argument('--workers',type=int,default=2)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    remaining={}
    for folder in args.folders:
        if (folder/'results.json').exists():
            for item in json.loads((folder/'results.json').read_text()):
                if item['status']==20:
                    remaining[item['length'],item['distance']]=(item,folder)
    done=json.loads(args.output.read_text()) if args.output.exists() else []
    for item in done:
        remaining.pop((item['length'],item['distance']),None)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        jobs=[pool.submit(certify,args.n,item,folder) for item,folder in remaining.values()]
        for job in as_completed(jobs):
            record=job.result();done.append(record)
            print(json.dumps(record),flush=True)
            args.output.write_text(json.dumps(sorted(done,key=lambda x:(x['length'],x['distance'])),indent=2)+'\n')
