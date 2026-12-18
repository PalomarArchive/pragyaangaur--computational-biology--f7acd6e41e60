# Mathematical biology

This repository studies open problems in mathematical biology. It records analytical proofs, formal verifications and reproducible computational experiments, including unsuccessful searches.

## Research

| Area | Problem | Current result |
| --- | --- | --- |
| Population genetics | [Luria-Delbrück critical thresholds](docs/luria-delbruck.md) | The full conjecture is proved in Lean 4, together with the sharp finite canonical sequence criterion. |
| Gene regulatory networks | [Minimum dimension of a fixed-point-free and-net without local negative cycles](and-nets/README.md) | Work in progress. Independently checked LRAT certificates exclude dimensions six, seven, eight and nine. The certified interval is 10 to 12. |

## Papers

- [Critical thresholds for the canonical sequence of discretised Luria-Delbrück mutation laws](papers/luria-delbruck/paper.pdf). The [LaTeX source](papers/luria-delbruck/paper.tex) and [formal proof](LuriaDelbruck/Proof.lean) accompany the paper.

The repository is private while the results are reviewed and prepared for release. Each project includes its own statements, evidence and verification instructions.
