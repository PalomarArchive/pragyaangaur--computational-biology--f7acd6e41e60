# Search experiments

The exact lower-bound results are recorded separately in the certificate files and encoding proof. This directory preserves the most promising failed candidates. Each has no fixed points but has one localized negative cycle, so none establishes an upper bound. The JSON descriptors record the exact reason for rejection.

The search used random contraction of Ruet's witness, annealing and directed changes to literals responsible for a bad cycle or a fixed point. It also tried exhaustive five-variable negative seeds expanded by Ruet's construction, hundreds of millions of random larger negative seeds, single-copy expansions, incremental SAT with exact cycle constraints, and feedback-set factorizations. No smaller witness was established in these runs. The search code is retained in the parent directory for reproduction and further work.
