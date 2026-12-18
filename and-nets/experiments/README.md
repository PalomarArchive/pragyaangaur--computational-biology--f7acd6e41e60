# Search experiments

The exact lower-bound results are recorded separately in the certificate files and encoding proof. This directory preserves the most promising failed candidates. They fail one of the required conditions, either having a fixed point or a localized negative cycle. None establishes an upper bound. The JSON descriptors record the exact reason for rejection.

The search used random contraction of Ruet's witness, annealing and directed changes to literals responsible for a bad cycle or a fixed point. It also tried exhaustive five-variable negative seeds expanded by Ruet's construction, hundreds of millions of random larger negative seeds, single-copy expansions, incremental SAT with exact cycle constraints, and feedback-set factorizations. No smaller witness was established in these runs. The search code is retained in the parent directory for reproduction and further work.

After the dimension-nine refutations, the remaining exact search focused on dimensions ten and eleven. Further runs used an additional SAT solver (Kissat 4.0.5), shortest-cycle case anchors, context-sensitive reductions, partial extensions of the ten-variable and nine-variable near-witnesses, and local repair through vertex insertion. Search results and time limits are exploratory. A solver timeout has no implication for the claimed mathematical interval.

The [remaining case search log](remaining-cases.json) records the final decision outcomes from the dimension-ten and dimension-eleven shortest-anchor runs. Status 20 denotes an UNSAT solver assertion pending certificate verification for those cases, and status 0 denotes an unresolved or timed-out case. Only the independently checked certificate manifests establish lower bounds.
