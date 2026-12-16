# The exact deterministic ratio for online file caching with rejection

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007) · 18 December 2026

[Manuscript PDF](paper/Denktas%20-%20The%20exact%20deterministic%20ratio%20for%20online%20file%20caching%20with%20rejection.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 proof](CreditCache.lean) · [Axiom audit](Audit.lean)

[Zenodo preprint · DOI 10.5281/zenodo.25361767](https://doi.org/10.5281/zenodo.25361767)

## Result

A fast cache of integer capacity **k** serves a stream of requests for files with arbitrary positive integer sizes (at most $k$) and independent nonnegative retrieval costs. On a miss, the policy can retrieve the file or decline the request and pay its announced penalty.

The exact deterministic competitive ratio is **$2k + 1$**. I give an online policy achieving it from the empty cache with **no additive constant** ($B = 0$). The lower bound holds for every deterministic policy, even on unit pages and even with an additive constant allowed. This closes the general $2k + 1$ to $2k + 2$ gap published by Leah Epstein, Csanád Imreh, Asaf Levin, and Judit Nagy-György at ICALP 2011 and in *Algorithmica* (2015). This result makes no claim about randomized caching, delayed hits, or empirical performance.

## Lean verification

The main declaration is `CreditCache.exact_deterministic`. Its statement quantifies over all finite file systems of a prescribed positive integer capacity, not just over unit pages. The explicit upper bound is `CreditCache.competitive`; the all-policy lower bound is `CreditCache.Lower.paging_lower`, which credits and independently formalizes the unit-page argument.

With [Elan](https://lean-lang.org/install/) and Python 3 installed, run the following from the repository root. Lean is pinned to 4.36.0 and Mathlib to revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
lake exe cache get
./check.sh
~~~

`check.sh` builds `CreditCache`, compares the output of [Audit.lean](Audit.lean) against [AXIOMS.txt](AXIOMS.txt) (9 audited declarations using only `propext`, `Classical.choice`, and `Quot.sound`), and runs the optional exact-rational Python replay check (`python3 replay.py --trials 1500 --length 24`).

| Declaration | What it verifies |
| --- | --- |
| `Model`, `Legal`, `Execution` | General cache, legal operations and comparator schedules |
| `step`, `step_spec` | Deterministic update and legal service of each request |
| `volume_inequality`, `room_spec` | Integral overflow and the pressure accounting |
| `competitive` | Exact policy's strict upper guarantee from empty cache |
| `Lower.cold`, `Lower.chase_spec` | Explicit comparators and cold-cache conversion |
| `Lower.paging_lower` | Matching lower bound for all deterministic policies |
| `exact_deterministic` | Validity of a factor iff it is at least $2k + 1$ |

## Manuscript and license

Compile the manuscript by running `pdflatex paper.tex` twice inside `paper/`. See [CITATION.cff](CITATION.cff) for citation details and [LICENSE](LICENSE) for Creative Commons Attribution 4.0 International (CC BY 4.0).
