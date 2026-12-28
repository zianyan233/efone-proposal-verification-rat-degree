# Polynomial-Time EF1 Allocation with RAT-Degree n-1: Verifying a Proposal Instead of Optimizing

[Zenodo DOI](https://doi.org/10.5281/zenodo.25707273)

**Independent AI-assisted preprint · 2026-12-28** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

A deterministic polynomial-time EF1 rule has RAT-degree exactly n-1 for at least two agents and one or more goods with unbounded nonnegative additive reports. It checks a coded proposal or falls back to round robin. Rational inputs have polynomial bit complexity. The real model uses floor. The rule is not scale invariant.

**Problem source:** [Eden Hartman, Erel Segal-Halevi and Biaoshuai Tao, ACM EC 2025, extended version arXiv:2502.18805v3, Open Question 5.1, page 10](https://arxiv.org/pdf/2502.18805v3). This is follow-up work, not a publication at the source venue.

## Verification

Lean proves local row implications for the transfer and trimming rotation on natural utility tables, integer code lifting, integer-coordinate midpoint separation and a conditional safety contradiction. Python checks 21120 binary witnesses, 1200 seeded rational witnesses, 50 reverse gains, the paper example and fallbacks with exact arithmetic. The full mechanism, allocation repair and termination, general signal construction, exact degree and complexity rely on the paper proof.

Not peer reviewed or formalized end to end. [Lean output](lean/axioms.log) · [Finite checks](verification/verify.log).

~~~sh
shasum -a 256 -c SHA256SUMS
./lean/verify.sh
python3 -I -B verification/verify.py
(cd paper && tectonic main.tex)
~~~

Copyright © 2026 Yuanhongde Wang (zianyan233). [All rights reserved; see terms](LICENSE).
