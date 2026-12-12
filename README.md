# Three Visits with Distinct Deadlines Are Strongly NP-Complete

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25132530.svg)](https://doi.org/10.5281/zenodo.25132530)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · [Preprint](paper/main.pdf) · [Proof audit](verification/REVIEW.md)

For each of **N distinct positive integer deadlines** d, assign three occurrences p < q < r. The occurrences must fill positions 1 through 3N exactly once and satisfy p ≤ d, q − p ≤ d and r − q ≤ d. There is no constraint after the third visit.

**Result.** This decision problem is strongly NP-complete even if every deadline satisfies

> (222/1472) N < d < 2N.

This proves [ICALP 2026, article 122, Conjecture 62](https://doi.org/10.4230/LIPIcs.ICALP.2026.122), also posed in [Finite Pinwheel Scheduling: the k-Visits Problem](https://arxiv.org/abs/2507.11681v5). It concerns **three visits per task**, not three tasks, unboundedly many visits, or the infinite pinwheel problem.

## How it works

The input is a balanced numerical matching problem with target sums. With L its largest number, the construction emits exactly 1472L deadlines using only the input numbers. A matching extends to a schedule. In the other direction, tight prefix counts pin some first visits even when two absolute bounds coincide. This forces an upper bound on the sum of selected second visits and a lower bound on the sum of their third visits. Balance makes both inequalities equalities and recovers a matching from **any** feasible schedule.

The reduction uses the [strongly NP-hard distinct-number restriction of numerical matching](https://doi.org/10.1016/j.orl.2008.05.004), Corollary 8. It is polynomial on the unary source, not claimed polynomial in the bit length of an arbitrary large binary L.

## Verification

- [Lean statement](lean/PinReduction.lean): `Pinwheel.Source.conjecture62_reduction` proves the output size, deadline bounds and equivalence for every balanced source with the given bound. All seven modules are built with warnings as errors. The starting hardness theorem, bit complexity and membership in NP are justified in the paper, not postulated as Lean axioms.
- [Exact checker](verification/verify.py): independent integer implementation, with a [constructor](verification/construct.py). It checks 103 balanced inputs (79 positive, 24 negative) and 1,520,576 task rows including all enumerated matching witnesses. It does not infer the universal negative implication from small experiments.

From this directory, with Python 3.10 or newer and Lean managed by Elan:

```sh
python3 -B verification/verify.py
cd lean
lake exe cache get
lake build ThreeVisits
```

The toolchain and Mathlib are pinned to v4.33.1. The ten axiom probes should each print only `[propext, Classical.choice, Quot.sound]`. For a repeat of the probes after a cached build:

```sh
lake env lean -DwarningAsError=true PinCut.lean
lake env lean -DwarningAsError=true PinReduction.lean
```

See the [clean build transcript](verification/clean.log), [integer check output](verification/check.txt) and [manuscript source](paper/main.tex). This is a preprint; the checks are not a substitute for external peer review.

## License

[MIT](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
