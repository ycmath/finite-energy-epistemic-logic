# Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry

**Won Chul Yang** — public edition v1.0 (2026)

DOI: [10.5281/zenodo.21800031](https://doi.org/10.5281/zenodo.21800031)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) &mdash; the series hub (map, citation DAG, DOIs, release standards).

A logic of explicit unresolved states with one exact boundary: when a
resolved state becomes reachable from universal internal zero under typed
open update without changing the closed T₀-preserving core. Four main
theorems, in the ternary WCY-OC setting D = {UNKNOWN, TRUE, FALSE}:

1. **T₀ is the load-bearing designated-zero obstruction** for internal
   unknown-resolution (with a fully audited surrounding obstruction profile —
   and no overclaim of maximal-clone uniqueness);
2. **Typed open update is a conservative pointed extension**: closed-core
   interpretations unchanged, pointed zero preserved throughout the mixed
   calculus, and resolution at internal zero forces admitted nonnull
   external input;
3. **Finite episode energy bounds positive-cost resolution events**
   (⌊E_τ/ε_min⌋), with a canonical lexicographic termination package;
4. **State-preserving negation requires dimensional coupling**, with the
   dual-rail fixed-point/flip geometry making the requirement concrete.

This edition ships the **completed Lean 4 companion** — including the parts
earlier drafts described but did not yet contain — and an exhaustive audit
replay of every finite claim.

## Contents

```
paper/              the paper (public edition v1.0)
lean/wcy_oc_lean/   the Lean 4 companion (core only; no mathlib):
    Ternary.lean            Theorem 1 obstruction core (F ⊆ T₀, clone
                            closure = Lemma A.4)
    Theory.lean             T₀ = Pol({0}) bridge + positioning
    Coatom.lean             T₀ is a maximal clone (coatom) — beyond the
                            paper's claims; self-contained kernel proof
    InformationGate.lean    Theorem 2, all three parts, full term level
                            (mixed term language over any F ⊆ T₀)
    Energy.lean             Lemma C.2 event bound + budget-failure
                            contrapositive + lexicographic termination
                            (C.3/C.6) + constructive no-infinite-run
    Swap.lean               Prop 4.1 fixed/flip geometry (exact
                            doubled-integer coordinates) + the
                            state-preserving branch (Lemma D.5)
    OcSpecialization.lean   the discrete OC four-state table
    axcheck.log             per-theorem #print axioms of a clean build
verification/       exhaustive audit replay (17 checks, all finite layers)
```

## Verification status

- **Lean**: core Lean 4 only (toolchain pinned), no `native_decide`, no
  `sorry`, no `axiom` declarations. Kernel axiom profile at most
  `[propext, Quot.sound]` for every theorem; several finite facts are
  axiom-free. See `lean/wcy_oc_lean/axcheck.log`.
- **Replay**: `verification/wcy1_audit_replay_v1.py` exhaustively re-checks
  the Section 2 gate tables, the full Appendix A obstruction profile (all
  six total orders; all 27 affine candidates), the Appendix B quotient
  hierarchy at artifact level (including the saturation R₀(F,U) = D), the
  Appendix C arithmetic, and the Appendix D swap geometry with its OC
  table. 17/17 pass; frozen output alongside.

To rebuild:

```
cd lean/wcy_oc_lean
lake build
```

## Companion releases

- *The Price of NOT on D4* (Paper II — the quantitative sequel on the
  resolved block, released alongside this paper):
  https://github.com/ycmath/price-of-not-on-d4
  (DOI: 10.5281/zenodo.21800033).
- *The cohomological price of NOT* —
  https://github.com/ycmath/cohomological-price-of-not
  (DOI: 10.5281/zenodo.21775055).

Note: an earlier draft of this paper circulated under the working title
"Finite-energy epistemic logic with T0-preserving open updates"; citations
to that title refer to this paper.

## Authorship & provenance

Won Chul Yang, independent researcher. **This paper is the author's own
research**: the mathematical content — definitions, theorems, proofs — is
the author's original work. AI assistance (Anthropic Claude family) was
used **only for the machine-verification layer**: the Lean 4 companion
(including its completion in this edition) and the machine audit/replay of
the author's proofs, with the Lean 4 kernel as the acceptance gate for that
layer; the audit found no mathematical error in any layer. This differs
from the author's two earlier AI-collaborative releases
(cohomological-price-of-not, inversion-wilf-spi), which were produced in an
AI research loop and are labeled accordingly. Corrections are invited.

## License

- Lean artifacts and verification scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
