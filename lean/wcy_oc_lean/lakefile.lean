import Lake
open Lake DSL

/-
  WcyOcLean — formal hardening of WCY1 Theorem 1 (F ⊆ T₀).
  Lean core only; NO mathlib dependency (fast, self-contained build).
-/
package wcyoclean where

@[default_target]
lean_lib WcyOcLean where
  -- Paper modules: Ternary + Theory (obstruction core), Coatom (T₀ maximal-clone,
  -- self-contained Słupecki/sharp-completeness — beyond the paper's claims),
  -- InformationGate (Theorem 2), Energy (Lemma C.2 / C.3-C.6),
  -- Swap + OcSpecialization (Proposition 4.1 / Appendix D geometry).
  roots := #[`WcyOcLean.Ternary, `WcyOcLean.Theory, `WcyOcLean.Coatom,
             `WcyOcLean.InformationGate, `WcyOcLean.Energy,
             `WcyOcLean.Swap, `WcyOcLean.OcSpecialization]
