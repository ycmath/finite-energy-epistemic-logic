/-
================================================================================
  WcyOcLean.Swap
  --------------------------------------------------------------------------
  Mechanization of the swap-involution geometry of the paper:
  Proposition 4.1 / Appendix D.5-D.6 (fixed line, flip line, strength and
  direction coordinates), and the state-preserving branch (Definition D.4,
  Lemma D.5, Corollary D.6 shape).

  COORDINATES. The paper works over R^2 with s = (e+ + e-)/2 and
  d = (e+ - e-)/2.  To stay in Lean core (no real numbers, no mathlib) we
  work over Int with DOUBLED coordinates: s2 = e+ + e- and d2 = e+ - e-.
  Every statement below is the exact doubled form of the paper's identity;
  halving is a bijective change of scale and is not consumed by any proof.

  Lean core only; no mathlib; kernel proofs; no native_decide; no sorry.
================================================================================
-/

namespace WcyOcLean.Swap

/-- a dual-rail state, integer coordinates. -/
structure Rail where
  ep : Int
  em : Int
deriving DecidableEq

/-- the rail-swap involution `P(e+, e-) = (e-, e+)`. -/
def swap (r : Rail) : Rail := ⟨r.em, r.ep⟩

/-- doubled strength coordinate `2s = e+ + e-`. -/
def s2 (r : Rail) : Int := r.ep + r.em
/-- doubled direction coordinate `2d = e+ - e-`. -/
def d2 (r : Rail) : Int := r.ep - r.em

/-- P is an involution. -/
theorem swap_invol (r : Rail) : swap (swap r) = r := rfl

/-- ★ Proposition 4.1 / Corollary D.9 (doubled form): the swap preserves the
    strength coordinate and negates the direction coordinate. -/
theorem swap_s2 (r : Rail) : s2 (swap r) = s2 r := by
  cases r with
  | mk ep em => simp only [swap, s2]; omega

theorem swap_d2 (r : Rail) : d2 (swap r) = - d2 r := by
  cases r with
  | mk ep em => simp only [swap, d2]; omega

/-- unique decomposition (doubled form): `2·e+ = s2 + d2`, `2·e- = s2 - d2`,
    and `(s2, d2)` is the unique such pair. -/
theorem decompose (r : Rail) :
    2 * r.ep = s2 r + d2 r ∧ 2 * r.em = s2 r - d2 r := by
  unfold s2 d2
  constructor <;> omega

theorem decompose_unique (r : Rail) (a b : Int)
    (h1 : 2 * r.ep = a + b) (h2 : 2 * r.em = a - b) :
    a = s2 r ∧ b = d2 r := by
  unfold s2 d2
  constructor <;> omega

/-- ★ Proposition D.7: the fixed-point set of the swap is the diagonal. -/
theorem fix_iff_diagonal (r : Rail) : swap r = r ↔ r.ep = r.em := by
  constructor
  · intro h
    have h1 := congrArg Rail.ep h
    simp only [swap] at h1
    exact h1.symm
  · intro h
    cases r
    simp_all [swap]

/-- ★ Proposition D.8 (doubled eigen-facts): the diagonal vector is fixed and
    the anti-diagonal vector is negated. -/
theorem swap_diag : swap ⟨1, 1⟩ = ⟨1, 1⟩ := rfl
theorem swap_antidiag : swap ⟨1, -1⟩ = ⟨-1, 1⟩ := rfl
theorem antidiag_negated : swap ⟨1, -1⟩ = ⟨-(1 : Int), -(-1 : Int)⟩ := rfl

/-! ## The state-preserving branch (Definition D.4, Lemma D.5) -/

/-- Definition D.4: an explicit state-preserving realization of a negation
    map `N` — an encoded update with readable source and target projections
    that recover the input and its negation. -/
structure Realization (Dm : Type) (N : Dm → Dm) where
  X : Type
  enc : Dm → X
  upd : X → X
  psrc : X → Dm
  ptgt : X → Dm
  h_src : ∀ x, psrc (upd (enc x)) = x
  h_tgt : ∀ x, ptgt (upd (enc x)) = N x

/-- ★ Lemma D.5 (graph realization): the two readouts of the realized state
    form exactly the graph pair `(x, N x)` — a faithful two-readout image in
    the product carrier. -/
theorem graph_realization {Dm : Type} {N : Dm → Dm} (R : Realization Dm N)
    (x : Dm) :
    (R.psrc (R.upd (R.enc x)), R.ptgt (R.upd (R.enc x))) = (x, N x) := by
  rw [R.h_src, R.h_tgt]

/-- Corollary D.6 shape: the readout map is injective (the realized states
    faithfully separate inputs), so the realization supports genuine
    two-readout pair capacity. -/
theorem readout_injective {Dm : Type} {N : Dm → Dm} (R : Realization Dm N)
    (x y : Dm)
    (h : (R.psrc (R.upd (R.enc x)), R.ptgt (R.upd (R.enc x)))
       = (R.psrc (R.upd (R.enc y)), R.ptgt (R.upd (R.enc y)))) : x = y := by
  rw [graph_realization R x, graph_realization R y] at h
  exact congrArg Prod.fst h

end WcyOcLean.Swap
