/-
================================================================================
  WcyOcLean.OcSpecialization
  --------------------------------------------------------------------------
  Mechanization of the discrete OC (binary dual-rail) specialization of the
  swap geometry: Appendix D.7 and the four-state reading used by
  Proposition 4.1 —
    UNKNOWN = (0,0), TRUE = (1,0), FALSE = (0,1), CONFLICT = (1,1);
  the directionless states are the diagonal fixed points, and the resolved
  pair has equal strength and opposite direction.

  Lean core only; no mathlib; kernel (decide/rfl) proofs; no sorry.
================================================================================
-/
import WcyOcLean.Swap

namespace WcyOcLean.OcSpecialization
open WcyOcLean.Swap

/-- the four OC states as integer rail states. -/
def UNK : Rail := ⟨0, 0⟩
def TRU : Rail := ⟨1, 0⟩
def FAL : Rail := ⟨0, 1⟩
def CON : Rail := ⟨1, 1⟩

/-- ★ D.7 (OC specialization): the directionless states are fixed and the
    resolved states are exchanged by the swap. -/
theorem swap_unk : swap UNK = UNK := rfl
theorem swap_con : swap CON = CON := rfl
theorem swap_tru : swap TRU = FAL := rfl
theorem swap_fal : swap FAL = TRU := rfl

/-- the diagonal test: exactly UNK and CON are fixed points among the four
    OC states. -/
theorem oc_fixed_points :
    (swap UNK = UNK) ∧ (swap CON = CON) ∧ (swap TRU ≠ TRU) ∧ (swap FAL ≠ FAL) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

/-- ★ the resolved pair has equal strength and opposite direction. -/
theorem resolved_geometry : s2 TRU = s2 FAL ∧ d2 TRU = - d2 FAL := by
  constructor <;> rfl

/-- the directionless states lie on the fixed line (direction zero). -/
theorem directionless : d2 UNK = 0 ∧ d2 CON = 0 := ⟨rfl, rfl⟩

/-- the four OC states are pairwise distinct. -/
theorem oc_distinct :
    UNK ≠ TRU ∧ UNK ≠ FAL ∧ UNK ≠ CON ∧ TRU ≠ FAL ∧ TRU ≠ CON ∧ FAL ≠ CON := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end WcyOcLean.OcSpecialization
