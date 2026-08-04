/-
================================================================================
  WcyOcLean.Energy
  --------------------------------------------------------------------------
  Mechanization of the finite-episode resource layer of the paper:
  Lemma C.2 (event-count bound), its budget-failure contrapositive, and the
  canonical lexicographic termination package (Lemma C.3 in its canonical
  instantiation, Proposition C.6) via a linearized measure.

  UNITS. Episode energy and per-event cost are measured quantities; fixing a
  common unit (any common denominator of the two rationals) renders both as
  natural numbers, and the paper's bound floor(E_tau / eps_min) is exactly
  Nat division `E / eps`.  All statements below are exact in those units.

  Lean core only; no mathlib; kernel proofs; no native_decide; no sorry.
================================================================================
-/

namespace WcyOcLean.Energy

/-- an episode's genuine void-resolution events, recorded by their costs. -/
def totalCost (costs : List Nat) : Nat := costs.foldr (· + ·) 0

@[simp] theorem totalCost_nil : totalCost [] = 0 := rfl
@[simp] theorem totalCost_cons (c : Nat) (cs : List Nat) :
    totalCost (c :: cs) = c + totalCost cs := rfl

/-- each event costs at least `eps`, so `k` events cost at least `k * eps`. -/
theorem length_mul_le_totalCost (costs : List Nat) (eps : Nat)
    (hc : ∀ c ∈ costs, eps ≤ c) :
    costs.length * eps ≤ totalCost costs := by
  induction costs with
  | nil => simp
  | cons c cs ih =>
      have h1 : eps ≤ c := hc c (by simp)
      have h2 := ih (fun c' hc' => hc c' (by simp [hc']))
      simp only [List.length_cons, totalCost_cons, Nat.succ_mul]
      omega

/-- ★ Lemma C.2 (event-count bound): with episode energy `E` and per-event
    cost at least `eps > 0`, at most `E / eps` (= floor) events occur. -/
theorem event_count_bound (costs : List Nat) (eps E : Nat) (heps : 0 < eps)
    (hc : ∀ c ∈ costs, eps ≤ c) (hE : totalCost costs ≤ E) :
    costs.length ≤ E / eps :=
  (Nat.le_div_iff_mul_le heps).mpr
    (Nat.le_trans (length_mul_le_totalCost costs eps hc) hE)

/-- budget-failure contrapositive: more than `E / eps` events exceed the
    episode energy. -/
theorem budget_failure (costs : List Nat) (eps E : Nat) (heps : 0 < eps)
    (hc : ∀ c ∈ costs, eps ≤ c) (hlen : E / eps < costs.length) :
    E < totalCost costs := by
  cases Nat.lt_or_ge E (totalCost costs) with
  | inl h => exact h
  | inr h =>
      exact absurd (event_count_bound costs eps E heps hc h)
        (Nat.not_le.mpr hlen)

/-! ## Lexicographic termination (Lemma C.3, canonical instantiation C.6)

States carry a remaining-event-budget coordinate `n` and an administrative
coordinate `w` bounded by `L` (in Proposition C.6, `w = L_max − L(s)` for the
trace-line count).  A genuine step strictly decreases `n` (and may reset `w`
anywhere `≤ L`); an administrative step keeps `n` and strictly decreases `w`.
The linearized measure `n * (L+1) + w` strictly decreases in both cases, so
every run is finite — with the explicit length bound `μ(start)`. -/

/-- the linearized lexicographic measure. -/
def lexMeasure (L n w : Nat) : Nat := n * (L + 1) + w

/-- ★ Lemma C.3 (canonical form): both step kinds strictly decrease the
    linearized measure, provided the administrative coordinate stays `≤ L`. -/
theorem lex_measure_decreases (L n w n' w' : Nat) (hw' : w' ≤ L)
    (hstep : (n' + 1 ≤ n ∧ w' ≤ L) ∨ (n' = n ∧ w' < w)) :
    lexMeasure L n' w' < lexMeasure L n w := by
  unfold lexMeasure
  rcases hstep with ⟨hn, _⟩ | ⟨rfl, hw⟩
  · calc n' * (L + 1) + w' ≤ n' * (L + 1) + L := Nat.add_le_add_left hw' _
      _ < n' * (L + 1) + (L + 1) := Nat.add_lt_add_left (Nat.lt_succ_self L) _
      _ = (n' + 1) * (L + 1) := (Nat.succ_mul n' (L + 1)).symm
      _ ≤ n * (L + 1) := Nat.mul_le_mul_right _ hn
      _ ≤ n * (L + 1) + w := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left hw _

/-- a strictly measure-decreasing run is bounded by its initial measure:
    after `μ(run 0)` steps no further step is possible.  (Finite-run form of
    well-foundedness — constructive, no choice.) -/
theorem run_bounded {S : Type} (Step : S → S → Prop) (μ : S → Nat)
    (hdec : ∀ s s', Step s s' → μ s' < μ s)
    (run : Nat → S) (hrun : ∀ k, Step (run k) (run (k + 1))) :
    ∀ k, μ (run k) + k ≤ μ (run 0) := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
      have := hdec (run k) (run (k + 1)) (hrun k)
      omega

/-- ★ termination (Lemma C.3 / Proposition C.6 conclusion): no infinite
    strictly measure-decreasing run exists. -/
theorem no_infinite_run {S : Type} (Step : S → S → Prop) (μ : S → Nat)
    (hdec : ∀ s s', Step s s' → μ s' < μ s)
    (run : Nat → S) (hrun : ∀ k, Step (run k) (run (k + 1))) : False := by
  have h := run_bounded Step μ hdec run hrun (μ (run 0) + 1)
  omega

end WcyOcLean.Energy
