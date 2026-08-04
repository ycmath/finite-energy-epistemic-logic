/-
================================================================================
  WcyOcLean.InformationGate
  --------------------------------------------------------------------------
  Mechanization of the typed pointed-channel layer of the paper:
  Appendix B (Definitions B.1-B.2, Lemmas B.3-B.4) and Theorem 2
  (Conservative Pointed Extension by Typed Open Update), stated for an
  ARBITRARY internal family Fam of T0-preserving operations (the WCY-OC core
  F = Clo{AND3, OR3, NOT3} qualifies by WcyOcLean.Ternary.F_subset_T0).

  Theorem 2 parts:
    (1) closed-core conservativity  : `closed_core_conservative`
    (2) pointed-zero preservation   : `pointed_zero` (via `pointed_zero_gen`)
    (3) external-source necessity   : `external_source_necessity`
                                      (+ existential form `..._exists`)

  Lean core only; no mathlib; kernel proofs; no native_decide; no sorry.
================================================================================
-/
import WcyOcLean.Ternary

namespace WcyOcLean.InformationGate
open WcyOcLean.Ternary

/-- Definition B.1: a pointed external channel — a token type with a
    distinguished null token and an admissibility typing into `D` that sends
    null to 0 and every nonnull token into the resolved layer {1,2}. -/
structure Channel where
  Ext : Type
  null : Ext
  adm : Ext → D
  adm_null : adm null = 0
  adm_res : ∀ e, e ≠ null → adm e = 1 ∨ adm e = 2

/-- Definition B.2: an information gate compatible with a pointed channel. -/
structure Gate (Ch : Channel) where
  IG : D → Ch.Ext → D
  ig_null : IG 0 Ch.null = 0
  ig_open : ∀ e, e ≠ Ch.null → IG 0 e = Ch.adm e

/-- Lemma B.3 (pointed-zero preservation at the gate level). -/
theorem gate_pointed_zero {Ch : Channel} (G : Gate Ch) : G.IG 0 Ch.null = 0 :=
  G.ig_null

/-- Lemma B.4 (open-update separation): every nonnull token resolves the
    UNKNOWN row into the resolved layer. -/
theorem gate_open_separation {Ch : Channel} (G : Gate Ch) (e : Ch.Ext)
    (he : e ≠ Ch.null) : G.IG 0 e = 1 ∨ G.IG 0 e = 2 := by
  rw [G.ig_open e he]
  exact Ch.adm_res e he

/-! ## The mixed term language 𝓛(F, IG)  (Section 4, Definition) -/

/-- mixed terms over `n` internal variables and `m` external token variables:
    internal variables, applications of internal operations from `Fam`, and
    gate applications `IG(t, ε_j)`. -/
inductive MTerm (Fam : ∀ k : Nat, Op k → Prop) (n m : Nat) : Type where
  | var (i : Fin n) : MTerm Fam n m
  | app {k : Nat} (f : Op k) (hf : Fam k f) (ts : Fin k → MTerm Fam n m) :
      MTerm Fam n m
  | gate (t : MTerm Fam n m) (j : Fin m) : MTerm Fam n m

/-- mixed evaluation against a gate, an internal assignment, and an external
    token assignment. -/
def meval {Fam : ∀ k : Nat, Op k → Prop} {Ch : Channel} (G : Gate Ch)
    {n m : Nat} : MTerm Fam n m → (Fin n → D) → (Fin m → Ch.Ext) → D
  | .var i, x, _ => x i
  | .app f _ ts, x, e => f (fun i => meval G (ts i) x e)
  | .gate t j, x, e => G.IG (meval G t x e) (e j)

/-- the closed core: gate-free terms over the internal family alone. -/
inductive CTerm (Fam : ∀ k : Nat, Op k → Prop) (n : Nat) : Type where
  | var (i : Fin n) : CTerm Fam n
  | app {k : Nat} (f : Op k) (hf : Fam k f) (ts : Fin k → CTerm Fam n) :
      CTerm Fam n

/-- internal (closed-calculus) evaluation. -/
def ceval {Fam : ∀ k : Nat, Op k → Prop} {n : Nat} :
    CTerm Fam n → (Fin n → D) → D
  | .var i, x => x i
  | .app f _ ts, x => f (fun i => ceval (ts i) x)

/-- the closed core embeds into the mixed language. -/
def embed {Fam : ∀ k : Nat, Op k → Prop} {n m : Nat} :
    CTerm Fam n → MTerm Fam n m
  | .var i => .var i
  | .app f hf ts => .app f hf (fun i => embed (ts i))

/-- ★ Theorem 2(1) (closed-core conservativity): adjoining the gate and the
    external variables does not change the interpretation of any closed-core
    term. -/
theorem closed_core_conservative {Fam : ∀ k : Nat, Op k → Prop}
    {Ch : Channel} (G : Gate Ch) {n m : Nat} (t : CTerm Fam n)
    (x : Fin n → D) (e : Fin m → Ch.Ext) :
    meval G (embed (m := m) t) x e = ceval t x := by
  induction t with
  | var i => rfl
  | app f hf ts ih =>
      show f (fun i => meval G (embed (ts i)) x e) = f (fun i => ceval (ts i) x)
      have h : (fun i => meval G (embed (ts i)) x e)
          = (fun i => ceval (ts i) x) := funext (fun i => ih i)
      rw [h]

/-- pointed-zero preservation, generalized to any pointwise-null external
    assignment (the induction Theorem 2(2)-(3) both consume). -/
theorem pointed_zero_gen {Fam : ∀ k : Nat, Op k → Prop}
    (hFam : ∀ (k : Nat) (f : Op k), Fam k f → InT0 f)
    {Ch : Channel} (G : Gate Ch) {n m : Nat} (t : MTerm Fam n m)
    (e : Fin m → Ch.Ext) (he : ∀ j, e j = Ch.null) :
    meval G t (fun _ => 0) e = 0 := by
  induction t with
  | var i => rfl
  | app f hf ts ih =>
      show f (fun i => meval G (ts i) (fun _ => 0) e) = 0
      have h : (fun i => meval G (ts i) (fun _ => 0) e)
          = (fun _ => (0 : D)) := funext (fun i => ih i)
      rw [h]
      exact hFam _ f hf
  | gate t j ih =>
      show G.IG (meval G t (fun _ => 0) e) (e j) = 0
      rw [ih, he j]
      exact G.ig_null

/-- ★ Theorem 2(2) (pointed-zero preservation of the extension). -/
theorem pointed_zero {Fam : ∀ k : Nat, Op k → Prop}
    (hFam : ∀ (k : Nat) (f : Op k), Fam k f → InT0 f)
    {Ch : Channel} (G : Gate Ch) {n m : Nat} (t : MTerm Fam n m) :
    meval G t (fun _ => 0) (fun _ => Ch.null) = 0 :=
  pointed_zero_gen hFam G t _ (fun _ => rfl)

/-- ★ Theorem 2(3) (external-source necessity, constructive form): a nonzero
    pointed-zero value refutes all-null external input. -/
theorem external_source_necessity {Fam : ∀ k : Nat, Op k → Prop}
    (hFam : ∀ (k : Nat) (f : Op k), Fam k f → InT0 f)
    {Ch : Channel} (G : Gate Ch) {n m : Nat} (t : MTerm Fam n m)
    (e : Fin m → Ch.Ext) (hval : meval G t (fun _ => 0) e ≠ 0) :
    ¬ ∀ j, e j = Ch.null :=
  fun h => hval (pointed_zero_gen hFam G t e h)

/-- finite de Morgan step: a refuted `∀` over `Fin` yields a witness, given
    decidability of the pointwise predicate. -/
theorem fin_not_forall : ∀ {m : Nat} (p : Fin m → Prop) [DecidablePred p],
    (¬ ∀ j, p j) → ∃ j, ¬ p j
  | 0, _, _, h => absurd (fun j => j.elim0) h
  | m + 1, p, _, h =>
      if hp : p 0 then
        have hq : ¬ ∀ j : Fin m, p j.succ :=
          fun hq => h (fun j => Fin.cases hp hq j)
        have : DecidablePred (fun j : Fin m => p j.succ) :=
          fun j => inferInstanceAs (Decidable (p j.succ))
        let ⟨j, hj⟩ := fin_not_forall (fun j : Fin m => p j.succ) hq
        ⟨j.succ, hj⟩
      else ⟨0, hp⟩

/-- ★ Theorem 2(3), existential form (decidable token equality): if the
    pointed-zero value lands in the resolved layer, some external token is
    nonnull. -/
theorem external_source_necessity_exists {Fam : ∀ k : Nat, Op k → Prop}
    (hFam : ∀ (k : Nat) (f : Op k), Fam k f → InT0 f)
    {Ch : Channel} [DecidableEq Ch.Ext] (G : Gate Ch) {n m : Nat}
    (t : MTerm Fam n m) (e : Fin m → Ch.Ext)
    (hval : meval G t (fun _ => 0) e = 1 ∨ meval G t (fun _ => 0) e = 2) :
    ∃ j, e j ≠ Ch.null := by
  have hne : meval G t (fun _ => 0) e ≠ 0 := by
    rcases hval with h | h <;> rw [h] <;> decide
  exact fin_not_forall (fun j => e j = Ch.null)
    (external_source_necessity hFam G t e hne)

/-- the WCY-OC core `F = Clo{AND3, OR3, NOT3}` satisfies the hypothesis of
    Theorem 2 (via `F_subset_T0`), so the theorem applies to the paper's
    intended internal calculus. -/
theorem wcyoc_core_qualifies : ∀ (k : Nat) (f : Op k), Clo f → InT0 f :=
  fun _ f hf => F_subset_T0 f hf

end WcyOcLean.InformationGate
