import GeneralDeltaIP.ValueCode.Loop
import GeneralDeltaIP.ValueCode.Match
import TrimodularIP.RecoveryCode.Budget

/-! # Exact objective values by a polynomial number of threshold calls

The objective supplies the norm, while its length alone supplies the loop
count. The width hypothesis is used only to prove sufficiency of that count.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open TrimodularIP.UnitBox.Recovery (sumCode)
open scoped Classical

namespace ValueCode

variable {Ξ : Type} {E : Env Ξ} {n : Ξ → ℕ}

private theorem countCode (k : ℕ) (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx ((n i + 2)^k + 1)) := by
  have p : SP E (fun i ↦ .idx ((n i + 2)^k)) := by
    induction k with
    | zero => exact (Run.one E).congr fun _ ↦ by simp
    | succ k ih => exact (ih.mul (hn.add (Run.const E 2))).congr fun _ ↦ by rw [pow_succ]
  exact p.add (Run.one E)

private theorem endpoints {c : ∀ i, Fin (n i) → ℤ}
    (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .integerPair (-norm (c i)) (norm (c i) + 1)) := by
  have m : SP E (fun i ↦ .rat (norm (c i))) := sumCode hc
  exact (m.negQ.both (m.addQ (Run.oneQ E))).congr fun _ ↦ by simp [Value.integerPair]

end ValueCode

/-- Return an empty tag exactly on infeasible requests. Otherwise the returned
integer is a lower bound attained by an exact point in the requested box. -/
theorem DecisionCode.value {Ω : Type} {J : Ω → Task} (h : DecisionCode J) (k : ℕ)
    {Ξ : Type} (π : Ξ → Ω) {I : ∀ i, Box (J (π i)).n}
    {c : ∀ i, Fin (J (π i)).n → ℤ} {src : Ξ → Value}
    (hw : ∀ i, (2 * (norm (c i)).natAbs).size ≤ ((J (π i)).n + 2)^k)
    (arg : Binary src (fun i ↦ (J (π i)).query (I i) (c i))) :
    Procedure src (fun i out ↦
      (out = noResult ∧ ¬ ∃ x, (J (π i)).fiber.Exact (I i) x) ∨
      ∃ v : ℤ, out = withResult (.rat v) ∧ (J (π i)).lower (I i) (c i) v ∧
        ∃ x, (J (π i)).fiber.Exact (I i) x ∧ (c i) ⬝ᵥ x ≤ v) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  have ends := Binary.map seed arg.snd.snd fun _ g ↦ ValueCode.endpoints (c := c) g
  let C := fun i ↦ (J (π i)).answer (I i) (c i) (norm (c i) + 1) = true
  have test := h.call π (I := I) (c := c) (V := fun i ↦ norm (c i) + 1) (arg.pair ends.snd)
  refine Procedure.branch (C := C) (test.congr fun _ ↦ by simp [C]) ?_ ?_
  · have no : Binary src (fun _ ↦ noResult) :=
      Binary.map seed arg fun D _ ↦ (Run.no D).both (.no D)
    refine (no.pull Subtype.val).result fun i ↦ Or.inl ⟨rfl, ?_⟩
    apply (bestValue_none _ _ (c i.val) _ ((J (π i.val)).answer_iff (I i.val) (c i.val))).mp
    have hi := i.property
    unfold C at hi
    simp only [bestValue, bestRun, ite_eq_left hi]
  have count := Binary.map seed arg.snd.snd fun _ g ↦ ValueCode.countCode k g.len
  have lo := ValueCode.loop π (I := I) (c := c) (a := fun i ↦ -norm (c i))
    (b := fun i ↦ norm (c i) + 1) h arg ends count fun i ↦ by
      have := norm_nonneg (c i)
      omega
  have yes := Binary.map seed lo fun D g ↦ (Run.yes D).both g
  refine (yes.pull Subtype.val).result fun i ↦ Or.inr ⟨_, rfl, ?_⟩
  exact bestValue_some _ _ (c i.val) _ ((J (π i.val)).answer_iff (I i.val) (c i.val)) _
    (ValueCode.value_eq _ (Nat.le_succ_of_le (hw i.val)) i.property)

end GroupOptimization.GeneralDeltaIP.Gain
