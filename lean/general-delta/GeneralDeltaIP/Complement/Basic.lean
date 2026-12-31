import GeneralDeltaChallenges.Complement
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot

/-! # Row indices for a greedy complement

Start the scan with every first-block row already selected. Restrict
the resulting mask to the second block and read it in increasing order.
The combined index map then has exactly the selected range.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Complement

open Matrix

variable {n p q : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (K : Matrix (Fin q) (Fin n) ℤ)

theorem rows :
    (overQ (stack H K)).row = Fin.append (overQ H).row (overQ K).row := by
  funext i j
  cases i using Fin.addCases <;> simp [stack,overQ]
  · exact congrFun (Fin.append_left H K _) j
  · exact congrFun (Fin.append_right H K _) j

theorem stack_space : Cap.rowSpace (stack H K) = Cap.rowSpace H ⊔ Cap.rowSpace K := by
  change Submodule.span ℚ (Set.range (overQ (stack H K)).row) = _
  rw [rows]
  have he : Set.range (Fin.append (overQ H).row (overQ K).row) =
      Set.range (overQ H).row ∪ Set.range (overQ K).row := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.addCases with
      | left i => exact Or.inl ⟨i,(Fin.append_left ..).symm⟩
      | right i => exact Or.inr ⟨i,(Fin.append_right ..).symm⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨i.castAdd q,Fin.append_left ..⟩
      · exact ⟨i.natAdd p,Fin.append_right ..⟩
  rw [he,Submodule.span_union]
  rfl

def initial (p q : ℕ) : Finset (Fin (p+q)) :=
  Finset.univ.filter fun i ↦ i.val < p

theorem initial_independent (h : LinearIndependent ℚ (overQ H).row) :
    LinearIndepOn ℚ (overQ (stack H K)).row (initial p q : Set (Fin (p+q))) := by
  have hset : (initial p q : Set (Fin (p+q))) = Set.range (Fin.castAdd q : Fin p → _) := by
    ext i
    simp only [initial,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun hi ↦ ⟨⟨i.val,hi⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.isLt⟩
  rw [hset,linearIndepOn_range_iff (Fin.castAdd_injective p q)]
  have he : (overQ (stack H K)).row ∘ Fin.castAdd q = (overQ H).row :=
    funext fun i ↦ (congrFun (rows H K) (i.castAdd q)).trans (Fin.append_left ..)
  rwa [he]

/-- Number the second-block rows chosen by the scan. -/
def added (S : Finset (Fin (p+q))) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦ i.natAdd p ∈ S

def indices (S : Finset (Fin (p+q))) : Fin (p+(added S).card) → Fin (p+q) :=
  Fin.append (Fin.castAdd q) (Fin.natAdd p ∘ (added S).orderEmbOfFin rfl)

theorem indices_injective (S : Finset (Fin (p+q))) : Function.Injective (indices S) := by
  intro a b
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp only [indices,Fin.append_left,Fin.append_right,Function.comp_apply] <;> intro he
  · exact congrArg _ (Fin.castAdd_injective p q he)
  · have h := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at h
    omega
  · have h := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at h
    omega
  · exact congrArg _ ((added S).orderEmbOfFin rfl |>.injective
      (Fin.natAdd_injective _ _ he))

theorem indices_range {S : Finset (Fin (p+q))} (h : initial p q ⊆ S) :
    Set.range (indices S) = (S : Set (Fin (p+q))) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    cases b using Fin.addCases with
    | left i =>
      rw [indices,Fin.append_left]
      exact h (by simp [initial])
    | right i =>
      rw [indices,Fin.append_right,Function.comp_apply]
      exact (Finset.mem_filter.mp ((added S).orderEmbOfFin_mem rfl i)).2
  · cases a using Fin.addCases with
    | left i => exact fun _ ↦ ⟨i.castAdd _,Fin.append_left ..⟩
    | right i =>
      intro hi
      have hi' : i ∈ added S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      obtain ⟨j,hj⟩ := (Finset.range_orderEmbOfFin (added S) rfl).symm ▸
        (show i ∈ (added S : Set (Fin q)) from hi')
      exact ⟨j.natAdd p,by rw [indices,Fin.append_right,Function.comp_apply,hj]⟩

end GroupOptimization.GeneralDeltaIP.Gain.Complement
