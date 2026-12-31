import GeneralDeltaChallenges.CliqueFold
import GeneralDeltaIP.WingCost.Basic

/-! # Independence of simultaneous pins after folding public contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique.FoldList

open Relations Block Binary Function Finset
open scoped Classical

variable {E M C : Type} {k : ℕ} {A : Space E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R O : Set M} {r : C → M} {h : C → M → Bits (Fin k)}
    {J : C → Set E} {slot : C → M → E}

theorem kernels (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (O : Set M) :
    fold A f O ⊓ LinearMap.ker f = A ⊓ LinearMap.ker f := by
  apply le_antisymm (inf_le_inf inf_le_left le_rfl)
  intro x hx
  refine ⟨⟨hx.1,LinearMap.mem_ker.mpr ?_⟩,hx.2⟩
  rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hx.2,map_zero]

theorem independent [Fintype C] (split : Independent A tag)
    (sep : SeparateEnds (boundary A tag f) R O)
    (rel : ∀ i, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (inners (boundary A tag f) R i) (r i) (h i) (J i) (slot i))
    (x : Bits E) (hx : x ∈ fold A f O) (sub : support x ⊆ {e | e ∈ J (tag e)}) : x = 0 := by
  let w (i : C) := (tag ⁻¹' {i}).indicator x
  have total : ∑ i, w i = x := by
    funext e
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem (tag e) (mem_univ _)]
    · exact Set.indicator_of_mem (show e ∈ tag ⁻¹' {tag e} from rfl) x
    intro i _ ne
    exact Set.indicator_of_notMem (show e ∉ tag ⁻¹' {i} from Ne.symm ne) x
  have localMem (i) : w i ∈ privateSpace A tag i :=
    Wing.mem_center_iff.mpr ⟨split {i} x hx.1,fun _ he ↦ Set.indicator_of_notMem he x⟩
  have pins (i) : support (w i) ⊆ J i := by
    intro e he
    have inside : e ∈ tag ⁻¹' {i} := by
      by_contra out
      exact he (Set.indicator_of_notMem out x)
    have nz : x e ≠ 0 := fun zero ↦ he ((Set.indicator_of_mem inside x).trans zero)
    rw [← (show tag e = i from inside)]
    exact sub nz
  have active (i) (v : M) (hit : f (w i) v ≠ 0) :
      (inners (boundary A tag f) R i).Nonempty ∧ v ∈ boundary A tag f i := by
    have nz : w i ≠ 0 := fun eq ↦ hit (by rw [eq,map_zero]; rfl)
    obtain ⟨e,he⟩ := Function.ne_iff.mp nz
    exact ⟨(rel i).used ⟨e,pins i he⟩,_,⟨w i,localMem i,rfl⟩,hit⟩
  -- An outside coordinate can receive a contribution from at most one cell.
  have vanish (i) (v) (hv : v ∈ O) : f (w i) v = 0 := by
    by_contra hit
    obtain ⟨ai,vi⟩ := active i v hit
    have zero : f x v = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨v,hv⟩
    simp only [← total,map_sum,Finset.sum_apply] at zero
    rw [sum_eq_single_of_mem i (mem_univ _)] at zero
    · exact hit zero
    intro j _ ne
    by_contra bad
    obtain ⟨aj,vj⟩ := active j v bad
    exact ne (sep j i aj ai v hv vj vi)
  rw [← total]
  apply sum_eq_zero
  intro i _
  apply (rel i).indep _ _ (pins i)
  exact ⟨⟨(localMem i).1,LinearMap.mem_ker.mpr
    (funext fun v ↦ vanish i v v.property)⟩,(localMem i).2⟩

end GroupOptimization.GeneralDeltaIP.Clique.FoldList
