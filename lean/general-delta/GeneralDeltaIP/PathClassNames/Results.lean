import GeneralDeltaChallenges.PathLabel
import GeneralDeltaIP.PathCubeSize.Results
import GeneralDeltaIP.PathCubeFiber.Results
import GeneralDeltaIP.PathAttach.Results

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset PathCube PathPlacement
open scoped Classical

theorem names : Names := by
  intro r n t X shape Y links B small
  let Z := projects X B
  have count : Fintype.card ↥Z ≤ Fintype.card (Fin (parts t)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (PathCube.project shape B (subset_univ _)).size.trans (Nat.add_le_add_right small 1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  let name (x : Bits r) : Fin (parts t) :=
    if h : x ∈ Z then e ⟨x,h⟩ else ⟨0,Nat.zero_lt_succ _⟩
  have inj : Set.InjOn name (Z : Set (Bits r)) := by
    intro x hx y hy eq
    have ax : x ∈ Z := hx
    have ay : y ∈ Z := hy
    rw [show name x = e ⟨x,ax⟩ by simp [name,ax],
      show name y = e ⟨y,ay⟩ by simp [name,ay]] at eq
    exact congrArg Subtype.val (e.injective eq)
  have ordered (j) : ∃ a c, a ∈ X ∧ c ∈ X ∧ c - a = Y.col j ∧
      name (keep B a) ≤ name (keep B c) := by
    obtain ⟨a,ha,c,hc,eq⟩ := links j
    rcases le_total (name (keep B a)) (name (keep B c)) with le|le
    · exact ⟨a,c,ha,hc,eq,le⟩
    exact ⟨c,a,hc,ha,by rw [← neg_sub,PathCube.minus,eq],le⟩
  choose a c good using ordered
  exact ⟨a,c,name,good,inj⟩

theorem located : Located := by
  intro r t X shape B name
  have place (i : Fin r) : ∃ d : Fin (parts t), ∀ x ∈ X, ∀ y ∈ X,
      keep B x = keep B y → x i ≠ y i → d = name (keep B x) := by
    by_cases h : ∃ u ∈ X, ∃ v ∈ X, keep B u = keep B v ∧ u i ≠ v i
    · obtain ⟨u,hu,v,hv,same,ne⟩ := h
      have off : i ∉ B := fun hi ↦ ne (keep_congr.mp same i hi)
      exact ⟨name (keep B u),fun x hx y hy eq xy ↦ congrArg name
        (singleFiber shape B i (mem_univ _) off u hu v hv x hx y hy ne same xy eq)⟩
    exact ⟨name 0,fun x hx y hy eq xy ↦ (h ⟨x,hx,y,hy,eq,xy⟩).elim⟩
  choose f property using place
  refine ⟨f,?_⟩
  intro x hx y hy eq i off
  apply sub_eq_zero.mpr
  by_contra ne
  exact off (mem_filter.mpr ⟨mem_univ _,property i x hx y hy eq (Ne.symm ne)⟩)

end GroupOptimization.GeneralDeltaIP.PathClass
