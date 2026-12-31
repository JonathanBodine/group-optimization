import GeneralDeltaChallenges.SurfaceOrder

/-! # Contracting trimmed arms to their barrier contacts -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations
open scoped Classical

theorem pull : Pull := by
  intro E V m a b H p D K L u trim tied
  let g (x : V) := if h : ∃ i, x ∈ L i then h.choose.val else x
  have onArm (i) (x) (hx : x ∈ L i) : g x = i.val := by
    have h : ∃ j, x ∈ L j := ⟨i,hx⟩
    have eq : h.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (trim.dis ne) h.choose_spec hx
    simp only [g,dite_eq_left h,eq]
  have outside (x) (hx : ∀ i, x ∉ L i) : g x = x := by
    simp [g,hx]
  refine ⟨g,⟨?_,?_⟩,?_,onArm,outside⟩
  · rintro e ⟨_,_,i,ha,hb⟩
    exact (onArm i _ ha).trans (onArm i _ hb).symm
  · intro w flat
    funext x
    change w (g x) = w x
    by_cases h : ∃ i, x ∈ L i
    · obtain ⟨i,hi⟩ := h
      rw [onArm i x hi]
      refine tied i w ?_ _ (trim.ends i) x hi
      rintro v hv z hz ⟨e,he,edge⟩
      by_cases same : a e = b e
      · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact congrArg w same
        exact congrArg w same.symm
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact flat e ⟨he,same,i,hv,hz⟩
      exact (flat e ⟨he,same,i,hz,hv⟩).symm
    rw [outside x (not_exists.mp h)]
  intro x hx
  by_cases h : ∃ i, x ∈ L i
  · obtain ⟨i,hi⟩ := h
    have eq := (Set.mem_insert_iff.mp (trim.small i hi)).resolve_right hx
    exact (onArm i _ hi).trans eq.symm
  exact outside x (not_exists.mp h)

end GroupOptimization.GeneralDeltaIP.Surface
