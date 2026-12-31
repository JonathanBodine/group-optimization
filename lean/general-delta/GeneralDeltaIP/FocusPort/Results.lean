import GeneralDeltaIP.FocusPort.Basic

/-! # The three nonzero directions of a represented binary plane -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Block Function Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D R : Set E}

omit [Fintype E] in
private theorem sum_port (hr : Simplifies U R) (represented : Wing.Shows U D Set.univ)
    {i j : R} (hi : i ∈ ports U D R) (hj : j ∈ ports U D R) (ne : i ≠ j) :
    ∃ k ∈ ports U D R, k ≠ i ∧ k ≠ j ∧ ∀ x ∈ U, x k.val = x i.val + x j.val := by
  have diff : ∃ x ∈ U, x i.val ≠ x j.val := by
    by_contra! all
    exact ne (Subtype.ext (hr.distinct _ i.property _ j.property all))
  obtain ⟨y,hy,ny⟩ := diff
  let col : E → (Bits E →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  let a := col i.val + col j.val
  have reads : Wing.Reads U D a := by
    intro x hx off
    change x i.val + x j.val = 0
    have zero : Set.EqOn x 0 D := fun u hu ↦ off u hu
    rw [hi x hx zero,hj x hx zero,zero_add]
  have nz : a y ≠ 0 := (by decide : ∀ b c : ZMod 2, b ≠ c → b+c ≠ 0) _ _ ny
  obtain ⟨v,_,readV⟩ := represented a reads ⟨y,hy,nz⟩
  obtain ⟨w,hw,copy⟩ := (hr.cover v).resolve_left (fun all ↦ nz ((readV _ hy).symm.trans (all _ hy)))
  let k : R := ⟨w,hw⟩
  have eq (x) (hx : x ∈ U) : x k.val = x i.val + x j.val := (copy _ hx).symm.trans (readV _ hx)
  refine ⟨k,?_,?_,?_,eq⟩
  · exact fun x hx off ↦ (eq x hx).trans (reads x hx (fun _ hl ↦ off hl))
  · intro same
    obtain ⟨x,hx,live⟩ := hr.live _ j.property
    have e := eq _ hx
    rw [same] at e
    exact live (add_left_cancel (e.symm.trans (add_zero _).symm))
  · intro same
    obtain ⟨x,hx,live⟩ := hr.live _ i.property
    have e := eq _ hx
    rw [same] at e
    exact live (add_right_cancel (e.symm.trans (zero_add _).symm))

/-- Two distinct ports force their sum, exhausting the three possible readings. -/
theorem portShape : PortShape := by
  intro E _ U D R hr rank state
  rcases state with low | represented
  · exact .inl (portSmall U D R hr low)
  by_cases small : (ports U D R).Subsingleton
  · exact .inl small
  obtain ⟨i,hi,j,hj,ne⟩ := Set.not_subsingleton_iff.mp small
  obtain ⟨k,hk,ki,kj,eq⟩ := sum_port hr represented hi hj ne
  let e : Fin 3 → R := ![i,j,k]
  have inj : Injective e := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [e] at h ⊢ <;> grind
  have sub : Set.range e ⊆ ports U D R := by
    rintro _ ⟨u,rfl⟩
    fin_cases u
    · exact hi
    · exact hj
    · exact hk
  have card : (Set.range e).ncard = 3 := by rw [Set.ncard_range_of_injective inj,Nat.card_fin]
  have le := port_count hr rank
  have ran := Set.eq_of_subset_of_ncard_le sub (by omega)
  refine .inr ⟨e,inj,ran,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_project.mp hz
  change x i.val + x j.val + x k.val = 0
  rw [eq _ hx,CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.Focus
