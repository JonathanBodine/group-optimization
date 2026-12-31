import GeneralDeltaIP.SwitchContract.Basic
import GeneralDeltaIP.GridRead.Results

/-! # Contracting the cells of a graph model with extra readings -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Function Replication Grid BoxGrid Finset
open scoped Classical

theorem contract : Contract := by
  intro I E F V W _ _ A a z l r q model
  have edges (i) : ∃ e, (q (a e) = l i ∧ q (z e) = r i) ∨
      (q (a e) = r i ∧ q (z e) = l i) := model.edges i
  choose g ends using edges
  have inj : Injective g := by
    intro i j eq
    apply model.simple.2
    have h := ends i
    rw [eq] at h
    rcases h with ⟨s,t⟩|⟨s,t⟩ <;> rcases ends j with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨t.symm.trans v,s.symm.trans u⟩
    exact .inl ⟨t.symm.trans v,s.symm.trans u⟩
  let P : Set (E ⊕ I) := Sum.inl '' {e | q (a e) = q (z e)}
  let f : F ⊕ I → E ⊕ I := Sum.map g id
  have off (k) : f k ∉ P := by
    rintro ⟨e,he,eq⟩
    cases k with
    | inr i => exact Sum.inl_ne_inr eq
    | inl j =>
      have same : e = g j := Sum.inl.inj eq
      subst e
      change q (a (g j)) = q (z (g j)) at he
      apply model.simple.1 j
      rcases ends j with ⟨h,k⟩|⟨h,k⟩
      · exact h.symm.trans (he.trans k)
      exact k.symm.trans (he.symm.trans h)
  have evaluate (u : Bits W) :
      Sum.elim (Subdivision.diff (ZMod 2) a z (u ∘ q)) (applyRows A (u ∘ q)) ∘ f =
      Sum.elim (Subdivision.diff (ZMod 2) l r u) (applyRows (collect A q) u) := by
    funext k
    cases k with
    | inl i =>
      change u (q (z (g i))) - u (q (a (g i))) = u (r i) - u (l i)
      rcases ends i with ⟨h,k⟩|⟨h,k⟩
      · rw [h,k]
      rw [h,k]
      exact (by decide : ∀ b c : ZMod 2, b - c = c - b) _ _
    | inr i => exact congrFun ((collectRows A q).1 u).symm i
  refine (readMinor _ _).mpr ⟨P,f,inj.sumMap injective_id,off,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,pin,rfl⟩
    choose v back using model.onto
    let u := x ∘ v
    have eq : x = u ∘ q := by
      funext b
      refine model.cells (q b) x ?_ b rfl _ (back _)
      intro e ha hz
      have same : q (a e) = q (z e) := (show q (a e) = q b from ha).trans
        (show q (z e) = q b from hz).symm
      exact (sub_eq_zero.mp (show x (z e) - x (a e) = 0 from pin _ ⟨e,same,rfl⟩)).symm
    refine ⟨u,?_⟩
    rw [eq]
    exact (evaluate u).symm
  rintro ⟨u,rfl⟩
  refine ⟨_,⟨u ∘ q,rfl⟩,?_,evaluate u⟩
  rintro _ ⟨e,he,rfl⟩
  change u (q (z e)) - u (q (a e)) = 0
  exact sub_eq_zero.mpr (congrArg u (Eq.symm he))

theorem transfer : Transfer := by
  intro I V W _ _ A q X fixed ind
  let j : X → q '' X := fun v ↦ ⟨q v,Set.mem_image_of_mem q v.property⟩
  apply LinearIndependent.of_comp (read (ZMod 2) j)
  have eq : read (ZMod 2) j ∘ restrictions (collect A q) (q '' X) = restrictions A X := by
    funext i v
    change collect A q i (q v) = A i v
    unfold collect
    rw [sum_eq_single_of_mem v.val (mem_univ _)]
    · simp
    intro u _ ne
    exact ite_eq_right (fun h ↦ ne (fixed _ v.property _ h))
  rwa [eq]

end GroupOptimization.GeneralDeltaIP.Switch
