import GeneralDeltaIP.TerminalFive.Basic

/-! # Choosing a point omitted by two realized planes -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

namespace Five

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {B P R : Submodule (ZMod 2) K} {w a b : K} {X : Set K}

private theorem opposite (dim : rk B = 3) (sub : P ≤ B) (rank : rk P = 2)
    (aw : a ∈ B) (na : a ∉ P) (hw : w ∈ B) (nw : w ∉ P) (eq : a+b = w) : b ∈ P := by
  have full : P ⊔ lin {a} = B := by
    apply extend dim rank le_sup_left (sup_le sub
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr aw)))
    intro same
    exact na (same.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  rw [← full] at hw
  obtain ⟨x,hx,y,hy,sum⟩ := Submodule.mem_sup.mp hw
  rcases one_point hy with rfl | rfl
  · rw [add_zero] at sum
    exact (nw (sum ▸ hx)).elim
  have same := add_left_cancel ((add_comm y x).trans (sum.trans eq.symm))
  exact same ▸ hx

theorem choose (Q : Submodule (ZMod 2) K) (dim : rk B = 3) (hw : w ∈ B)
    (nw : w ≠ 0) (hp : Plane X B w P) (hr : Plane X B w R)
    (cardinal : ((P : Set K) ∪ (R : Set K)).ncard = 6)
    (ha : a ∈ B) (hb : b ∈ B) (eq : a+b = w)
    (out : a ∉ (P : Set K) ∪ (R : Set K))
    (away : b ∉ (P : Set K) ∪ (R : Set K)) (prefer : b ∈ Q → a ∈ Q) :
    Choice X Q B w a := by
  refine ⟨ha,fun z ↦ out (.inl (z.symm ▸ P.zero_mem)),
    fun z ↦ out (.inl (z.symm ▸ hp.2.2.1)),?_,?_⟩
  · intro L sub rank hit miss
    let C := (P : Set K) ∪ (R : Set K)
    have distinct : a ≠ b := fun h ↦ nw (eq.symm.trans (by rw [h,twice]))
    have inc : insert a (insert b C) ⊆ (B : Set K) :=
      Set.insert_subset ha (Set.insert_subset hb (Set.union_subset hp.1 hr.1))
    have all : insert a (insert b C) = (B : Set K) := by
      apply Set.eq_of_subset_of_ncard_le inc
      rw [card,dim,Set.ncard_insert_of_notMem
        (show a ∉ insert b C from fun h ↦ out (h.resolve_left distinct)),
        Set.ncard_insert_of_notMem away,cardinal]
      decide
    have no : b ∉ L := by
      intro mem
      rw [← eq] at hit
      exact miss ((L.add_mem_iff_left mem).mp hit)
    have cover : (L : Set K) ⊆ C := by
      intro x hx
      rcases all.ge (sub hx) with rfl | rfl | h
      · exact (miss hx).elim
      · exact (no hx).elim
      exact h
    rcases covered cover with l | r
    · have same := Submodule.eq_of_le_of_finrank_le l (hp.2.1.trans rank.symm).le
      rwa [same]
    have same := Submodule.eq_of_le_of_finrank_le r (hr.2.1.trans rank.symm).le
    rwa [same]
  intro L sub rank miss avoid le
  have aq := prefer (le (opposite dim sub rank ha avoid hw miss eq))
  have full : B ⊓ Q = B := by
    apply extend dim rank (le_inf sub le) inf_le_left
    intro same
    exact avoid (same.le ⟨ha,aq⟩)
  exact full.ge.trans inf_le_right

end Five

theorem chooseFive : ChooseFive := by
  intro K _ _ _ X Q B w dim hw nw repeated
  obtain ⟨x,hx,nx,dx⟩ := Five.other B (by omega) w
  obtain ⟨P,hp,_⟩ := repeated x hx nx dx
  obtain ⟨y,hy,ny,dy⟩ := Five.other P hp.2.1.ge w
  obtain ⟨R,hr,miss⟩ := repeated y (hp.1 hy) ny dy
  have diff : P ≠ R := fun eq ↦ miss (eq ▸ hy)
  have count := Five.union_planes dim hp.1 hr.1 hp.2.1 hr.2.1 diff
  have room : ¬ (B : Set K) ⊆ (P : Set K) ∪ (R : Set K) := by
    intro inc
    have bad := Set.ncard_le_ncard inc
    rw [Five.card,dim,count] at bad
    contradiction
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp room
  have away : a+w ∉ (P : Set K) ∪ (R : Set K) := by
    rintro (h|h)
    · exact out (.inl ((P.add_mem_iff_left hp.2.2.1).mp h))
    exact out (.inr ((R.add_mem_iff_left hr.2.2.1).mp h))
  have eq : a+(a+w) = w := by rw [← add_assoc, twice, zero_add]
  by_cases h : a+w ∈ Q
  · exact ⟨_, Five.choose Q dim hw nw hp hr count (B.add_mem ha hw) ha
      ((add_comm _ _).trans eq) away out (fun _ ↦ h)⟩
  exact ⟨_, Five.choose Q dim hw nw hp hr count ha (B.add_mem ha hw)
    eq out away (fun hit ↦ (h hit).elim)⟩

end GroupOptimization.GeneralDeltaIP.Terminal
