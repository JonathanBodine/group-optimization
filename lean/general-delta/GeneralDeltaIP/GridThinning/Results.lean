import GeneralDeltaIP.GridThinning.One

/-! # Repeated thinning of a common list of right indices -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open scoped Classical

namespace Thinning

/-- Process a left circuit, then recurse on the remaining circuits.
The first circuit's outcome persists under all further restrictions. -/
theorem repeat_choice (m b : ℕ) (pos : 3 ≤ b) :
    ∃ r : ℕ, b ≤ r ∧
      ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
        (M : Set E → T → Set E),
        A.ncard = m → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, ProperPart (M C i) C) →
        ∃ Q ⊆ B, Q.ncard = b ∧ ∀ C ∈ A, ∃ u, Uniform C (M C) Q u := by
  induction m with
  | zero =>
    refine ⟨b,le_rfl,?_⟩
    intro E T _ _ A B M empty count _
    refine ⟨B,Set.Subset.rfl,count,?_⟩
    intro C c
    have := (Set.ncard_pos A.toFinite).mpr ⟨C,c⟩
    omega
  | succ m ih =>
    obtain ⟨r,br,more⟩ := ih
    refine ⟨r * 2^r,br.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
    intro E T _ _ A B M size count proper
    obtain ⟨C,c⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
    obtain ⟨R,rb,num,u,uniform⟩ := oneSide C (M C) B r (pos.trans br) count.ge (proper C c)
    have left : (A \ {C}).ncard = m := by
      rw [Set.ncard_sdiff_singleton_of_mem c,size]
      omega
    obtain ⟨Q,qr,out,all⟩ := more (A \ {C}) R M left num
      (fun D d i hi ↦ proper D d.1 i (rb hi))
    refine ⟨Q,qr.trans rb,out,?_⟩
    intro D d
    by_cases eq : D = C
    · subst D
      exact ⟨u,uniform.mono qr⟩
    exact all D ⟨d,eq⟩

end Thinning

theorem bothSides : BothSides := by
  intro l b _ pos
  obtain ⟨r,br,choose⟩ := Thinning.repeat_choice (2*l) b pos
  refine ⟨r,by omega,?_⟩
  intro E T _ _ A B M size count proper
  obtain ⟨Q,qb,num,all⟩ := choose A B M size count proper
  choose! color good using all
  obtain ⟨L,la,n,u,same⟩ := Thinning.common A color l (by rw [Fintype.card_bool,size])
  refine ⟨L,la,Q,qb,n,num,u,?_⟩
  intro C c
  rw [← same C c]
  exact good C (la c)

end GroupOptimization.GeneralDeltaIP.Grid
