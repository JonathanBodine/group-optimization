import GeneralDeltaIP.GridCo.Basic

/-! # A lightest cocircuit loses at most a factor of two on restriction -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F C D : Set E}

theorem Lightest.le_word (light : Lightest U F C D) (flat : Flat U F)
    {x : Bits E} (hx : x ∈ U) (live : (activeOn F x).Nonempty) :
    (D ∩ C).ncard ≤ (D ∩ activeOn F x).ncard := by
  obtain ⟨A,sub,co⟩ := (coSupport U F flat).2.2 x hx live
  exact (light.2 A co).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ sub))

/-- The two lifts agree on the hyperplane and have complementary supports off it. -/
theorem coHalf : CoHalf := by
  intro E _ U F C D flat light B co
  obtain ⟨x,hx,sx⟩ := light.1.word flat
  obtain ⟨y,hy,sy⟩ := co.word light.1.flat
  have same (i : E) (hi : i ∈ F \ C) : (x+y) i = y i := by
    have z : x i = 0 := by
      by_contra nz
      exact hi.2 (sx.subset ⟨hi.1,nz⟩)
    rw [Pi.add_apply,z,zero_add]
  obtain ⟨e,he⟩ := co.nonempty
  have live := sy.symm.subset he
  have lo := light.le_word flat hy ⟨e,live.1.1,live.2⟩
  have lo' := light.le_word flat (U.add_mem hx hy) ⟨e,live.1.1,by
    rw [same e live.1]
    exact live.2⟩
  let A := D ∩ activeOn F y
  let A' := D ∩ activeOn F (x+y)
  have union : A ∪ A' ⊆ (D ∩ C) ∪ (D ∩ B) := by
    intro i hi
    by_cases mem : i ∈ C
    · exact Or.inl ⟨hi.elim (fun h ↦ h.1) (fun h ↦ h.1),mem⟩
    right
    rcases hi with ⟨hd,hf,nz⟩ | ⟨hd,hf,nz⟩
    · exact ⟨hd,sy.subset ⟨⟨hf,mem⟩,nz⟩⟩
    · rw [same i ⟨hf,mem⟩] at nz
      exact ⟨hd,sy.subset ⟨⟨hf,mem⟩,nz⟩⟩
  have inter : A ∩ A' ⊆ D ∩ B := by
    rintro i ⟨⟨hd,hf,nz⟩,_,_,both⟩
    refine ⟨hd,sy.subset ⟨⟨hf,?_⟩,nz⟩⟩
    intro mem
    have cancel : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
    exact both (cancel _ _ (sx.symm.subset mem).2 nz)
  have up := (Set.ncard_le_ncard union).trans (Set.ncard_union_le _ _)
  have up' := Set.ncard_le_ncard inter
  have count := Set.ncard_union_add_ncard_inter A A'
  change (D ∩ C).ncard ≤ A.ncard at lo
  change (D ∩ C).ncard ≤ A'.ncard at lo'
  omega

end GroupOptimization.GeneralDeltaIP.Grid
