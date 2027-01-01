import GeneralDeltaIP.AstraDisk.CollapseCycle

/-! # D.55. Contracting a proper subset of each disjoint cycle -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E I : Type} {a b m : E → Plane} {J K : E × Bool → Set Plane}
    {H B F : Set E} {e f : E} {W : Set Plane} {S : I → Set E} {N : Set Sphere}

lemma Identifies.insert {φ : Plane → Plane}
    (h : Identifies (moveEnd (a e) (b e) ∘ a) (moveEnd (a e) (b e) ∘ b) F φ) :
    Identifies a b (insert e F) (φ ∘ moveEnd (a e) (b e)) := by
  constructor
  · rintro f (eq|n)
    · subst f
      simp [moveEnd]
    exact h.1 f n
  intro P p z
  have equiv (w) : P (moveEnd (a e) (b e) w) ↔ P w := by
    unfold moveEnd
    split
    · subst w
      exact (p e (.inl rfl)).symm
    exact Iff.rfl
  apply Iff.trans _ (equiv z)
  apply h.2 P
  intro f n
  exact (equiv (a f)).trans ((p f (.inr n)).trans (equiv (b f)).symm)

lemma moveEnd.off {z : Plane} (n : z ∉ a '' insert e F ∪ b '' insert e F) :
    z ≠ a e ∧ moveEnd (a e) (b e) z ∉
      (moveEnd (a e) (b e) ∘ a) '' F ∪ (moveEnd (a e) (b e) ∘ b) '' F := by
  have ne : z ≠ a e := fun h ↦ n (.inl ⟨e,.inl rfl,h.symm⟩)
  have no : z ≠ b e := fun h ↦ n (.inr ⟨e,.inl rfl,h.symm⟩)
  refine ⟨ne,?_⟩
  rw [moveEnd,ite_eq_right ne]
  rintro (⟨f,k,w⟩|⟨f,k,w⟩) <;> rw [comp_apply,moveEnd] at w <;> split at w
  · exact no w.symm
  · exact n (.inl ⟨f,.inr k,w⟩)
  · exact no w.symm
  exact n (.inr ⟨f,.inr k,w⟩)

lemma graphTrace.avoid (h : B ⊆ H)
    (eq : ∀ i : E × Bool, i.1 ∈ H →
      (OnePoint.some '' K i) \ N = (OnePoint.some '' J i) \ N)
    (within : OnePoint.some '' graphTrace J B ⊆ N) : OnePoint.some '' graphTrace K B ⊆ N := by
  rintro _ ⟨w,m,rfl⟩
  obtain ⟨i,n,k⟩ := graphTrace.mem.mp m
  by_contra off
  have u := (eq i (h n)).le ⟨⟨w,k,rfl⟩,off⟩
  exact off (within ⟨w,graphTrace.mem.mpr ⟨i,n,OnePoint.coe_injective.mem_set_image.mp u.1⟩,rfl⟩)

theorem contractCycles : ContractCycles := by
  intro E I _ _ a b m J H W g S sub c F
  induction F, toFinite F using Set.Finite.induction_on generalizing a b J H W S with
  | empty =>
    intro _ _ N _ _
    refine ⟨id,J,⟨by simp,fun _ _ _ ↦ Iff.rfl⟩,?_,fun _ _ ↦ ⟨rfl,fun _ ↦ rfl⟩,?_,?_⟩
    · simpa using g
    · simpa using c
    simp
  | @insert e F off _ ih =>
    intro edges more N op inside
    obtain ⟨i,n⟩ := mem_iUnion.mp (edges (.inl rfl))
    have ne : (S i \ {e}).Nonempty := by
      obtain ⟨f,h,d⟩ := more i
      exact ⟨f,h,fun eq ↦ d (.inl eq)⟩
    obtain ⟨K,d,agree,c',side⟩ := g.collapse sub c n ne op
      ((image_mono (graphTrace.inc (mem_insert e F))).trans inside)
    have live : F ⊆ H \ {e} := by
      intro f p
      obtain ⟨j,k⟩ := mem_iUnion.mp (edges (.inr p))
      exact ⟨sub j k,fun eq ↦ off ((show f = e from eq) ▸ p)⟩
    have cover : F ⊆ ⋃ j, S j \ {e} := by
      intro f p
      obtain ⟨j,k⟩ := mem_iUnion.mp (edges (.inr p))
      exact mem_iUnion.mpr ⟨j,k,(live p).2⟩
    have rem (j) : ((S j \ {e}) \ F).Nonempty := by
      obtain ⟨f,h,k⟩ := more j
      exact ⟨f,⟨h,fun u ↦ k (.inl u)⟩,fun u ↦ k (.inr u)⟩
    have win := graphTrace.avoid live (fun u h ↦ (agree u h).1)
      ((image_mono (graphTrace.mono (subset_insert e F))).trans inside)
    obtain ⟨φ,L,ident,d',agree',c'',side'⟩ := ih d (fun j ↦ S j \ {e})
      (fun j ↦ sdiff_subset_sdiff_left (sub j)) c' cover rem N op win
    have diff (B : Set E) : B \ insert e F = (B \ {e}) \ F := by
      ext
      simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff]
      tauto
    refine ⟨_,L,ident.insert,?_,?_,?_,?_⟩
    · rw [diff]
      rw [image_image] at d'
      exact d'
    · intro u h
      rw [diff] at h
      have f := agree u h.1
      have k := agree' u h
      refine ⟨k.1.trans f.1,fun no ↦ ?_⟩
      have t := moveEnd.off no
      exact (k.2 (by rw [firstEnd.map]; exact t.2)).trans (f.2 t.1)
    · simp_rw [diff]
      exact c''
    intro j p q hp hq
    rw [diff]
    exact (side j p q hp hq).trans (side' j p q hp hq)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
