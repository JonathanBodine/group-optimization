import GeneralDeltaChallenges.AstraDiskSphere

/-! # Extending a correspondence from compact parameter spaces -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace I] [TopologicalSpace J]
  {f : I → X} {g : I → Y} {u : J → X} {v : J → Y}
  {A B : Set X} {P Q : Set Y}

structure Align (f : I → X) (g : I → Y) (A : Set X) (P : Set Y) : Prop where
  left : Continuous f
  right : Continuous g
  coversLeft : range f = A
  coversRight : range g = P
  fibers : ∀ i j, f i = f j ↔ g i = g j

lemma Align.merge (h : Align f g A P) (h' : Align u v B Q)
    (hk : ∀ i j, f i = u j ↔ g i = v j) :
    Align (Sum.elim f u) (Sum.elim g v) (A ∪ B) (P ∪ Q) := by
  have hr : ∀ {E : Type} (a : I → E) (b : J → E),
      range (Sum.elim a b) = range a ∪ range b := by
    intro E a b
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact Or.inl (mem_range_self _)
      | inr i => exact Or.inr (mem_range_self _)
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  refine ⟨h.left.sumElim h'.left,h.right.sumElim h'.right,?_,?_,?_⟩
  · rw [hr,h.coversLeft,h'.coversLeft]
  · rw [hr,h.coversRight,h'.coversRight]
  · rintro (i|i) (j|j)
    · exact h.fibers _ _
    · exact hk _ _
    · exact eq_comm.trans ((hk j i).trans eq_comm)
    · exact h'.fibers _ _

lemma Align.realize [CompactSpace I] [T2Space X] [T2Space Y] (h : Align f g A P) :
    ∃ e : A ≃ₜ P, ∀ i (a : A), a.val = f i → (e a).val = g i := by
  let m := fun i ↦ (f i,g i)
  let R := range m
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_range (h.left.prodMk h.right))
  let a : R → A := fun r ↦ ⟨r.val.1, by
    obtain ⟨_,i,rfl⟩ := r
    rw [← h.coversLeft]
    exact mem_range_self _⟩
  let b : R → P := fun r ↦ ⟨r.val.2, by
    obtain ⟨_,i,rfl⟩ := r
    rw [← h.coversRight]
    exact mem_range_self _⟩
  have ha : Function.Bijective a := by
    constructor
    · rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ e
      have he : f i = f j := congrArg Subtype.val e
      exact Subtype.ext (Prod.ext he ((h.fibers i j).mp he))
    · rintro ⟨x,hx⟩
      rw [← h.coversLeft] at hx
      obtain ⟨i,rfl⟩ := hx
      exact ⟨⟨_,mem_range_self i⟩,rfl⟩
  have hb : Function.Bijective b := by
    constructor
    · rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ e
      have he : g i = g j := congrArg Subtype.val e
      exact Subtype.ext (Prod.ext ((h.fibers i j).mpr he) he)
    · rintro ⟨y,hy⟩
      rw [← h.coversRight] at hy
      obtain ⟨i,rfl⟩ := hy
      exact ⟨⟨_,mem_range_self i⟩,rfl⟩
  let ea := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a ha)
    (show Continuous a from continuous_subtype_val.fst.subtype_mk _)
  let eb := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b hb)
    (show Continuous b from continuous_subtype_val.snd.subtype_mk _)
  refine ⟨ea.symm.trans eb,fun i x hx ↦ ?_⟩
  have he : x = ea ⟨_,mem_range_self i⟩ := Subtype.ext hx
  rw [he,Homeomorph.trans_apply,ea.symm_apply_apply]
  rfl

end GroupOptimization.GeneralDeltaIP.Astra.Disk
