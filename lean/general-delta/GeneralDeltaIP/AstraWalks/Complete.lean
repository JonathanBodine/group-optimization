import GeneralDeltaIP.AstraWalks.Objects

/-! # Pairing the selected positive and negative ends independently at every site -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {e : Transition f p} {S : Finset (Link f p)} {F : Finset P}
  {A : Finset (I ⊕ P)} {u : I ⊕ P}

variable [Fintype I] [Fintype P]

private abbrev Bij (f : I → Dart V) (p : P → State V) (A : Finset (I ⊕ P)) :=
  ∀ v, ↥(endsAt f p A (v,true)) ≃ ↥(endsAt f p A (v,false))

variable (g : Bij f p A)

private def arc (v : V) (x : ↥(endsAt f p A (v,true))) : Transition f p :=
  let a := (mem_filter.mp x.property).2.2
  let b := (mem_filter.mp (g v x).property).2.2
  ⟨(x.val,(g v x).val),spot_unique a b rfl (by simp),v,a,b⟩

private def used (g : Bij f p A) : Link f p → Prop
  | .inl e => ∃ v, ∃ x, arc g v x = e
  | .inr u => u ∉ A

private theorem used_ends {v : V} {x : ↥(endsAt f p A (v,true))} {z : Node I P}
    (m : z ∈ pair f p (.inl (arc g v x))) : z.1 ∈ A := by
  rcases transMem.mp m with rfl|rfl
  · exact (mem_filter.mp x.property).2.1
  exact (mem_filter.mp (g v x).property).2.1

private theorem trans_unique {v u : V} {a : ↥(endsAt f p A (v,true))}
    {b : ↥(endsAt f p A (u,true))}
    (m : z ∈ pair f p (.inl (arc g v a))) (n : z ∈ pair f p (.inl (arc g u b))) :
    arc g v a = arc g u b := by
  have av := (mem_filter.mp a.property).2.2
  have bv := (mem_filter.mp b.property).2.2
  have an := (mem_filter.mp (g v a).property).2.2
  have bn := (mem_filter.mp (g u b).property).2.2
  have z₁ : z = a.val ∨ z = (g v a).val := transMem.mp m
  have z₂ : z = b.val ∨ z = (g u b).val := transMem.mp n
  have eq : v = u := by
    rcases z₁ with rfl|rfl <;> rcases z₂ with e|e <;> grind
  subst u
  have h : a = b := by
    rcases z₁ with rfl|rfl <;> rcases z₂ with e|e
    · exact Subtype.ext e
    · grind
    · grind
    exact (g v).injective (Subtype.ext e)
  rw [h]

private theorem cover (z : Node I P) :
    (∃ e, used g e ∧ z ∈ pair f p e) ↔ z ∉ (opened A).image leaf := by
  constructor
  · rintro ⟨e|u,h,m⟩ w
    · obtain ⟨i,_,rfl⟩ := mem_image.mp w
      obtain ⟨s,t⟩ := transitionEnd m
      simp [leaf,spot] at t
    obtain ⟨i,t,rfl⟩ := mem_image.mp w
    obtain rfl : Sum.inr i = u := baseMem.mp m
    exact h (mem_filter.mp t).2
  intro h
  by_cases u : z.1 ∈ A
  · rcases endOrLeaf f p z with ⟨⟨v,c⟩,m⟩|⟨i,rfl⟩
    · cases c
      · let y : ↥(endsAt f p A (v,false)) := ⟨z,mem_filter.mpr ⟨mem_univ _,u,m⟩⟩
        refine ⟨.inl (arc g v ((g v).symm y)),⟨v,_,rfl⟩,transMem.mpr (.inr ?_)⟩
        exact congrArg Subtype.val ((g v).apply_symm_apply y).symm
      let x : ↥(endsAt f p A (v,true)) := ⟨z,mem_filter.mpr ⟨mem_univ _,u,m⟩⟩
      exact ⟨.inl (arc g v x),⟨v,_,rfl⟩,transMem.mpr (.inl rfl)⟩
    exact (h (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,u⟩))).elim
  exact ⟨.inr z.1,u,baseMem.mpr rfl⟩

private theorem complete : univ.filter (used g) ∈ links f p (opened A) := by
  apply in_pm.mpr
  constructor
  · ext z
    simpa [pair] using cover g z
  intro e m d n ne
  have a := (mem_filter.mp m).2
  have b := (mem_filter.mp n).2
  refine disjoint_left.mpr ?_
  intro z t s
  cases e with
  | inl e =>
    obtain ⟨v,x,rfl⟩ := a
    cases d with
    | inl d =>
      obtain ⟨u,y,rfl⟩ := b
      exact ne (congrArg Sum.inl (trans_unique g t s))
    | inr d => exact b ((baseMem.mp s) ▸ used_ends g t)
  | inr e =>
    cases d with
    | inl d =>
      obtain ⟨u,y,rfl⟩ := b
      exact a ((baseMem.mp t) ▸ used_ends g s)
    | inr d => exact ne (congrArg Sum.inr ((baseMem.mp t).symm.trans (baseMem.mp s)))

theorem realize (h : binary f p A) : ∃ S ∈ links f p (opened A), select f p S = A := by
  let g : Bij f p A := fun v ↦ Fintype.equivOfCardEq (by simpa using h v)
  refine ⟨_,complete g,?_⟩
  ext u
  simp [select,used]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
