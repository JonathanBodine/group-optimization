import GeneralDeltaIP.Paper3.KpGainValue

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C : Type} {T : C → Set M} {R : C → M → ZMod 2 → Prop}
  {π : M ⊕ C → M ⊕ C} {σ : Bits (M ⊕ C)} {x y : M ⊕ C} {S : Set (M ⊕ C)}
  {w : C → Bits M} {a : ZMod 2} {d : ℕ}


theorem fixed_sub (allow : Allowed T R w) : (fixed T w).Sub (arms T R) := by
  rintro (x|i) (y|j) a e
  · exact False.elim e
  · exact ⟨e.1,e.2.symm ▸ allow _ _ e.1⟩
  · exact ⟨e.1,e.2.symm ▸ allow _ _ e.1⟩
  · exact False.elim e

theorem parallel_arms (allow : Allowed T R w) : Parallel (stars T) (arms T R) := by
  intro x y
  constructor
  · intro edge
    obtain ⟨a,adj⟩ := (fixed_parallel T w x y).mp edge
    exact ⟨a,fixed_sub allow adj⟩
  rintro ⟨a,edge⟩
  refine ⟨a,?_⟩
  cases x <;> cases y <;> first | exact False.elim edge | exact ⟨edge.1,trivial⟩

theorem replace_bit (allow : Allowed T R w) (edge : ((arms T R).shift σ).adj x y a) :
    ∃ w', Allowed T R w' ∧ ((fixed T w').shift σ).adj x y a ∧
      ∀ u v b, ((fixed T w).shift σ).adj u v b →
        ((fixed T w').shift σ).adj u v b ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  let E := fun (u v : M ⊕ C) ↦ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  let c := σ x + a + σ y
  let f := fun i t ↦ if E (.inl t) (.inr i) then c else w i t
  refine ⟨f,?_,?_,?_⟩
  · intro i t ht
    unfold f
    split_ifs with h
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact edge.2
    exact allow _ _ ht
  · cases x <;> cases y
    · exact False.elim edge
    · exact ⟨edge.1,(ite_eq_left (show E _ _ from .inl ⟨rfl,rfl⟩)).symm⟩
    · exact ⟨edge.1,(ite_eq_left (show E _ _ from .inr ⟨rfl,rfl⟩)).symm⟩
    · exact False.elim edge
  rintro (u|i) (v|j) b e
  · exact False.elim e
  · by_cases h : E (.inl u) (.inr j)
    · exact .inr h
    exact .inl ⟨e.1,e.2.trans (ite_eq_right h).symm⟩
  · by_cases h : E (.inl v) (.inr i)
    · rcases h with ⟨h,g⟩ | ⟨h,g⟩
      · exact .inr (.inr ⟨g,h⟩)
      exact .inr (.inl ⟨g,h⟩)
    exact .inl ⟨e.1,e.2.trans (ite_eq_right h).symm⟩
  · exact False.elim e

/-- No physical arm is used twice on a simple path in the image.
Retain all arms inside fibers and those incident with unused vertices. -/
theorem assign (allow : Allowed T R w)
    (path : Trip (((arms T R).shift σ).image π) 0 x y a S d) :
    ∃ w', Allowed T R w' ∧ Trip (((fixed T w').shift σ).image π) 0 x y a S d ∧
      ∀ u v b, ((fixed T w).shift σ).adj u v b →
        ((fixed T w').shift σ).adj u v b ∨ π u ≠ π v ∧ π u ∈ S ∧ π v ∈ S := by
  induction path with
  | nil x => exact ⟨w,allow,.nil _,fun _ _ _ e ↦ .inl e⟩
  | @step x z y a b S d edge away tail ih =>
    obtain ⟨ne,u,v,hu,hv,e⟩ := edge
    obtain ⟨w',hw',rest,keep⟩ := ih
    obtain ⟨f,hf,fe,change⟩ := replace_bit hw' e
    refine ⟨f,hf,.step ⟨ne,u,v,hu,hv,fe⟩ away (rest.transfer ?_),?_⟩
    · rintro i hi j hj c ⟨ij,s,t,hs,ht,g⟩
      refine ⟨ij,s,t,hs,ht,?_⟩
      rcases change _ _ _ g with g'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact g'
      · exact (away ((hs.symm.trans hu) ▸ hi)).elim
      exact (away ((ht.symm.trans hu) ▸ hj)).elim
    intro s t c g
    rcases keep _ _ _ g with g'|⟨diff,hs,ht⟩
    · rcases change _ _ _ g' with g''|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl g''
      · rw [hu,hv]
        exact .inr ⟨ne,Set.mem_insert _ _,Set.mem_insert_of_mem _ tail.left⟩
      rw [hu,hv]
      exact .inr ⟨ne.symm,Set.mem_insert_of_mem _ tail.left,Set.mem_insert _ _⟩
    exact .inr ⟨diff,Set.mem_insert_of_mem _ hs,Set.mem_insert_of_mem _ ht⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
