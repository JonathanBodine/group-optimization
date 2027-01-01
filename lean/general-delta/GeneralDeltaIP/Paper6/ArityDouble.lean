import GeneralDeltaIP.Paper6.ArityPairs

/-! # Two distinct one-dimensional cells cannot cause a loss of rank -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E J R : Type} {A Y : Space E} {D : Set E}
  {g : Bits E →ₗ[F] Bits R} {q p : E → J}

theorem Three.missing (w : Whole q D) (small : ¬ Three q D)
    {x y} (hx : x ∈ D) (hy : y ∈ D) (ne : q x ≠ q y) :
    D = fiber q (q x) ∪ fiber q (q y) := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.union_subset (covered w hx) (covered w hy))
  by_cases eq : q x = q z
  · exact .inl eq.symm
  exact .inr (show q z = q y from by_contra fun neq ↦
    small ⟨_,hx,_,hy,_,hz,ne,eq,Ne.symm neq⟩)

theorem join_keep {S T : Set E} (dis : Disjoint S T) :
    keep A (S ∪ T) ≤ keep A S ⊔ keep A T := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Wing.mem_keep_iff.mp hx
  exact Submodule.mem_sup.mpr ⟨_,mask_mem _ hy,_,mask_mem _ hy,
    (Set.indicator_union_of_disjoint dis y).symm⟩

theorem Levels.single_of_two (h : Levels A g q p) [Fintype R]
    (w : Whole p D) (small : ¬ Three q D) (large : 2 ≤ width A g D)
    (bound : keep A D ≤ Y) (contain : A ≤ Y)
    {x y} (hx : x ∈ D) (hy : y ∈ D) (ne : p x ≠ p y) :
    keep A (fiber p (p x)) ≤ Y := by
  have d : q x ≠ q y := fun eq ↦ ne (h.coarse _ _ eq)
  have v : Whole q D := fun _ _ eq ↦ w (h.coarse _ _ eq)
  have eq := Three.missing v small hx hy d
  let U := keep A (fiber q (q x))
  let V := keep A (fiber q (q y))
  have sub : keep A D ≤ U ⊔ V := by
    rw [eq]
    apply join_keep
    exact Set.disjoint_left.mpr fun _ s t ↦ d (Eq.trans (Eq.symm s) t)
  have maps : (U ⊔ V).map g = (keep A D).map g := by
    symm
    apply Submodule.eq_of_le_of_finrank_le (Submodule.map_mono sub)
    rw [Submodule.map_sup]
    refine Nat.le_trans ?_ large
    have u : finrank F (U.map g) ≤ 1 := h.thin _
    have z : finrank F (V.map g) ≤ 1 := h.thin _
    have := Submodule.finrank_sup_add_finrank_inf_eq (U.map g) (V.map g)
    omega
  have cover : U ≤ Y := by
    intro a ha
    have m : g a ∈ (keep A D).map g := maps ▸
      (show g a ∈ (U ⊔ V).map g from ⟨a,Submodule.mem_sup_left ha,rfl⟩)
    obtain ⟨b,hb,eq⟩ := m
    exact (Y.sub_mem_iff_left (bound hb)).mp (contain (h.inside
      (LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self]))))
  have same : Single q (fiber p (p x)) :=
    (h.wide _).resolve_right (by
      rintro ⟨a,ha,b,hb,c,hc,ds⟩
      exact small ⟨_,covered w hx ha,_,covered w hx hb,_,covered w hx hc,ds⟩)
  rwa [same.whole (h.whole _) (show x ∈ fiber p (p x) from rfl)]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
