import GroupOptimization.DeltaModularIP.Shared.Grid.Dual
import GroupOptimization.DeltaModularIP.Shared.Perimeter.Ends

/-! # Repeated cliques and survival under a bounded change of space -/

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Clique Replication

variable {p r : ℕ}

private def block (x : Fin r × Edge p) : Edge (r*p) :=
  ⟨(finProdFinEquiv (x.1,x.2.val.1),finProdFinEquiv (x.1,x.2.val.2)),by
    exact Nat.add_lt_add_right (show x.2.val.1.val < x.2.val.2.val from x.2.property)
      (p*x.1.val)⟩

private theorem block_inj : Function.Injective (block (r := r) (p := p)) := by
  rintro ⟨i,e⟩ ⟨j,d⟩ eq
  have left : (i,e.val.1) = (j,d.val.1) :=
    finProdFinEquiv.injective (congrArg (fun x ↦ x.val.1) eq)
  have right : (i,e.val.2) = (j,d.val.2) :=
    finProdFinEquiv.injective (congrArg (fun x ↦ x.val.2) eq)
  exact Prod.ext (Prod.mk.inj left).1
    (Subtype.ext (Prod.ext (Prod.mk.inj left).2 (Prod.mk.inj right).2))

/-- The edges internal to the vertex blocks realize independent cliques. -/
theorem copiesOfClique :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision in
    ∀ p r : ℕ, HasMinor (Clique.gradient (r*p)) (Grid.repeated (Clique.gradient p) r) := by
  intro p r
  have eq : copies (gradient (r*p)) block = Grid.repeated (gradient p) r := by
    ext z
    rw [Grid.repeated,Submodule.mem_iInf]
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩ i
      exact ⟨fun v ↦ u (finProdFinEquiv (i,v)),rfl⟩
    intro hz
    have each (i : Fin r) : ∃ u, difference p u = fun e ↦ z (i,e) := hz i
    choose u hu using each
    let v (x : Fin (r*p)) := u (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    refine ⟨_,⟨v,rfl⟩,?_⟩
    funext x
    obtain ⟨i,e⟩ := x
    change v (finProdFinEquiv (i,e.val.1)) - v (finProdFinEquiv (i,e.val.2)) = z (i,e)
    simp only [v,Equiv.symm_apply_apply]
    exact congrFun (hu i) e
  rw [← eq]
  exact Minor.refl.has.read_inj block_inj

theorem nearClique :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision in
    ∀ {E : Type} [Fintype E] (U X : Space E) (p b : ℕ),
      distance U X ≤ b → HasMinor U (Clique.gradient ((2*b+1)*p)) →
        HasMinor X (Clique.gradient p) := by
  intro E _ U X p b close large
  obtain ⟨Y,minor,dist⟩ := Grid.transferMinor U X _ (large.trans (copiesOfClique p (2*b+1)))
  exact minor.trans (Grid.goodBlock _ _ Y (by omega))

end GroupOptimization.DeltaModularIP.Shared.RationalWall

/-! # Reducing tensions and completing a projection with exact cost -/

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Binary Relations Replication Subdivision Saturation Module
open scoped Classical

/-- Flooring the potentials preserves every integral difference. -/
theorem tensionReduction :
    open Finset Matrix Function Cap in
    ∀ {V I : Type} [Fintype V] [Fintype I] (a z : I → V),
      modTwo (tension ℚ a z) = tension (ZMod 2) a z := by
  intro V I _ _ a z
  ext x
  rw [mem_modTwo]
  constructor
  · rintro ⟨w,⟨p,eq⟩,rfl⟩
    refine ⟨fun v ↦ (⌊p v⌋ : ZMod 2),?_⟩
    funext i
    have step : p (z i) = p (a i) + (w i : ℚ) := by
      have h : p (z i) - p (a i) = (w i : ℚ) := congrFun eq i
      rw [← h,add_sub_cancel]
    change (⌊p (z i)⌋ : ZMod 2) - (⌊p (a i)⌋ : ZMod 2) = (w i : ZMod 2)
    rw [step,Int.floor_add_intCast,Int.cast_add,add_sub_cancel_left]
  rintro ⟨u,rfl⟩
  choose p lift using fun v ↦ ZMod.intCast_surjective (u v)
  refine ⟨fun i ↦ p (z i) - p (a i),⟨fun v ↦ (p v : ℚ),?_⟩,?_⟩
  · funext i
    exact (Int.cast_sub _ _).symm
  funext i
  change ((p (z i) - p (a i) : ℤ) : ZMod 2) = u (z i) - u (a i)
  rw [Int.cast_sub,lift,lift]

/-- Lift only a complement of the old projection in the new one. -/
theorem complete :
    open Finset Matrix Function Cap in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (f : I → E) (Y : Space I),
      Injective f → copies U f ≤ Y →
        ∃ X : Space E, U ≤ X ∧ copies X f = Y ∧ distance U X = distance (copies U f) Y := by
  intro E I _ _ U f Y inj sub
  let r := read (ZMod 2) f
  have onto : Function.Surjective r := by
    intro x
    exact ⟨Function.extend f x 0,funext fun i ↦ inj.extend_apply x 0 i⟩
  obtain ⟨g,inv⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let P := copies U f
  obtain ⟨W,compl⟩ := Submodule.exists_isCompl P
  let D := W ⊓ Y
  have total : P ⊔ D = Y := by
    refine le_antisymm (sup_le sub inf_le_right) ?_
    intro x hx
    have mem : x ∈ P ⊔ W := compl.sup_eq_top.ge Submodule.mem_top
    obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp mem
    exact Submodule.mem_sup.mpr ⟨p,hp,w,⟨hw,(Y.add_mem_iff_right (sub hp)).mp hx⟩,rfl⟩
  have zero : P ⊓ D = ⊥ := (compl.disjoint.mono_right inf_le_left).eq_bot
  let X := U ⊔ D.map g
  have image : copies X f = Y := by
    change (U ⊔ D.map g).map r = Y
    rw [Submodule.map_sup,← Submodule.map_comp,inv,Submodule.map_id]
    exact total
  have le : U ≤ X := le_sup_left
  refine ⟨X,le,image,le_antisymm ?_ ?_⟩
  · have dim := Submodule.finrank_sup_add_finrank_inf_eq P D
    rw [total,zero,finrank_bot,add_zero] at dim
    have cost := Submodule.finrank_map_le g D
    have rank := Submodule.finrank_sup_add_finrank_inf_eq U (D.map g)
    rw [distance_of_le le,distance_of_le sub]
    change finrank (ZMod 2) ↥(U ⊔ D.map g) - finrank (ZMod 2) U ≤
      finrank (ZMod 2) Y - finrank (ZMod 2) P
    rw [dim,Nat.add_sub_cancel_left,Nat.sub_le_iff_le_add,add_comm]
    exact ((Nat.le_add_right _ _).trans_eq rank).trans (Nat.add_le_add_left cost _)
  rw [← image]
  exact distance_map_le U X r

end GroupOptimization.DeltaModularIP.Shared.RationalWall

/-! # Rank loss on restriction to a list of coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Binary Cap Module Replication Saturation

private theorem rank_on_range {E I K : Type} [Field K] (U : Submodule K (E → K))
    (f : I → E) : finrank K (copies U f) = finrank K (project U (Set.range f)) := by
  let g : I → Set.range f := Set.rangeFactorization f
  have onto : Function.Surjective g := Set.rangeFactorization_surjective
  have eq : copies (project U (Set.range f)) g = copies U f := by
    change copies (copies U (Subtype.val : Set.range f → E)) g = _
    rw [copies_comp]
    rfl
  rw [← eq]
  exact (Submodule.equivMapOfInjective _ (read_injective onto) _).finrank_eq.symm

/-- Repeated coordinates do not increase the loss either. -/
theorem projectionLoss_le {E I : Type} [Fintype E] [Fintype I]
    (L : Submodule ℚ (E → ℚ)) (f : I → E) :
    distance (copies (modTwo L) f) (modTwo (copies L f)) ≤ Nat.log 2 (rho L) := by
  rw [distance_of_le (copies_modTwo_le f L),finrank_modTwo,rank_on_range,rank_on_range]
  exact rank_loss_le_log_rho L (Set.range f)

theorem projectionLoss :
    open Finset Matrix Function in
    open scoped Classical in
    open Relations Subdivision in
    ∀ {E I : Type} [Fintype E] [Fintype I] (L : Submodule ℚ (E → ℚ)) (f : I → E),
      Injective f → copies (modTwo L) f ≤ modTwo (copies L f) ∧
        distance (copies (modTwo L) f) (modTwo (copies L f)) ≤ Nat.log 2 (rho L) :=
  fun L f _ ↦ ⟨copies_modTwo_le f L,projectionLoss_le L f⟩

end GroupOptimization.DeltaModularIP.Shared.RationalWall
