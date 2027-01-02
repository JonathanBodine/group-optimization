import GroupOptimization.DeltaModularIP.Shared.TableCut.TableBands
import GroupOptimization.DeltaModularIP.Shared.TableEdit.TableMerge

/-! # Extending a section of the marked projection one block at a time -/

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Relations Replication
open scoped Classical

private theorem inverse_exists {E I : Type} (W : Space E) (p : I → E) :
    ∃ b, Inverse W p b := by
  let r := (read (ZMod 2) p).comp W.subtype
  obtain ⟨lift,right⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,agree⟩ := lift.exists_extend
  refine ⟨W.subtype.comp q,fun x ↦ (q x).property,?_⟩
  intro y hy
  let v : W := ⟨y,hy⟩
  change r (q (r v)) = r v
  have eq : q (r v) = lift (r.rangeRestrict v) := DFunLike.congr_fun agree (r.rangeRestrict v)
  rw [eq]
  exact congrArg Subtype.val (DFunLike.congr_fun right (r.rangeRestrict v))

theorem sectionMap :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {E I C : Type} [Fintype C] (W : Space E) (p : I → E) (t : E → C),
      Masked W t → ∃ g, Inverse W p g ∧ Respects p t g := by
  intro E I C _ W p t masked
  obtain ⟨b,mem,inv⟩ := inverse_exists W p
  let clip (c : C) : Chart I I := {
    toFun := ((t ∘ p) ⁻¹' {c}).indicator
    map_add' := by
      intro x y
      funext i
      by_cases h : t (p i) = c <;> simp [Set.indicator,h]
    map_smul' := by
      intro a x
      funext i
      by_cases h : t (p i) = c <;> simp [Set.indicator,h] }
  let g : Chart I E := {
    toFun := fun x e ↦ b (clip (t e) x) e
    map_add' := by intro x y; funext e; simp
    map_smul' := by intro a x; funext e; simp }
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x
    have eq : g x = ∑ c, (t ⁻¹' {c}).indicator (b (clip c x)) := by
      funext e
      rw [Finset.sum_apply,Finset.sum_eq_single (t e)]
      · exact (Set.indicator_of_mem (show e ∈ t ⁻¹' {t e} from rfl) _).symm
      · intro c _ ne
        exact Set.indicator_of_notMem (show e ∉ t ⁻¹' {c} from Ne.symm ne) _
      · simp
    rw [eq]
    exact W.sum_mem fun c _ ↦ masked c _ (mem _)
  · intro y hy
    funext i
    let c := t (p i)
    let v := (t ⁻¹' {c}).indicator y
    have eq : clip c (read (ZMod 2) p y) = read (ZMod 2) p v := by
      funext j
      by_cases h : t (p j) = c <;> simp [clip,v,Set.indicator,h]
    change b (clip c (read (ZMod 2) p y)) (p i) = y (p i)
    rw [eq]
    exact (congrFun (inv v (masked c y hy)) i).trans
      (Set.indicator_of_mem (show p i ∈ t ⁻¹' {c} from rfl) y)
  intro i e ne
  have zero : clip (t e) (Pi.single i 1) = 0 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [clip,Set.indicator,ne]
    simp [clip,Set.indicator,h]
  change b (clip (t e) (Pi.single i 1)) e = 0
  rw [zero,map_zero]
  rfl

end GroupOptimization.DeltaModularIP.Shared.TableEdit

/-! # Normalizing the block comparison with the original pivots -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

theorem normalize :
    ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
      (p : I → E) (t : E → C) (f : Chart I E) (W : Space E),
      Identity p f → Masked W t →
        ∃ h, Identity p h ∧ Respects p t h ∧ loss f h ≤ 2 * distance (LinearMap.range f) W := by
  intro E I C _ _ _ p t f W id closed
  obtain ⟨g,inv,good⟩ := sectionMap W p t closed
  obtain ⟨h,i,r,c⟩ := restore p t f g id good
  exact ⟨h,i,r,c.trans (defect p f g W id inv)⟩

end GroupOptimization.DeltaModularIP.Shared.TableEdit

end

/-! # Extending a normalized chart on the pool to all coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Binary Relations TableCut
open scoped Classical

theorem chartCost :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {E I J : Type} [Fintype E] [Fintype I] [Fintype J] (f : Chart I E) (p : I → E)
      (P S T R : Set E) (m : ℕ) (s : J → Set E), Identity p f → Set.range p ⊆ P →
      TableCut.Family (LinearMap.range f) P S T R m s →
        ∃ (t : E → Option J) (g : Chart I E),
          (∀ j, ∀ e ∈ s j, t e = some j) ∧ (∀ e ∈ R, t e = none) ∧
          Identity p g ∧ loss f g ≤ 4*m ∧
          ∀ i e, e ∈ pool P S T R s → t (p i) ≠ t e → entry g i e = 0 := by
  intro E I J _ _ _ f p P S T R m s id sub fam
  let X := pool P S T R s
  let u := (mask X).comp f
  have pivots (i) : p i ∈ X := .inl (sub (Set.mem_range_self i))
  have agree (x) (e) (he : e ∈ X) : u x e = f x e := Set.indicator_of_mem he _
  have fixed : Identity p u := fun x i ↦ (agree x _ (pivots i)).trans (id x i)
  have eq : Block.keep (LinearMap.range f) X = LinearMap.range u := by
    ext x
    rw [Wing.mem_keep_iff]
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,rfl⟩
  obtain ⟨W,cost,t,groups,rest,closed⟩ := TableCut.split _ _ _ _ _ _ _ fam
  rw [eq] at cost
  obtain ⟨v,identity,obey,bound⟩ := normalize p t u W fixed closed
  let g := f - (u - v)
  have same (x) (e) (he : e ∈ X) : g x e = v x e := by simp [g,agree x e he]
  refine ⟨t,g,groups,rest,fun x i ↦ (same x _ (pivots i)).trans (identity x i),?_,?_⟩
  · have loss_eq : loss f g = loss u v := by
      unfold loss g
      rw [sub_sub_cancel]
    rw [loss_eq]
    omega
  exact fun i e he diff ↦ (same _ e he).trans (obey i e diff)

theorem spaceCost :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {E I : Type} [Fintype E] [Fintype I] (f g : Chart I E),
      distance (LinearMap.range f) (LinearMap.range g) ≤ loss f g := by
  intro E I _ _ f g
  let A := LinearMap.range f
  let B := LinearMap.range g
  let D := LinearMap.range (f - g)
  have left : A ⊔ B ≤ A ⊔ D := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,D.neg_mem ⟨x,rfl⟩,by simp⟩
  have right : A ⊔ B ≤ D ⊔ B := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by simp⟩
  have := Submodule.finrank_mono left
  have := Submodule.finrank_mono right
  have := Submodule.finrank_sup_add_finrank_inf_eq A D
  have := Submodule.finrank_sup_add_finrank_inf_eq D B
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  change distance A B ≤ Module.finrank (ZMod 2) D
  unfold distance
  omega

end GroupOptimization.DeltaModularIP.Shared.TableEdit
