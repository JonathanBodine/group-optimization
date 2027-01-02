import GroupOptimization.DeltaModularIP.Shared.Grid.Count
import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableMetric

/-! # Equations before applying the incidence map -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E F I V M W : Type} {a z : I → V} {T S : Relations.Rel F V} {U : Relations.Rel F I}
    {d : I → ℕ} {w : Bits F} {u : Bits V} {x : Bits I} {y : Bits (F ⊕ V)}

variable [Fintype F] [Fintype V]

theorem elim_dual :
    Sum.elim w u ∈ dual T ↔ ∀ t ∈ T, phys F V t ⬝ᵥ w = marks F V t ⬝ᵥ u := by
  rw [mem_dual]
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
  rw [dotProduct,Fintype.sum_sum_type]
  change phys F V t ⬝ᵥ w + marks F V t ⬝ᵥ u = 0 ↔ _
  exact ⟨fun h ↦ add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm),
    fun h ↦ by rw [h,CharTwo.add_self_eq_zero]⟩

theorem equations :
    ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (T : Relations.Rel F V)
      (w : Bits F) (x : Bits I),
        Sum.elim w x ∈ display a z T ↔ ∃ u, diff (ZMod 2) a z u = x ∧
          ∀ t ∈ T, phys F V t ⬝ᵥ w = marks F V t ⬝ᵥ u := by
  intro F V I _ _ a z T w x
  constructor
  · rintro ⟨y,hy,eq⟩
    have left : phys F V y = w := funext fun i ↦ congrFun eq (.inl i)
    refine ⟨marks F V y,funext fun i ↦ congrFun eq (.inr i),elim_dual.mp ?_⟩
    rw [← left,show Sum.elim (phys F V y) (marks F V y) = y by ext (i|i) <;> rfl]
    exact hy
  rintro ⟨u,rfl,eq⟩
  exact ⟨_,elim_dual.mpr eq,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PotentialTable

end

/-! # Recovering a table from a display with full tension projection -/

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open Binary Relations Replication Subdivision Matrix
open scoped Classical

variable {F V I : Type} [Fintype F] [Fintype V]

theorem faithful_iff_full (T : Relations.Rel F V) :
    Faithful T ↔ (dual T).map (marks F V) = ⊤ := by
  constructor
  · intro inj
    apply top_unique
    intro u _
    rw [← dual_dual ((dual T).map (marks F V))]
    refine mem_dual.mpr fun x hx ↦ ?_
    have mem : Sum.elim (0 : Bits F) x ∈ T := by
      rw [← dual_dual T]
      refine mem_dual.mpr fun y hy ↦ ?_
      have eq := mem_dual.mp hx _ (show marks F V y ∈ (dual T).map (marks F V) from
        ⟨y,hy,rfl⟩)
      simpa [dotProduct,Fintype.sum_sum_type,marks] using eq
    have zero := inj mem T.zero_mem (show phys F V (Sum.elim (0 : Bits F) x) = phys F V 0 by
      rw [map_zero]; rfl)
    have xz : x = 0 := funext fun i ↦ congrFun zero (.inr i)
    rw [xz,zero_dotProduct]
  intro full x hx y hy eq
  funext i
  cases i with
  | inl e => exact congrFun eq e
  | inr v =>
    have mem : Pi.single v 1 ∈ (dual T).map (marks F V) := by rw [full]; trivial
    obtain ⟨z,hz,mark⟩ := mem
    have split (t : Bits (F ⊕ V)) (ht : t ∈ T) :
        phys F V t ⬝ᵥ phys F V z + t (.inr v) = 0 := by
      have h : phys F V t ⬝ᵥ phys F V z + marks F V t ⬝ᵥ marks F V z = 0 := by
        have a := mem_dual.mp hz t ht
        rw [dotProduct,Fintype.sum_sum_type] at a
        exact a
      rw [mark,dotProduct_single,mul_one] at h
      exact h
    have h := split x hx
    rw [eq] at h
    exact add_left_cancel (h.trans (split y hy).symm)

theorem recovery :
    open Finset Module Function Cap Saturation in
    ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (U : Relations.Rel F I),
      U.map (marks F I) = tension (ZMod 2) a z →
        Faithful (canonical a z U) ∧ Balanced a z (canonical a z U) ∧
          EvenMarks (canonical a z U) ∧ display a z (canonical a z U) = U := by
  intro F V I _ _ a z U full
  have lift (x : Bits (F ⊕ I)) (u : Bits V)
      (eq : marks F I x = diff (ZMod 2) a z u) :
      emit F a z (Sum.elim (phys F I x) u) = x := by
    funext i
    cases i with
    | inl e => rfl
    | inr j => exact congrFun eq.symm j
  have balance : Balanced a z (canonical a z U) := by
    intro t ht u hu
    have mem : Sum.elim (0 : Bits F) u ∈ U.comap (emit F a z) := by
      have eq : emit F a z (Sum.elim (0 : Bits F) u) = 0 := by
        funext i
        cases i with
        | inl e => rfl
        | inr j => exact congrFun hu j
      exact Submodule.mem_comap.mpr (eq.symm ▸ U.zero_mem)
    have h := mem_dual.mp ht _ mem
    rw [dotProduct_comm] at h
    simpa [dotProduct,Fintype.sum_sum_type,marks] using h
  refine ⟨(faithful_iff_full _).mpr ?_,balance,?_,?_⟩
  · rw [canonical,dual_dual]
    apply top_unique
    intro u _
    have mem : diff (ZMod 2) a z u ∈ U.map (marks F I) := by
      rw [full]; exact ⟨u,rfl⟩
    obtain ⟨x,hx,eq⟩ := mem
    exact ⟨Sum.elim (phys F I x) u,Submodule.mem_comap.mpr ((lift x u eq).symm ▸ hx),rfl⟩
  · intro t ht
    have zero : diff (ZMod 2) a z 1 = 0 := by ext; simp [diff]
    simpa [dotProduct,marks] using balance t ht 1 zero
  rw [display,canonical,dual_dual]
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact hy
  intro x hx
  have mem : marks F I x ∈ tension (ZMod 2) a z := by
    rw [← full]; exact ⟨x,hx,rfl⟩
  obtain ⟨u,eq⟩ := mem
  exact ⟨_,Submodule.mem_comap.mpr ((lift x u eq.symm).symm ▸ hx),lift x u eq.symm⟩

theorem projection :
    open Finset Module Function Cap Saturation in
    ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (T : Relations.Rel F V),
      Faithful T → (display a z T).map (marks F I) = tension (ZMod 2) a z := by
  intro F V I _ _ a z T faithful
  apply le_antisymm
  · rintro _ ⟨_,⟨y,_,rfl⟩,rfl⟩
    exact ⟨marks F V y,rfl⟩
  rintro _ ⟨u,rfl⟩
  have mem : u ∈ (dual T).map (marks F V) := by
    rw [(faithful_iff_full _).mp faithful]; trivial
  obtain ⟨y,hy,rfl⟩ := mem
  exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PotentialTable

/-! # Completing a labelled tension projection to a potential display -/

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open Function Relations Replication Subdivision
open scoped Classical

theorem completion :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {E I : Type} [Fintype E] (f : I → E), Injective f →
      ∃ (F : Type) (_ : Fintype F) (e : F ⊕ I ≃ E), ∀ i, e (.inr i) = f i := by
  intro E I _ f inj
  let F := ↥(Set.range f)ᶜ
  let e : F ⊕ I ≃ E := (Equiv.sumComm F I).trans
    ((Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl F)).trans
      (Equiv.Set.sumCompl (Set.range f)))
  exact ⟨F,inferInstance,e,fun _ ↦ rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PotentialTable

/-! # Choosing a coordinate basis among the physical labels -/

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open Binary Relations Function Mark TableEdit
open scoped Classical

theorem pivots :
    open Finset Matrix Module Cap Saturation in
    open Replication Subdivision in
    ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V), Faithful T →
      ∃ (I : Type) (_ : Fintype I) (p : I → F) (f : Chart I (F ⊕ V)),
        Injective p ∧ Identity (Sum.inl ∘ p) f ∧ LinearMap.range f = T := by
  intro F V _ _ T faithful
  let W := T.map (phys F V)
  obtain ⟨B,_,span,rank⟩ := Grid.Maximum.basis W ∅ Set.univ
  have empty : rk W ∅ = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using Grid.Capacity.card W ∅)
  simp only [Set.empty_union,empty,zero_add] at span rank
  have basis : Grid.IsBasis W B := ⟨rank,span⟩
  have all : project W B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact rank
  let r := (restrictCoords (ZMod 2) B).comp ((phys F V).domRestrict T)
  have bij : Bijective r := by
    constructor
    · intro x y eq
      apply Subtype.ext
      apply faithful x.property y.property
      exact basis.unique ⟨x.val,x.property,rfl⟩ ⟨y.val,y.property,rfl⟩
        (fun i hi ↦ congrFun eq ⟨i,hi⟩)
    intro y
    have mem : y ∈ project W B := all.ge Submodule.mem_top
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := mem
    exact ⟨⟨x,hx⟩,rfl⟩
  let e := LinearEquiv.ofBijective r bij
  refine ⟨B,inferInstance,Subtype.val,T.subtype.comp e.symm.toLinearMap,
    Subtype.val_injective,fun x i ↦ congrFun (e.apply_symm_apply x) i,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (e.symm x).property
  intro hy
  exact ⟨e ⟨y,hy⟩,congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)⟩

theorem full :
    open Finset Matrix Module Cap Saturation in
    open Replication Subdivision in
    ∀ {F V I : Type} (p : I → F) (f : Chart I (F ⊕ V)), Identity (Sum.inl ∘ p) f →
      Faithful (LinearMap.range f) := by
  rintro F V I p f identity _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
  apply congrArg f
  funext i
  exact (identity x i).symm.trans ((congrFun eq (p i)).trans (identity y i))

end GroupOptimization.DeltaModularIP.Shared.PotentialTable
