import GroupOptimization.DeltaModularIP.Shared.QuotientDevice.Full

/-! # Passive coordinates and disjoint sets of marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

def Forces (s : M → C) (V : Space M) (A : Set M) :=
  {c | ∃ z ∈ V, support z ⊆ A ∧ c ∈ s '' support z}

def Consistent (s : M → C) (V : Space M) :=
  ∀ A B, Disjoint A B → Disjoint (Forces s V A) (Forces s V B)

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

end

/-! # Expanding a layout of the marked coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

def Bound (t : E → C) (b : ℕ) := ∀ i, (fiber t i).ncard ≤ b

def Follows (t : E → C) (s : M → C) (U : Space E) (V : Space M) :=
  ∀ X : Set C, cutOrder U (t ⁻¹' X) ≤ cutOrder V (s ⁻¹' X)

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

end

/-! # Layout transfer inside an arbitrary subcollection of cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

def within (s : M → C) (X : Set C) := s ∘ (Subtype.val : ↥(s ⁻¹' X) → M)

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

end

/-! # Layouts of small sets and unions of bounded fibers -/

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Binary Relations
open scoped Classical

/-- Attach fibers one at a time. Every intermediate union has the
prescribed cut bound, and each fiber brings its own layout. -/
private theorem assemble {E C : Type} [Fintype C] (U : Space E) (t : E → C)
    (X : Set C) (k : ℕ) (single : ∀ c ∈ X, Layout U k (t ⁻¹' {c}))
    (cuts : ∀ Y ⊆ X, cutOrder U (t ⁻¹' Y) ≤ k) : Layout U k (t ⁻¹' X) := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => exact .leaf (by simp) (cuts _ Set.Subset.rfl)
  | @insert c X fresh _ ih =>
    have sub := Set.subset_insert c X
    have left := single c (Set.mem_insert c X)
    have right := ih (fun i hi ↦ single i (sub hi)) (fun Y h ↦ cuts Y (h.trans sub))
    have top := cuts _ Set.Subset.rfl
    rw [← Set.singleton_union,Set.preimage_union] at top ⊢
    apply Layout.fork _ left right top
    exact Set.disjoint_left.mpr fun i hi hx ↦ fresh ((show t i = c from hi) ▸
      (show t i ∈ X from hx))

theorem small :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Block Device Mark Grid in
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (b : ℕ), S.ncard ≤ b → Layout U b S := by
  intro E _ U S b size
  have cuts (Y : Set E) (sub : Y ⊆ S) : cutOrder U Y ≤ b := by
    apply (cutOrder_le_card U Y).trans
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard sub).trans size
  exact assemble U id S b (fun i hi ↦
    .leaf (by simp) (cuts _ (Set.singleton_subset_iff.mpr hi))) cuts

theorem bundles :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Block Device Mark Grid in
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (X : Set C) (b w : ℕ),
      Bound t b → (∀ Y ⊆ X, cutOrder U (t ⁻¹' Y) ≤ w) → Layout U (b + w) (t ⁻¹' X) := by
  intro E C _ _ U t X b w bound cuts
  exact assemble U t X (b+w)
    (fun c _ ↦ small U _ _ ((bound c).trans (Nat.le_add_right _ _)))
    (fun Y sub ↦ (cuts Y sub).trans (Nat.le_add_left _ _))

end GroupOptimization.DeltaModularIP.Shared.BlockWidth

/-! # Cell sizes and shapes after restricting to a family of cells -/

namespace GroupOptimization.DeltaModularIP.Shared.BlockWidth

open Binary Block Device

private theorem absent {E C : Type} {t : E → C} {X : Set C} {i : C}
    (out : i ∉ X) : fiber (within t X) i = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro e he
  exact out ((show t e.val = i from he) ▸ (show t e.val ∈ X from e.property))

theorem withinSize :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Mark Grid in
    ∀ {E C : Type} [Fintype E] (t : E → C) (X : Set C) (b : ℕ),
      (∀ i ∈ X, (fiber t i).ncard ≤ b) → Bound (within t X) b := by
  intro E C _ t X b size i
  by_cases hi : i ∈ X
  · refine le_trans ?_ (size i hi)
    exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h ↦ h) Subtype.val_injective.injOn
  simp [absent hi]

theorem withinCells :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Mark Grid in
    ∀ {M C : Type} (V : Space M) (s : M → C) (X : Set C),
      (∀ i, Shape V (fiber s i)) → ∀ i, Shape (project V (s ⁻¹' X)) (fiber (within s X) i) := by
  intro M C V s X shape i
  by_cases hi : i ∈ X
  · rcases shape i with small | ⟨e,inj,all,even⟩
    · exact .inl fun _ hx _ hy ↦ Subtype.ext (small hx hy)
    have tag (j) : s (e j) = i := all.subset ⟨j,rfl⟩
    let d : Fin 3 → ↥(s ⁻¹' X) := fun j ↦ ⟨e j,show s (e j) ∈ X from (tag j).symm ▸ hi⟩
    refine .inr ⟨d,fun _ _ h ↦ inj (congrArg Subtype.val h),?_,?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨j,rfl⟩
        exact tag j
      intro x hx
      obtain ⟨j,hj⟩ := all.symm.subset (show x.val ∈ fiber s i from hx)
      exact ⟨j,Subtype.ext hj⟩
    rintro _ ⟨z,hz,rfl⟩
    exact even z hz
  rw [absent hi]
  exact .inl Set.subsingleton_empty

end GroupOptimization.DeltaModularIP.Shared.BlockWidth
