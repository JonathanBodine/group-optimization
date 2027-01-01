import GeneralDeltaIP.Paper6.ArityTrim
import GeneralDeltaIP.TerminalPairs.Results
import GeneralDeltaIP.TerminalThin.Results

/-! # The private projection at a two-level partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E J R : Type} {A X : Space E} {S D : Set E} {q p : E → J}
  {g : Bits E →ₗ[F] Bits R} {x : Bits E}

def Single (q : E → J) (D : Set E) :=
  ∀ ⦃i⦄, i ∈ D → ∀ ⦃j⦄, j ∈ D → q i = q j

def Three (q : E → J) (D : Set E) :=
  ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, q x ≠ q y ∧ q x ≠ q z ∧ q y ≠ q z

def width (A : Space E) (g : Bits E →ₗ[F] Bits R) (D : Set E) :=
  finrank F ((keep A D).map g)

/-- Properties of the physical partition after dropping clique labels. -/
structure Levels (A : Space E) (g : Bits E →ₗ[F] Bits R) (q p : E → J) : Prop where
  inside : LinearMap.ker g ≤ A
  coarse : Refines q p
  thin : ∀ j, width A g (fiber q j) ≤ 1
  small : ∀ j, width A g (fiber p j) ≤ 2
  wide : ∀ j, Single q (fiber p j) ∨ Three q (fiber p j)
  low : ∀ j D, D ⊆ fiber p j → Whole q D → width A g D ≤ 1 → Single q D
  high : ∀ D, Whole p D → width A g D ≤ 2 →
    (∀ i ∈ D, ¬keep A (fiber p (p i)) ≤ A) →
    Single p D ∨ (¬ Three q D ∧ 2 ≤ width A g D)

theorem supported_keep (h : x ∈ keep A D) : support x ⊆ D := by
  obtain ⟨y,_,rfl⟩ := Wing.mem_keep_iff.mp h
  exact Set.support_indicator_subset ..

theorem mask_mem (S : Set E) (h : x ∈ A) : S.indicator x ∈ keep A S :=
  Wing.mem_keep_iff.mpr ⟨x,h,rfl⟩

theorem mask_inside (sub : S ⊆ D) (h : x ∈ keep A D) : S.indicator x ∈ keep A S := by
  obtain ⟨y,hy,rfl⟩ := Wing.mem_keep_iff.mp h
  rw [Set.indicator_indicator,Set.inter_eq_self_of_subset_left sub]
  exact mask_mem S hy

theorem keep_self (h : x ∈ A) (sub : support x ⊆ S) : x ∈ keep A S :=
  Wing.mem_keep_iff.mpr ⟨x,h,Set.indicator_eq_self.mpr sub⟩

theorem masked (sub : S ⊆ D) (x : Bits E) :
    S.indicator (D.indicator x) = S.indicator x := by
  rw [Set.indicator_indicator,Set.inter_eq_self_of_subset_left sub]

theorem whole_fiber (q : E → J) (j : J) : Whole q (fiber q j) :=
  fun _ _ eq mem ↦ eq.symm.trans mem

theorem covered (w : Whole q D) {i : E} (hi : i ∈ D) : fiber q (q i) ⊆ D :=
  fun _ hj ↦ w (Eq.symm hj) hi

theorem Single.whole (h : Single q D) (w : Whole q D) {i : E} (hi : i ∈ D) :
    D = fiber q (q i) :=
  Set.Subset.antisymm (fun _ hj ↦ h hj hi) (covered w hi)

def splitSpace (A : Space E) (p : E → J) : Space E where
  carrier := {x | ∀ j, (fiber p j).indicator x ∈ keep A (fiber p j)}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro x y hx hy j
    convert Submodule.add_mem _ (hx j) (hy j) using 1
    ext i
    by_cases h : i ∈ fiber p j <;> simp [h]
  smul_mem' := by
    intro a x hx j
    convert Submodule.smul_mem _ a (hx j) using 1
    ext i
    by_cases h : i ∈ fiber p j <;> simp [h]

theorem split_mem : x ∈ splitSpace A p ↔
    ∀ j, (fiber p j).indicator x ∈ keep A (fiber p j) := Iff.rfl

theorem split_independent (A : Space E) (p : E → J) :
    Clique.Independent (splitSpace A p) p := by
  intro T x hx j
  by_cases h : j ∈ T
  · rw [masked (show fiber p j ⊆ p ⁻¹' T from fun i hj ↦ (show p i ∈ T from Eq.symm hj ▸ h))]
    exact (split_mem.mp hx) j
  have dis : Disjoint (fiber p j) (p ⁻¹' T) :=
    Set.disjoint_left.mpr fun i hi t ↦ h ((show p i = j from hi) ▸ t)
  rw [Set.indicator_indicator,Set.disjoint_iff_inter_eq_empty.mp dis]
  simp
  exact Submodule.zero_mem _

theorem split_piece (A : Space E) (p : E → J) (j : J) :
    piece (splitSpace A p) p j = keep A (fiber p j) := by
  ext x
  rw [mem_piece]
  constructor
  · rintro ⟨hx,sub⟩
    change support x ⊆ fiber p j at sub
    have bit := (split_mem.mp hx) j
    rwa [Set.indicator_eq_self.mpr sub] at bit
  intro hx
  have sub := supported_keep hx
  refine ⟨fun k ↦ ?_,sub⟩
  by_cases eq : k = j
  · subst k
    rwa [Set.indicator_eq_self.mpr sub]
  have empty : (fiber p k).indicator x = 0 := by
    funext i
    by_cases hi : i ∈ fiber p k
    · rw [Set.indicator_of_mem hi]
      exact by_contra fun ne ↦ eq (Eq.trans (Eq.symm hi) (sub ne))
    exact Set.indicator_of_notMem hi _
  rw [empty]
  exact Submodule.zero_mem _

theorem Levels.stage (h : Levels A g q p) :
    Stage A (fun _ ↦ ()) g (splitSpace A p) p := by
  refine ⟨fun _ hx j ↦ mask_mem _ hx,fun _ _ _ ↦ rfl,split_independent _ _,fun j ↦ ?_⟩
  rw [split_piece]
  exact h.small j

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
