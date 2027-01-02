import GroupOptimization.DeltaModularIP.Shared.Grid.Thinning

/-! # Two lists of demands with a common family of physical columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

def Spans (U : Space E) (P : Set E) := rk U P = finrank (ZMod 2) U

def cost (U : Space E) (P S T D : Set E) := rk U (S ∪ D) + rk U (T ∪ (P \ D))

def Lower (U : Space E) (P S T : Set E) (m : ℕ) :=
  ∀ D ⊆ P, finrank (ZMod 2) U + m ≤ cost U P S T D

def Tight (U : Space E) (P S T : Set E) (m : ℕ) (D : Set E) :=
  D ⊆ P ∧ cost U P S T D = finrank (ZMod 2) U + m

def MinimumOrder (U : Space E) (P S T : Set E) (m : ℕ) :=
  Lower U P S T m ∧ ∃ D, Tight U P S T m D

def Shows (U : Space E) (P S T : Set E) (m : ℕ) (H : Set E) :=
  H ⊆ P ∧ rk U H = H.ncard ∧ rk U H + m = finrank (ZMod 2) U ∧
    Spans U (S ∪ H) ∧ Spans U (T ∪ H)

end GroupOptimization.DeltaModularIP.Shared.TableCut

end

/-! # Splitting a family of minimum cuts into independent blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

def optimum (U : Space E) (A B : Set E) (m : ℕ) :=
  {D : Set E | A ⊆ D ∧ Disjoint D B ∧ cutOrder U D = m}

def Bands (U : Space E) (A B : Set E) (m : ℕ) (s : I → Set E) :=
  Grid.Connects U A B m ∧
    (∃ D ∈ optimum U A B m, ∀ i, Disjoint D (s i)) ∧
    ∀ i, ∃ D ∈ optimum U A B m, s i ⊆ D ∧ ∀ j, i ≠ j → Disjoint D (s j)

structure Pieces (U : Space E) (m : ℕ) (s : I → Set E) (A D : Set E)
    (R : I → Set E) : Prop where
  base : A ⊆ D
  order : cutOrder U A = m
  top : cutOrder U D = m
  apart : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  covers : ∀ i, s i ⊆ R i
  all : (⋃ i, R i) = D \ A
  tight : ∀ i, cutOrder U (A ∪ R i) = m ∧ cutOrder U (D \ R i) = m

def separate (U : Space E) (D : Set E) :=
  cutSum D (project U D) (project U Dᶜ)

def isolate (U : Space E) (A : Set E) :=
  cutSum A (project U A) (sectionSpace U Aᶜ)

def middle (U : Space E) (A D : Set E) := isolate (separate U D) A

end GroupOptimization.DeltaModularIP.Shared.TableCut

end

/-! # Simultaneous assignments to physical sides of minimum order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

def Accept (U : Space E) (P S T : Set E) (m : ℕ) (L R : Set E) :=
  ∃ D, Tight U P (S ∪ L) (T ∪ R) m D

def Record (U : Space E) (P : Set E) (allow : Set E → Set E → Prop)
    (S T : Set E) (m : ℕ) :=
  allow S T ∧ S.ncard = m ∧ T.ncard = m ∧ MinimumOrder U P S T m ∧
    ∀ A B, allow A B → ∀ n, Lower U P A B n → n ≤ m

end GroupOptimization.DeltaModularIP.Shared.TableCut

end

/-! # A near partition separating designated mark groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

variable {s : I → Set E}

/-- Each group can be the sole left group. The ungrouped marks in R
are always on the right. P contains the free physical columns. -/
structure Family (U : Space E) (P S T R : Set E) (m : ℕ) (s : I → Set E) : Prop where
  spans : Spans U P
  lo : Lower U P S T m
  left : Disjoint S (T ∪ R)
  free : Disjoint P (S ∪ T ∪ R ∪ ⋃ i, s i)
  rest : Disjoint (⋃ i, s i) (S ∪ T ∪ R)
  apart : ∀ i j, i ≠ j → Disjoint (s i) (s j)
  zero : Accept U P S T m ∅ (R ∪ ⋃ i, s i)
  single : ∀ i, Accept U P S T m (s i) (R ∪ ⋃ j, ⋃ (_ : j ≠ i), s j)

def pool (P S T R : Set E) (s : I → Set E) := P ∪ (S ∪ T ∪ R ∪ ⋃ i, s i)

def Separated (U : Space E) (R : Set E) (s : I → Set E) :=
  ∃ t : E → Option I,
    (∀ i, ∀ e ∈ s i, t e = some i) ∧ (∀ e ∈ R, t e = none) ∧
    ∀ i, ∀ x ∈ U, (t ⁻¹' {i}).indicator x ∈ U

end GroupOptimization.DeltaModularIP.Shared.TableCut

end

/-! # Tagging disjoint blocks and their common complement -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset

theorem groupTags :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Mark Block in
    ∀ {E I : Type} [Fintype I] (U : Space E) (R : Set E) (s J : I → Set E),
      (∀ i, s i ⊆ J i) → (∀ i, Disjoint (J i) R) →
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) →
      (∀ i, ∀ x ∈ U, (J i).indicator x ∈ U) → Separated U R s := by
  classical
  intro E I _ U R s J sub off apart closed
  let t (e : E) := if h : ∃ i, e ∈ J i then some h.choose else none
  have tag (i) (e) : t e = some i ↔ e ∈ J i := by
    unfold t
    split
    · rename_i h
      rw [Option.some.injEq]
      constructor
      · exact fun eq ↦ eq ▸ h.choose_spec
      intro hi
      by_contra ne
      exact Set.disjoint_left.mp (apart _ _ ne) h.choose_spec hi
    rename_i h
    exact iff_of_false (by simp) (fun hi ↦ h ⟨i,hi⟩)
  refine ⟨t,fun i e he ↦ (tag i e).mpr (sub i he),?_,?_⟩
  · intro e he
    have miss : ¬ ∃ i, e ∈ J i := by
      rintro ⟨i,hi⟩
      exact Set.disjoint_left.mp (off i) hi he
    simp [t,miss]
  have keep (i) (x) (hx : x ∈ U) : (t ⁻¹' {some i}).indicator x ∈ U := by
    rw [show t ⁻¹' {some i} = J i from Set.ext (tag i)]
    exact closed i x hx
  rintro (_|i) x hx
  · have eq : (t ⁻¹' {none}).indicator x =
        x - ∑ i, (t ⁻¹' {some i}).indicator x := by
      funext e
      rw [Pi.sub_apply,Finset.sum_apply]
      cases h : t e with
      | none => simp [h]
      | some i =>
        rw [sum_eq_single_of_mem i (mem_univ _)]
        · simp [h]
        intro j _ ne
        simp [h,Ne.symm ne]
    rw [eq]
    exact U.sub_mem hx (U.sum_mem fun i _ ↦ keep i x hx)
  exact keep i x hx

end GroupOptimization.DeltaModularIP.Shared.TableCut
