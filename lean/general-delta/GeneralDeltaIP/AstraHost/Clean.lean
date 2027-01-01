import GeneralDeltaIP.AstraHost.Join

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # One signed representative per nonzero direction

Putting the identity first gives all unit columns priority.
The selected representatives are still old columns. -/

variable {d n : ℕ} {x y : Fin d → ℤ}

theorem Dir.nz (h : Dir x y) (a : x ≠ 0) : y ≠ 0 := by
  rintro rfl
  rcases h with h|h <;> simp_all

theorem Dir.refl (x : Fin d → ℤ) : Dir x x := .inl rfl

theorem unit_inj {i j : Fin d}
    (h : Dir ((1 : Mat ℤ d d).col i) ((1 : Mat ℤ d d).col j)) : i = j := by
  by_contra ne
  rcases h with h|h <;> simpa [Matrix.one_apply,ne] using congrFun h i

namespace Clean

variable (A : Mat ℤ d n)

def augment := cjoin (1 : Mat ℤ d d) A

def keep := Finset.univ.filter fun i ↦ A.col i ≠ 0 ∧ ∀ j, Dir (A.col i) (A.col j) → i ≤ j

def chosen := keep (augment A)
def count := (chosen A).card
def matrix : Mat ℤ d (count A) := (augment A).submatrix id ((chosen A).orderEmbOfFin rfl)

theorem mem (i : Fin (count A)) :
    (matrix A).col i ≠ 0 ∧ ∀ j, Dir ((matrix A).col i) ((augment A).col j) →
      (chosen A).orderEmbOfFin rfl i ≤ j :=
  (Finset.mem_filter.mp ((chosen A).orderEmbOfFin_mem rfl i)).2

theorem distinct (i j : Fin (count A)) (h : Dir ((matrix A).col i) ((matrix A).col j)) :
    i = j :=
  ((chosen A).orderEmbOfFin rfl).injective
    (le_antisymm ((mem A i).2 _ h) ((mem A j).2 _ h.symm))

theorem units : UnitColumns (matrix A) := by
  refine from_units _ _ fun i ↦ ?_
  have h : Fin.castAdd n i ∈ chosen A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,fun j e ↦ ?_⟩
    · intro g
      simpa [augment] using congrFun g i
    induction j using Fin.addCases with
    | left j =>
      simp only [augment,cjoin_col_left] at e
      exact le_of_eq (congrArg (Fin.castAdd n) (unit_inj e))
    | right j => exact Fin.le_def.mpr (by simp; omega)
  obtain ⟨l,hl⟩ := show Fin.castAdd n i ∈ Set.range ((chosen A).orderEmbOfFin rfl) by simpa
  refine ⟨l,?_⟩
  change (augment A).col ((chosen A).orderEmbOfFin rfl l) = _
  rw [hl,augment,cjoin_col_left]

theorem select (i : Fin (count A)) (u : UnitColumns A) :
    ∃ j, (matrix A).col i = A.col j := by
  obtain ⟨I,h⟩ := u
  change ∃ j, (augment A).col ((chosen A).orderEmbOfFin rfl i) = A.col j
  generalize (chosen A).orderEmbOfFin rfl i = k
  induction k using Fin.addCases with
  | left k =>
    exact ⟨I k,(cjoin_col_left _ _ k).trans (congrArg (·.col k) h.symm)⟩
  | right k => exact ⟨k,cjoin_col_right ..⟩

theorem tu (u : UnitColumns A) (ht : A.IsTotallyUnimodular) : (matrix A).IsTotallyUnimodular := by
  choose J h using fun i ↦ select A i u
  have e : matrix A = A.submatrix id J := by ext l i; exact congrFun (h i) l
  rw [e]
  exact ht.submatrix _ _

theorem covers (j : Fin n) (h : A.col j ≠ 0) : ∃ i, Dir (A.col j) ((matrix A).col i) := by
  let X := Finset.univ.filter fun i ↦ Dir (A.col j) ((augment A).col i)
  have hx : X.Nonempty := ⟨Fin.natAdd d j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    .inl (cjoin_col_right _ _ j).symm⟩⟩
  let l := X.min' hx
  have rel : Dir (A.col j) ((augment A).col l) := (Finset.mem_filter.mp (X.min'_mem hx)).2
  have hl : l ∈ chosen A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rel.nz h,
    fun k g ↦ X.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rel.trans g⟩)⟩
  obtain ⟨i,e⟩ := show l ∈ Set.range ((chosen A).orderEmbOfFin rfl) by simpa
  refine ⟨i,?_⟩
  change Dir _ ((augment A).col ((chosen A).orderEmbOfFin rfl i))
  rw [e]
  exact rel

theorem covered (h : x ≠ 0) {j} (g : Dir x (A.col j)) :
    ∃ i, Dir x ((matrix A).col i) := by
  obtain ⟨i,e⟩ := covers A j (g.nz h)
  exact ⟨i,g.trans e⟩

theorem bound {ι : Type} [Fintype ι] (u : UnitColumns A) (f : ι → Fin d → ℤ)
    (cover : ∀ j, A.col j ≠ 0 → ∃ i, Dir (A.col j) (f i)) : count A ≤ Fintype.card ι := by
  have h (i) : ∃ l, Dir ((matrix A).col i) (f l) := by
    obtain ⟨j,e⟩ := select A i u
    have z := (mem A i).1
    rw [e] at z ⊢
    exact cover j z
  choose g hg using h
  have inj : Function.Injective g := fun i j e ↦ distinct A i j
    ((hg i).trans (e.symm ▸ (hg j).symm))
  exact (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_injective _ inj)

theorem size (u : UnitColumns A) : count A ≤ n := by
  simpa using bound A u A.col fun j _ ↦ ⟨j,.refl _⟩

end Clean

end GroupOptimization.GeneralDeltaIP.Astra.Host
