import GeneralDeltaIP.CutReduction.Uncross

/-! # The cut system for a family of corners

Use one residual table per corner and one singleton table per bit.
The singleton tables return the linear part of the price and do not
contribute any active scopes. A cut belongs to the domain exactly when
every residual table is nonempty.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]

abbrev Index (I : Type) := I ⊕ I × Fin 3

variable (T : I → TransferTable G) (c : I → Fin 3 → V)

def fixed (X : Finset V) (i : I) (j : Fin 3) : Tag G :=
  if c i j ∈ X then (T i).price (basis j) else 0

theorem fixed_sum (X : Finset V) (i : I) :
    ∑ j, fixed T c X i j = (T i).price (trace (c i) X) := by
  rw [read_sum, map_sum, picked, sum_filter]
  rfl

def support : Index I → Finset V
  | .inl i => low (T i) (c i)
  | .inr (i, j) => {c i j}

def table : Index I → Finset V → Finset (Tag G)
  | .inl i, X => offers (T i) (trace (c i) X)
  | .inr (i, j), X => {fixed T c X i j}

private theorem table_uncross (i : Index I) (X Y : Finset V)
    (a : Tag G) (ha : a ∈ table T c i X) (b : Tag G) (hb : b ∈ table T c i Y) :
    ∃ u ∈ table T c i (X ∩ Y), ∃ v ∈ table T c i (X ∪ Y), u + v = a + b := by
  rcases i with i|⟨i, j⟩
  · exact uncross ha hb
  simp only [table, mem_singleton] at ha hb
  subst a b
  refine ⟨_, mem_singleton_self _, _, mem_singleton_self _, ?_⟩
  by_cases hx : c i j ∈ X <;> by_cases hy : c i j ∈ Y <;> simp [fixed, hx, hy]

variable [Fintype V]

def domain : Finset (Finset V) :=
  univ.filter (fun X ↦ ∀ i, (offers (T i) (trace (c i) X)).Nonempty)

theorem mem_domain {X : Finset V} :
    X ∈ domain T c ↔ ∀ i, (offers (T i) (trace (c i) X)).Nonempty := by
  simp [domain]

private theorem closed {X Y} (hx : X ∈ domain T c) (hy : Y ∈ domain T c) :
    X ∩ Y ∈ domain T c ∧ X ∪ Y ∈ domain T c := by
  have both (i) : (offers (T i) (trace (c i) (X ∩ Y))).Nonempty ∧
      (offers (T i) (trace (c i) (X ∪ Y))).Nonempty := by
    obtain ⟨a, ha⟩ := (mem_domain T c).mp hx i
    obtain ⟨b, hb⟩ := (mem_domain T c).mp hy i
    obtain ⟨u, hu, v, hv, _⟩ := uncross ha hb
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact ⟨(mem_domain T c).mpr fun i ↦ (both i).1, (mem_domain T c).mpr fun i ↦ (both i).2⟩

def system : CutSystem (Index I) V G where
  L := domain T c
  ring := ⟨fun _ hx _ hy ↦ (closed T c hx hy).2, fun _ hx _ hy ↦ (closed T c hx hy).1⟩
  empty := by
    apply (mem_domain T c).mpr
    intro i
    rw [show trace (c i) ∅ = 0 by ext; simp [trace, delta, bits]]
    exact ⟨0, offers_zero _⟩
  full := by
    apply (mem_domain T c).mpr
    intro i
    rw [show trace (c i) univ = 0 by ext; simp [trace, delta, bits]]
    exact ⟨0, offers_zero _⟩
  scope := support T c
  size := by
    rintro (i|⟨i, j⟩)
    · exact low_size _ _
    simp [support]
  A := table T c
  offers := by
    rintro (i|⟨i, j⟩) X hX
    · exact (mem_domain T c).mp hX i
    exact ⟨_, mem_singleton_self _⟩
  depends := by
    rintro (i|⟨i, j⟩) X _ Y _ same
    · exact depends same
    have mem := congrArg (fun S ↦ c i j ∈ S) same
    simp only [support, mem_inter, mem_singleton, and_true, eq_iff_iff] at mem
    simp [table, fixed, mem]
  uncross := fun i X _ Y _ ↦ table_uncross T c i X Y

end GroupOptimization.GeneralDeltaIP.Packing.CutReduction
