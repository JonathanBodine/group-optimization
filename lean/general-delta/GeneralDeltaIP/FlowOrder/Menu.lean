import GeneralDeltaIP.FlowOrder.Space
import GeneralDeltaIP.NumberLP.Tables

/-! # Finite enumeration of bounded-depth formulas -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open Stable

structure Menu (n : ℕ) where
  len : ℕ
  get : Fin len → Finset (Fin n)

namespace Menu

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}

def code (X : Menu n) : Value := .vec X.len fun i ↦ .mask (X.get i)

def has (X : Menu n) (B : Finset (Fin n)) := B ∈ Set.range X.get

def append (X Y : Menu n) : Menu n :=
  ⟨X.len+Y.len,Fin.append X.get Y.get⟩

@[simp] theorem has_append {X Y : Menu n} : (X.append Y).has A ↔ X.has A ∨ Y.has A := by
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left j => exact .inl ⟨j,(Fin.append_left ..).symm⟩
    | right j => exact .inr ⟨j,(Fin.append_right ..).symm⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨i.castAdd Y.len,Fin.append_left ..⟩
  exact ⟨i.natAdd X.len,Fin.append_right ..⟩

def one (A : Finset (Fin n)) : Menu n := ⟨1,fun _ ↦ A⟩

def grid (k : ℕ) (f : Fin k → Fin k → Finset (Fin n)) : Menu n :=
  ⟨k*k,fun i ↦ f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2⟩

theorem has_grid (f : Fin k → Fin k → Finset (Fin n)) (i j) : (grid k f).has (f i j) :=
  ⟨finProdFinEquiv (i,j),by simp [grid]⟩

def disks (d : Space n) (b : Bool) :=
  grid n fun x y ↦ ball d b x (if b then d.dist x y else d.dist y x)

def base (d : Space n) :=
  (one ∅).append ((one univ).append ((Menu.mk n below).append
    ((disks d false).append (disks d true))))

theorem has_disk (d : Space n) (b : Bool) (x : Fin n) (r : ℚ) :
    (base d).has (ball d b x r) := by
  let f := fun y ↦ if b then d.dist x y else d.dist y x
  by_cases h : (ball d b x r).Nonempty
  · obtain ⟨y,hy,max⟩ := exists_max_image _ f h
    have eq : ball d b x r = ball d b x (f y) := by
      ext z
      constructor
      · intro hz
        exact mem_filter.mpr ⟨mem_univ _,max z hz⟩
      exact fun hz ↦ mem_filter.mpr ⟨mem_univ _,
        le_trans (mem_filter.mp hz).2 (mem_filter.mp hy).2⟩
    have mem : (disks d b).has (ball d b x (f y)) := has_grid _ x y
    rw [eq]
    cases b <;> simp only [base,has_append] <;> tauto
  rw [not_nonempty_iff_eq_empty.mp h,base,has_append]
  exact .inl ⟨(0 : Fin 1),rfl⟩

def next (X : Menu n) :=
  (grid X.len fun i j ↦ X.get i ∪ X.get j).append
    ((grid X.len fun i j ↦ X.get i ∩ X.get j).append
      (grid X.len fun i j ↦ X.get i \ X.get j))

def formulas (d : Space n) : ℕ → Menu n
  | 0 => base d
  | l+1 => (formulas d l).next

theorem has_form (h : Form d k A) : (formulas d k).has A := by
  induction h with
  | empty => exact has_append.mpr (.inl ⟨(0 : Fin 1),rfl⟩)
  | full => exact has_append.mpr (.inr (has_append.mpr (.inl ⟨(0 : Fin 1),rfl⟩)))
  | low x =>
    simp only [formulas,base,has_append]
    exact .inr (.inr (.inl ⟨x,rfl⟩))
  | disk b x r => exact has_disk d b x r
  | union _ _ a b | inter _ _ a b | diff _ _ a b =>
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := b
    simp only [formulas,next,has_append]
    first | exact .inl (has_grid _ i j) | exact .inr (.inl (has_grid _ i j)) |
      exact .inr (.inr (has_grid _ i j))

end Menu
end GroupOptimization.GeneralDeltaIP.Flow.Orders
