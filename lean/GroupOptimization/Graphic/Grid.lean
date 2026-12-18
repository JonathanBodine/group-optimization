module

public import GroupOptimization.Graphic.Net
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Indexing rectangular blocks after an ordinary arc block
-/

@[expose] public section

namespace GroupOptimization.Graphic.Grid

variable {A : Type*} {e k s : ℕ}

def pack (j : Fin k) (i : Fin s) : Fin (k * s) := finProdFinEquiv (j,i)

def row (a : Fin (k * s)) := (finProdFinEquiv.symm a).1

def col (a : Fin (k * s)) := (finProdFinEquiv.symm a).2

def flat (f : Fin k → Fin s → A) : Fin (k * s) → A := fun a ↦ f (row a) (col a)

@[simp] theorem row_pack (j : Fin k) (i : Fin s) : row (pack j i) = j := by
  simp [pack,row]

@[simp] theorem col_pack (j : Fin k) (i : Fin s) : col (pack j i) = i := by
  simp [pack,col]

@[simp] theorem pack_rc (a : Fin (k * s)) : pack (row a) (col a) = a :=
  finProdFinEquiv.apply_symm_apply _

@[simp] theorem flat_pack (f : Fin k → Fin s → A) (j : Fin k) (i : Fin s) :
    flat f (pack j i) = f j i := by simp [flat]

theorem forall_pack (P : Fin (k * s) → Prop) : (∀ a, P a) ↔ ∀ j i, P (pack j i) :=
  ⟨fun h j i ↦ h (pack j i), fun h a ↦ (pack_rc a) ▸ h _ _⟩

theorem sum_pack [AddCommMonoid A] (f : Fin (k * s) → A) :
    ∑ a, f a = ∑ j, ∑ i, f (pack j i) := by
  rw [← Equiv.sum_comp finProdFinEquiv f,Fintype.sum_prod_type]
  rfl

def join (x : Fin e → A) (q : Fin k → Fin s → A) := Fin.append x (flat q)

def front (y : Fin (e + k * s) → A) : Fin e → A :=
  fun i ↦ y (i.castAdd _)

def back (y : Fin (e + k * s) → A) : Fin k → Fin s → A :=
  fun j i ↦ y ((pack j i).natAdd e)

@[simp] theorem join_left (x : Fin e → A) (q : Fin k → Fin s → A) (i : Fin e) :
    join x q (i.castAdd _) = x i := Fin.append_left ..

@[simp] theorem join_right (x : Fin e → A) (q : Fin k → Fin s → A) (a : Fin (k * s)) :
    join x q (a.natAdd e) = flat q a := Fin.append_right ..

@[simp] theorem front_join (x : Fin e → A) (q : Fin k → Fin s → A) :
    front (join x q) = x := by ext; simp [front]

@[simp] theorem join_parts (y : Fin (e + k * s) → A) : join (front y) (back y) = y := by
  ext i
  induction i using Fin.addCases
  · simp [front]
  · simp [back,flat]

theorem forall_join (P : Fin (e + k * s) → Prop) :
    (∀ a, P a) ↔ (∀ i : Fin e, P (i.castAdd _)) ∧
      ∀ j : Fin k, ∀ i : Fin s, P ((pack j i).natAdd e) := by
  rw [Fin.forall_fin_add, forall_pack (fun a ↦ P (a.natAdd e))]

theorem sum_join [AddCommMonoid A] (f : Fin (e + k * s) → A) :
    ∑ a, f a = ∑ i : Fin e, f (i.castAdd _) +
      ∑ j : Fin k, ∑ i : Fin s, f ((pack j i).natAdd e) := by
  rw [Fin.sum_univ_add,sum_pack (fun a ↦ f (a.natAdd e))]

end GroupOptimization.Graphic.Grid
