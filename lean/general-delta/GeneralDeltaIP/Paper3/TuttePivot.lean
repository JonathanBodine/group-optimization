import GeneralDeltaIP.Paper3.TutteSigns

/-!
# Pivot invariance of the signings of two column deletions
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

def pivot {R : Type} [Ring R] (A : Matrix I J R) (x : I) (c : J) : Matrix I J R :=
  Matrix.of fun i j ↦ if i = x then (if j = c then - A x c else A x c * A x j)
    else if j = c then A x c * A i c else A i j - A x c * A i c * A x j

theorem red_pivot (A : Matrix I J ℤ) (x c) :
    red (pivot A x c) = pivot (red A) x c := by
  ext i j
  simp only [pivot,red_apply,of_apply]
  split_ifs <;> simp

theorem pivot_flip {R : Type} [CommRing R] (A : Matrix I J R) (x c) :
    pivot Aᵀ c x = (pivot A x c)ᵀ := by
  ext i j
  simp only [pivot,of_apply,transpose_apply]
  split_ifs <;> ring

theorem pivot_sub {R I' J' : Type} [Ring R] (A : Matrix I J R)
    {u : I' → I} {v : J' → J} (hu : Injective u) (hv : Injective v) (i j) :
    (pivot A (u i) (v j)).submatrix u v = pivot (A.submatrix u v) i j := by
  ext a b
  simp only [pivot,submatrix_apply,of_apply,hu.eq_iff,hv.eq_iff]

theorem tu_exchange [Fintype I] [Fintype J] (tu : A.IsTotallyUnimodular)
    (unit : |A x c| = 1) : (pivot A x c).IsTotallyUnimodular := by
  let r := (Fintype.equivFin I).symm
  let s := (Fintype.equivFin J).symm
  obtain ⟨i,rfl⟩ := r.surjective x
  obtain ⟨j,rfl⟩ := s.surjective c
  have full : ((pivot A (r i) (s j)).submatrix r s).IsTotallyUnimodular := by
    rw [pivot_sub A r.injective s.injective]
    have h := Polyhedra.tu_pivot (tu.submatrix r s) i j unit
    have eq : pivot (A.submatrix r s) i j = Polyhedra.pivot (A.submatrix r s) i j := by
      ext a b
      unfold pivot Polyhedra.pivot
      simp
      split_ifs <;> rfl
    rwa [eq]
  simpa using full.submatrix r.symm s.symm

theorem After.pivot [Fintype I] [Fintype J] (h : After A e)
    (unit : |A x c| = 1) (off : c ≠ e) : After (Tutte.pivot A x c) e := by
  unfold After
  have eq : (Tutte.pivot A x c).submatrix id (rest e) =
      Tutte.pivot (A.submatrix id (rest e)) x ⟨c,off⟩ :=
    pivot_sub A injective_id (Subtype.val_injective (p := fun j ↦ j ≠ e)) x ⟨c,off⟩
  rw [eq]
  exact tu_exchange h unit

theorem Both.pivot [Fintype I] [Fintype J] (h : Both A e f)
    (unit : |A x c| = 1) (off : c ≠ e) (off' : c ≠ f) : Both (Tutte.pivot A x c) e f :=
  ⟨h.1.pivot unit off,h.2.pivot unit off'⟩

inductive Pivots (B : Matrix I J (ZMod 2)) : Matrix I J (ZMod 2) → Prop where
  | base : Pivots B B
  | step {T : Matrix I J (ZMod 2)} {x : I} {c : J} : Pivots B T → T x c ≠ 0 → Pivots B (pivot T x c)

theorem Pivots.trans {C D : Matrix I J (ZMod 2)} (h : Pivots B C) (k : Pivots C D) :
    Pivots B D := by
  induction k with
  | base => exact h
  | step _ nz ih => exact ih.step nz

theorem Pivots.flip {C : Matrix I J (ZMod 2)} (h : Pivots B C) : Pivots Bᵀ Cᵀ := by
  induction h with
  | base => exact .base
  | @step T i j _ nz ih =>
    rw [← pivot_flip]
    exact ih.step nz

def Safe (B : Matrix I J (ZMod 2)) :=
  ∀ T, Pivots B T → (∀ i, Signable (T.submatrix (rest i) id)) ∧
    (∀ j, Signable (T.submatrix id (rest j)))

theorem Safe.flip (h : Safe B) : Safe Bᵀ := by
  intro T hh
  have g := hh.flip
  rw [transpose_transpose] at g
  exact ⟨fun i ↦ ((h _ g).2 i).flip,fun j ↦ ((h _ g).1 j).flip⟩

theorem Safe.pivots {C : Matrix I J (ZMod 2)} (h : Safe B) (g : Pivots B C) : Safe C :=
  fun _ y ↦ h _ (g.trans y)

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
