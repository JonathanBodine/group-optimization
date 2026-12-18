import GroupOptimization.Verifier.BagRows
import GroupOptimization.Verifier.Shape

/-!
# Linear tests for projection

A right-block unit vector has to lift after a positive integer scaling.
For the reverse inclusion a single row violation suffices, and may be
scaled to a positive integer. These tests cover all rectangular
dimensions including zero rows or zero columns.
-/

namespace GroupOptimization.Verifier

open StarRefinement Polyhedra Matrix

variable {T : SumTree} {p n : ℕ} {A : Mat ℤ p n}
  {w : Assignment} {q : ℕ}

def pin (a : ℕ) (z : ℤ) : Row := ([(label a, 1)], z)

def free (p : ℕ) (v : Vec ℤ n) := List.ofFn fun i ↦ pin (p+i.val) (v i)

def unit (n : ℕ) (j : Fin n) : Vec ℤ n := fun i ↦ if i = j then 1 else 0

def violation (A : Mat ℤ p n) (i : Fin p) : Row :=
  ((label i.val,1) :: List.ofFn (fun j ↦ (label (p+j.val), A i j)),1)

def projectionTests (T : SumTree) (A : Mat ℤ p n) : Prop :=
  (∀ j, Consistent (treeRows T ++ free p (unit n j))) ∧
  (∀ i, ¬Consistent (violation A i :: treeRows T))

theorem pin_eq (a : ℕ) (z : ℤ) :
    value w (pin a z).1 = (q : ℤ) * (pin a z).2 ↔ primal w a = (q : ℤ) * z :=
  by simp [pin, primal, value]

theorem holds_free (p : ℕ) (v : Vec ℤ n) :
    Holds q w (free p v) ↔ ∀ j, primal w (p+j.val) = (q : ℤ) * v j := by
  rw [free, holds_ofFn]
  exact forall_congr' fun _ ↦ pin_eq ..

theorem holds_violation (i : Fin p) :
    Holds q w (violation A i :: treeRows T) ↔
    primal w i.val + (A *ᵥ fun j ↦ primal w (p+j.val)) i = (q : ℤ) ∧
    Holds q w (treeRows T) := by
  have hh (r : Row) (S : Rows) : Holds q w (r :: S) ↔
      value w r.1 = (q : ℤ) * r.2 ∧ Holds q w S := by
    unfold Holds
    exact List.forall_mem_cons
  rw [hh]
  simp [value, violation, List.map_ofFn, List.sum_ofFn, primal, mulVec, dotProduct]

theorem free_iff (hb : (T.bags.map Bag.id).Nodup) (p : ℕ) (v : Vec ℤ n) :
    Consistent (treeRows T ++ free p v) ↔ ∃ q, Lifts T p v q := by
  simp only [Consistent, holds_append, holds_free]
  constructor
  · rintro ⟨q,hq,w,hw,he⟩
    exact ⟨q,hq,_,ker_of_rows hw,he⟩
  rintro ⟨q,hq,x,hx,he⟩
  obtain ⟨w,rfl,hw⟩ := rows_of_ker hb q hx
  exact ⟨q,hq,w,hw,he⟩

theorem violation_iff (hb : (T.bags.map Bag.id).Nodup) (i : Fin p) :
    ¬Consistent (violation A i :: treeRows T) ↔
    ∀ x, Ker T x → x i.val + (A *ᵥ fun j ↦ x (p+j.val)) i = 0 := by
  constructor
  · intro hn
    have hh (x) (hx : Ker T x) :
        x i.val + (A *ᵥ fun j ↦ x (p+j.val)) i ≤ 0 := by
      by_contra! h
      obtain ⟨w,he,hw⟩ := rows_of_ker hb
        (x i.val + (A *ᵥ fun j ↦ x (p+j.val)) i).toNat hx
      refine hn ⟨_,by omega,w,(holds_violation i).mpr ⟨?_,hw⟩⟩
      rw [he]
      omega
    intro x hx
    have hy : Ker T (-x) := by simpa using hx.scale (-1)
    have h₁ := hh x hx
    have h₂ := hh (-x) hy
    change -x i.val + (A *ᵥ -(fun j ↦ x (p+j.val))) i ≤ 0 at h₂
    rw [mulVec_neg, Pi.neg_apply] at h₂
    omega
  rintro h ⟨q,hq,w,hw⟩
  obtain ⟨he,ht⟩ := (holds_violation i).mp hw
  rw [h _ (ker_of_rows ht)] at he
  omega

theorem projection_tests (hb : (T.bags.map Bag.id).Nodup) :
    projectionTests T A ↔ Projection T A := by
  simp only [projectionTests, free_iff hb, violation_iff hb]
  exact ⟨fun ⟨hs,he⟩ ↦ ⟨hs,fun x hx i ↦ he i x hx⟩,
    fun h ↦ ⟨h.spans,fun i x hx ↦ h.equations x hx i⟩⟩

end GroupOptimization.Verifier
