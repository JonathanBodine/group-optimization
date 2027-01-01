import GeneralDeltaIP.Paper3.SparseTriangle
import GeneralDeltaIP.Paper3.SparseColumns

/-!
# Applying an invertible strip of exterior readings
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Switch (PairIndex StripLabels foot tip fold)
open Subdivision (diff)

def pairRows (A : PairIndex J → Word K V) : StripLabels J → Word K V :=
  Sum.elim A (fun j ↦ A (j,true) - A (j,false))

def strip [Fintype V] (a z : E → V) (A : PairIndex J → Word K V)
    (M : Word K (PairIndex J) →ₗ[K] Word K (PairIndex J)) :
    Code K ((E ⊕ StripLabels J) ⊕ PairIndex J) :=
  LinearMap.range ({
    toFun := fun v ↦ Sum.elim
      (Sum.elim (diff K a z v.1)
        (Sum.elim v.2 (fun i ↦ v.2 (i,true) - v.2 (i,false))))
      (readings A v.1 + M v.2)
    map_add' := by intro x y; ext ((e|i)|r) <;> simp; cases i <;> simp; abel; abel
    map_smul' := by intro c x; ext ((e|i)|r) <;> simp [mul_add,mul_sub]; cases i <;> simp [mul_add,mul_sub]
  } : (Word K V × Word K (PairIndex J)) →ₗ[K]
    Word K ((E ⊕ StripLabels J) ⊕ PairIndex J))

theorem onto [Fintype I] [Fintype V] (A : I → Word K V) :
    LinearIndependent K A ↔ Surjective (readings A) := by
  have pairing (c : Word K I) (x : Word K V) :
      (∑ i, c i • A i) ⬝ᵥ x = c ⬝ᵥ readings A x := by
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rfl
  constructor
  · intro ind y
    change y ∈ LinearMap.range (readings A)
    rw [← dual_dual (LinearMap.range (readings A))]
    refine mem_dual.mpr fun c hc ↦ ?_
    have rel : ∑ i, c i • A i = 0 := by
      apply dotProduct_eq_zero
      intro x
      rw [pairing,dotProduct_comm]
      exact mem_dual.mp hc _ ⟨x,rfl⟩
    rw [show c = 0 from funext (Fintype.linearIndependent_iff.mp ind _ rel),zero_dotProduct]
  intro surj
  refine Fintype.linearIndependent_iff.mpr fun c rel i ↦ ?_
  obtain ⟨x,hx⟩ := surj (Pi.single i 1)
  have h := pairing c x
  rw [rel,zero_dotProduct,hx,dotProduct_single,mul_one] at h
  exact h.symm

private theorem by_columns {I V : Type} [Fintype V] (A C : I → Word K V)
    (M : Word K I →ₗ[K] Word K I)
    (eq : ∀ v, M (fun i ↦ C i v) = fun i ↦ A i v) (x : Word K V) :
    M (readings C x) = readings A x := by
  have cols (B : I → Word K V) : readings B x = ∑ v, x v • (fun i ↦ B i v) := by
    funext i
    rw [Finset.sum_apply]
    exact dotProduct_comm (B i) x
  rw [cols,cols,map_sum]
  exact sum_congr rfl fun v _ ↦ by rw [map_smul,eq]

theorem exchangeRows [Fintype I] [Fintype V] (A : I → Word K V) (S : Set V)
    (M : Word K I →ₗ[K] Word K I) (bij : Bijective M)
    (even : Even A) (ind : LinearIndependent K (restrictions A S)) :
    ∃ C, Even C ∧ LinearIndependent K (restrictions C S) ∧
      ∀ x, M (readings C x) = readings A x := by
  let e := LinearEquiv.ofBijective M bij
  let C (i : I) (v : V) := e.symm (fun j ↦ A j v) i
  have cols (v : V) : M (fun i ↦ C i v) = fun i ↦ A i v :=
    e.apply_symm_apply _
  have eq := by_columns A C M cols
  refine ⟨C,?_,?_,eq⟩
  · have zero : readings A 1 = 0 := by
      funext i
      change A i ⬝ᵥ (1 : Word K V) = 0
      simpa [dotProduct] using even i
    have vanish := bij.1 ((eq 1).trans (zero.trans (map_zero M).symm))
    intro i
    have h : C i ⬝ᵥ (1 : Word K V) = 0 := congrFun vanish i
    simpa [dotProduct] using h
  apply (onto _).mpr
  intro y
  obtain ⟨x,hx⟩ := (onto _).mp ind (M y)
  exact ⟨x,bij.1 ((by_columns (restrictions A S) (restrictions C S) M
    (fun v ↦ cols v.val) x).trans hx)⟩

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
