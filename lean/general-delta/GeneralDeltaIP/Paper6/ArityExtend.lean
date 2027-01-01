import GeneralDeltaIP.Paper6.ArityEquations

/-! # Pinning potential differences on the actual clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

theorem incidence_bit (e : Link m) :
    (bit (incidence m)).col e = root e.val.1 e.val.2 := by
  ext i
  simp [bit,incidence,unit,root]

def potential (v : Fin m → F) : Site m → F :=
  Fin.snoc v 0

theorem eval_unit (v : Fin m → F) (a : Site m) :
    v ⬝ᵥ unit a = potential v a := by
  cases a using Fin.lastCases with
  | cast i => simp [dotProduct,unit,potential,mul_ite]
  | last => simp [dotProduct,unit,potential]

theorem eval_inc (v : Fin m → F) (e : Link m) :
    (v ᵥ* bit (incidence m)) e = Edge.voltage (potential v) e := by
  change v ⬝ᵥ (bit (incidence m)).col e = _
  rw [incidence_bit,root,dotProduct_sub,eval_unit,eval_unit]
  rfl

namespace Input

def prices (v : Fin (h+m) → F) (j : Fin m) :=
  v (finSumFinEquiv (.inr j))

theorem by_prices (B : Input h m n) (v : Fin (h+m) → F) (e : Link m) :
    (v ᵥ* bit B.board) (anchor n e) = Edge.voltage (potential (prices v)) e := by
  rw [← eval_inc]
  simp only [vecMul,dotProduct]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin h ⊕ Fin m ≃ Fin (h+m))]
  simp [board,bit,Fintype.sum_sum_type,anchor,prices]

theorem complete (B : Input h m n) (large : 3 ≤ m) :
    Complete (rowSpace B.board) m (anchor (m := m) n) := by
  refine ⟨large,Sum.inr_injective,?_,?_⟩
  · intro x hx
    obtain ⟨v,rfl⟩ := Triangular.mem_rowSpace_iff.mp hx
    exact ⟨_,B.by_prices v⟩
  intro a
  let u : Fin m → F := fun i ↦ a i.castSucc - a (Fin.last m)
  let v : Fin (h+m) → F := Sum.elim 0 u ∘ finSumFinEquiv.symm
  have same (i : Site m) : potential (prices v) i = a i - a (Fin.last m) := by
    cases i using Fin.lastCases <;> simp [potential,prices,v,u]
  refine ⟨_,Triangular.cocycle_mem B.board v,fun e ↦ ?_⟩
  change (v ᵥ* bit B.board) (anchor n e) = _
  rw [by_prices,Edge.voltage,same,same,sub_sub_sub_cancel_right]
  rfl

theorem frame (B : Input h m n) (large : 3 ≤ m) :
    Frame (dual (rowSpace B.privateRows)) B.test (rowSpace B.board)
      (physical m) (Set.range (anchor n)) := by
  have c := B.complete large
  rw [← B.domain]
  exact build_frame Sum.inl_injective physical_range c.redundant c.live B.pinned

open S2.PivotSearch

def table (B : Input h m n) {N : ℕ} (e : Labels m n ≃ Fin N) : Chart F (h+m) N :=
  ⟨(bit B.board).submatrix id e.symm,e ∘ B.base⟩

theorem standard (r : B.Ready) {N : ℕ} (e : Labels m n ≃ Fin N) : Standard (B.table e) := by
  intro i j
  have col : B.board i (B.base j) = if i = j then 1 else 0 :=
    (congrFun (congrFun r.identity i) j).trans (Matrix.one_apply ..)
  simp [table,bit,col]

theorem original (B : Input h m n) {N : ℕ} (e : Labels m n ≃ Fin N) :
    host (B.table e) e = rowSpace B.board := by
  simp [host,table,submatrix_submatrix,rowSpace,bit]

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
