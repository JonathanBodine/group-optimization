import GeneralDeltaIP.Paper6.ArityNetwork

/-! # A zero physical word fixes all local terminal differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Wing

variable {p d v : ℕ} {T : Mat ℤ p n} {A : Mat ℤ d n}

theorem unpack (s : ℚ) (a : Fin n → ℤ) (y : Fin p → ℚ) :
    Fin.cons s y ᵥ* rat (PortSign.append T a) = s • Charts.rval a + y ᵥ* rat T := by
  ext j
  have h0 : PortSign.append T a 0 j = a j := rfl
  have hs (i : Fin p) : PortSign.append T a i.succ j = T i j := rfl
  simp [vecMul,dotProduct,rat,h0,hs,Charts.rval,Fin.sum_univ_succ]

theorem unique (valid : Charts.Local T A) (u : Fin d → ℚ) (y : Fin p → ℚ)
    (zero : u ᵥ* rat A + y ᵥ* rat T = 0) : u = 0 := by
  cases valid with
  | none => ext j; exact Fin.elim0 j
  | one a tu full =>
    have z : Fin.cons (u 0) y ᵥ* rat (PortSign.append T a) = 0 := by
      rw [unpack,← Charts.single_read]
      exact zero
    rw [vecMul_eq_sum] at z
    have eq := Fintype.linearIndependent_iff.mp full _ z
    ext j
    fin_cases j
    simpa using eq 0
  | two a b tu full =>
    have z : Fin.cons (u 0) (Fin.cons (u 1) y) ᵥ* rat (twin T a b) = 0 := by
      rw [twin,unpack,unpack,← add_assoc,← Charts.pair_read]
      exact zero
    rw [vecMul_eq_sum] at z
    have eq := Fintype.linearIndependent_iff.mp full _ z
    ext j
    fin_cases j
    · simpa using eq 0
    simpa using eq (Fin.succ 0)

theorem flat {U : Wing v n} (ok : U.Valid) {x : Fin (v+1) → ℚ}
    (h : U.realizes x 0) (i j : Fin (U.d+1)) : x (U.sites i) = x (U.sites j) := by
  let u := fun k : Fin U.d ↦ x (U.sites k.castSucc) - x (U.sites k.succ)
  obtain ⟨y,hy⟩ := (mem_rows _ _).mp h
  have zero : u = 0 := unique ok.2.2.localData _ y (by rw [hy,zero_sub,add_neg_cancel])
  have one (i : Fin (U.d+1)) : x (U.sites i) = x (U.sites 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k step =>
      have eq : x (U.sites k.castSucc) = x (U.sites k.succ) :=
        sub_eq_zero.mp (congrFun zero k)
      exact eq.symm.trans step
  exact (one i).trans (one j).symm

end Wing

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
