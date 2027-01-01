import GeneralDeltaIP.Paper1.Arrange
import GeneralDeltaIP.TerminalProduct.Results
import GeneralDeltaIP.Pricing.WeightsCode

/-! # A localized window and strongly polynomial objective normalization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Normalize
open TrimodularIP.PriceReduction
open OAI.Optimization.LinearProgramming.Lattice (radixWidth)

def delta (D g n : ℕ) := (n+g)*D
def constant (D g : ℕ) := 2*(g+1)*D
def radix (D g n : ℕ) := 2*delta D g n+2
def cut (D g n : ℕ) := n * (2 * delta D g n) + 1

theorem small (D g n : ℕ) : 2 * delta D g n ≤ constant D g * (n+1) := by
  rw [constant,delta,show 2*(g+1)*D*(n+1) = 2*((g+1)*(n+1)*D) by ring]
  gcongr
  nlinarith

variable {n : ℕ} {I : Box} {D g : ℕ}

def price (D g : ℕ) (w : Vec ℤ n) :=
  if n = 0 then w else rounded w (cut D g n)

theorem short (w : Vec ℤ n) :
    (∀ j, ((price D g w) j).natAbs.size ≤ radixWidth n (cut D g n) * n) ∧
      TrimodularIP.Short.Preserves w (price D g w) (cut D g n) := by
  cases n with
  | zero => exact ⟨fun j ↦ Fin.elim0 j,fun _ _ ↦ Iff.rfl⟩
  | succ n =>
    rw [price,ite_eq_right (Nat.succ_ne_zero _)]
    have h := rounded_spec (M := cut D g (n+1)) w (Nat.succ_pos n) (Nat.succ_pos _)
    exact ⟨fun j ↦ Nat.size_le.mpr (h.1 j),h.2⟩

theorem price_lt (u w l y z : Vec ℤ n) (hy : y ∈ Set.Icc 0 u) (hz : z ∈ Set.Icc 0 u)
    (hu : ∀ j, u j ≤ ((2*delta D g n : ℕ) : ℤ))
    (h : w ⬝ᵥ (l+y) < w ⬝ᵥ (l+z)) : price D g w ⬝ᵥ y < price D g w ⬝ᵥ z := by
  have diff : (∑ j, |(y-z) j|) < (cut D g n : ℤ) := by
    calc
      _ ≤ ∑ _j : Fin n, ((2*delta D g n : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        have a : 0 ≤ y j := hy.1 j
        have b : 0 ≤ z j := hz.1 j
        have e := (hy.2 j).trans (hu j)
        have f := (hz.2 j).trans (hu j)
        rw [Pi.sub_apply,abs_le]
        exact ⟨by rw [neg_le_sub_iff_le_add]; exact f.trans (le_add_of_nonneg_left a),
          (sub_le_self _ b).trans e⟩
      _ < _ := by simp [cut]
  have e := (short w).2 (y-z) diff
  rw [dotProduct_sub,dotProduct_sub,sub_nonneg,sub_nonneg] at e
  rw [dotProduct_add,dotProduct_add,add_lt_add_iff_left] at h
  exact lt_of_not_ge fun u ↦ h.not_ge (e.mp u)

structure Basis (I : Box) (D : ℕ) where
  p : ℕ
  H : Mat ℤ p I.N
  full : LinearIndependent ℚ (overQ H).row
  small : ∀ i j, |H i j| ≤ ((D.factorial * D : ℕ) : ℤ)
  eq : Cap.rowSpace H = Binary.dual I.space

structure Window (I : Box) (D g : ℕ) where
  x : Vec ℤ I.N
  w : Vec ℤ I.N
  B : Basis I D
  valid : I.Feasible x

namespace Window

variable (a : Window I D g)

def lo : Vec ℤ I.N := fun j ↦ Local.Cut.low (I.lower j) (a.x j - delta D g I.N)
def hi : Vec ℤ I.N := fun j ↦ Local.Cut.high (I.upper j) (a.x j + delta D g I.N)
def u := a.hi - a.lo

theorem inside : a.x - a.lo ∈ Set.Icc 0 a.u := by
  constructor
  · intro j
    change 0 ≤ a.x j - Local.Cut.low _ _
    have h := a.valid.2.1.1 j
    cases e : I.lower j <;> simp [Local.Cut.low]
    exact h _ e
  intro j
  change a.x j - a.lo j ≤ Local.Cut.high _ _ - a.lo j
  have h := a.valid.2.1.2 j
  cases e : I.upper j <;> simp [Local.Cut.high]
  exact h _ e

theorem within {y : Vec ℤ I.N} (h : y ∈ Set.Icc 0 a.u) :
    Within I.lower I.upper (a.lo + y) := by
  constructor
  · intro j b e
    have h1 : 0 ≤ y j := h.1 j
    rw [Pi.add_apply,lo]
    simp only [Local.Cut.low,e,Option.isSome_some,ite_true,Option.getD_some]
    omega
  intro j b e
  have h1 := h.2 j
  rw [u,Pi.sub_apply,hi] at h1
  simp only [Local.Cut.high,e,Option.isSome_some,ite_true,Option.getD_some] at h1
  rw [Pi.add_apply]
  omega

theorem width (j) : a.u j ≤ ((2*delta D g I.N : ℕ) : ℤ) := by
  rw [u,Pi.sub_apply,hi,lo]
  unfold Local.Cut.high Local.Cut.low
  split <;> split <;> omega

end Window
end Normalize

end GroupOptimization.GeneralDeltaIP.Paper.S1
