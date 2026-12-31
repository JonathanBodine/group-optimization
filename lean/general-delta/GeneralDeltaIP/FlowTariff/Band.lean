import GeneralDeltaIP.FlowTariff.Projection
import Mathlib.Data.Int.Interval

/-! # Decomposing the private heights into individual cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ}

def height (x : Col V I → ℤ) (i : I) := -charge x i i

def cut (x : Col V I → ℤ) (i : I) (a : ℤ) : Finset V :=
  univ.filter fun v ↦ a ≤ level x i v

def band (f : I → Dart V) (x : Col V I → ℤ) (i : I) :=
  let l := level x i (high (f i))
  Ioc l (l + height x i)

omit [Fintype V] [Fintype I] in
theorem band_size (h : Control f x) (i : I) :
    ((band f x i).card : ℤ) = height x i := by
  have := h.diag i
  simp [band,height,Int.card_Ioc]
  omega

omit [Fintype I] in
theorem cut_ends (h : Control f x) {i : I} {a : ℤ} (ha : a ∈ band f x i) :
    low (f i) ∈ cut x i a ∧ high (f i) ∉ cut x i a := by
  have := h.gap i
  simp [cut]
  simp [band,height] at ha
  omega

omit [Fintype I] in
theorem cut_cross (h : Control f x) {i : I} {a : ℤ} (ha : a ∈ band f x i) :
    crosses (cut x i a) (f i) := by
  obtain ⟨p,q⟩ := cut_ends h ha
  simp [cross_axis,p,q]

omit [Fintype I] in
theorem bill_sum (h : Control f x) (i j : I) :
    ∑ a ∈ band f x i, bill (cut x i a) f i j ≤ charge x i j := by
  by_cases e : j = i
  · subst j
    have eq : ∑ a ∈ band f x i, bill (cut x i a) f i i =
        ∑ _a ∈ band f x i, (-1 : ℤ) :=
      sum_congr rfl fun a ha ↦ by simp [bill,cut_cross h ha]
    rw [eq,sum_const,nsmul_eq_mul,band_size h]
    simp [height]
  let l := level x i (low (f j))
  let r := level x i (high (f j))
  let B := (band f x i).filter (fun a ↦ crosses (cut x i a) (f j))
  have bound : B ⊆ Ioc (min l r) (max l r) := by
    intro a ha
    have neq := (cross_axis _ _).mp (mem_filter.mp ha).2
    rw [mem_Ioc]
    simp [cut] at neq
    unfold l r
    omega
  have card : (B.card : ℤ) ≤ |l-r| := by
    have b := card_le_card bound
    rw [Int.card_Ioc] at b
    have := abs_le.mp (le_refl |l-r|)
    have := abs_nonneg (l-r)
    omega
  have sum : ∑ a ∈ band f x i, bill (cut x i a) f i j = B.card := by
    calc
      _ = ∑ _ ∈ B, (1:ℤ) := by
        unfold B
        rw [sum_filter]
        simp [bill,e]
      _ = _ := by simp
  rw [sum]
  exact card.trans (h.other i j (Ne.symm e))

omit [LinearOrder V] [Fintype V] in
theorem bill_cost (f : I → Dart V) (S : Finset V) (i : I) (z : I → ℤ) :
    bill S f i ⬝ᵥ z = load f z S - 2*z i := by
  simp [bill,load,dotProduct,sub_mul,ite_mul,sum_sub_distrib]

theorem bill_lower {z : I → ℤ} (h : Control f x) (nn : ∀ i, 0 ≤ z i) (i : I) :
    ∑ a ∈ band f x i, (load f z (cut x i a) - 2*z i) ≤ charge x i ⬝ᵥ z := by
  simp_rw [← bill_cost]
  rw [← sum_dotProduct]
  apply sum_le_sum
  intro j _
  rw [Finset.sum_apply]
  exact mul_le_mul_of_nonneg_right (bill_sum h i j) (nn j)

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
