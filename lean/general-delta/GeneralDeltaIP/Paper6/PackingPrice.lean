import GeneralDeltaIP.Paper6.PackingScan
import GeneralDeltaIP.PeelFlow.Residual

/-! # An odd-cycle dual constraint pays for two units of path length -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


variable {V : Type} [Fintype V]

def fare (p : V → ℚ) (f : Node V → Node V → ℤ) : ℚ :=
  ∑ u, ∑ v, (p u.1 + p v.1) * f u v

def charge (p : V → ℚ) (I : Item V) : ℚ :=
  ∑ v, if I.visits v then p v else 0

def distance (p : V → ℚ) (D : Arcs V) : ℚ := ∑ e ∈ D, (p e.1.1 + p e.2.1)

theorem sum_pulse (D : Arcs V) (c : Node V → Node V → ℚ) :
    ∑ u, ∑ v, c u v * pulse D u v = ∑ e ∈ D, c e.1 e.2 := by
  have eq : ∑ e : Node V × Node V, c e.1 e.2 * pulse D e.1 e.2 =
      ∑ e ∈ D, c e.1 e.2 := by simp [pulse,mul_ite,← sum_filter]
  rw [Fintype.sum_prod_type] at eq
  exact eq

theorem fare_pulse (p : V → ℚ) (D : Arcs V) : fare p (pulse D) = distance p D :=
  sum_pulse D (fun u v ↦ p u.1 + p v.1)

theorem circulation (p : V → ℚ) {D : Arcs V} (h : minimal D) :
    ∑ e ∈ D, p e.1.1 = ∑ e ∈ D, p e.2.1 := by
  obtain ⟨x,b,t⟩ := h.thin
  have z : ∑ u, p u.1 * (∑ v, (pulse D u v - pulse D v u) : ℤ) = (0 : ℚ) := by
    simp [thinPulse t, mul_sub,mul_ite,sum_sub_distrib]
  have incoming : (∑ i, ∑ j, p i.1 * pulse D j i) = ∑ i, ∑ j, p j.1 * pulse D i j := by
    rw [sum_comm]
  simp only [Int.cast_sum,Int.cast_sub,mul_sum,mul_sub,sum_sub_distrib] at z
  rw [incoming,sub_eq_zero] at z
  rw [← sum_pulse D (fun u _ ↦ p u.1),← sum_pulse D (fun _ v ↦ p v.1)]
  exact z

theorem twice (p : V → ℚ) {D : Arcs V} (h : minimal D) :
    distance p D = 2 * charge p ⟨true,D⟩ := by
  have eq : charge p ⟨true,D⟩ = ∑ e ∈ D, p e.1.1 := by
    let pr := fun e : Node V × Node V ↦ e.1.1
    have inj : Set.InjOn pr D := fun _ he _ hf eq ↦ h.unique _ he _ hf eq
    have mem : univ.filter (Item.mk true D).visits = D.image pr := by
      ext
      simp [Item.visits,pr]
    rw [charge,← sum_filter,mem,sum_image inj]
  rw [distance,sum_add_distrib,← circulation p h,eq,two_mul]

theorem distance_le {D : Arcs V} {p : V → ℚ} (h : conflict D)
    (L : Stable.Numbering V) (ok : ∀ e ∈ D, 0 ≤ p e.1.1 + p e.2.1)
    (low : 1 ≤ charge p ⟨true,extract L D⟩) : 2 ≤ fare p (pulse D) := by
  rw [fare_pulse]
  have le : distance p (extract L D) ≤ distance p D :=
    sum_le_sum_of_subset_of_nonneg (extract_sub L D) (fun e he _ ↦ ok e he)
  rw [twice p (extract_min L D h)] at le
  linarith

theorem fare_next (L : Stable.Numbering V) (z : V) (k : ℤ)
    (f : Node V → Node V → ℤ) (p : V → ℚ) :
    fare p (Peel.next L z k f).2 =
      fare p f - Peel.amount k f (Peel.path L z f) * fare p (pulse (Peel.path L z f)) := by
  simp only [fare,Peel.next,Int.cast_sub,Int.cast_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
