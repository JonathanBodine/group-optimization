import GeneralDeltaIP.AstraWalks.Rounded
import GeneralDeltaIP.FlowOrder.Average

/-! # One good backward ball at every head, selected by a finite interval count -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable {P : Family n k C} {A : Config n k} {s : Fin k → ℚ}
    {i j l : Fin k} {v x y : Fin n} {t q : ℕ}

theorem ball_mem {r : ℚ} : v ∈ ball P A i r ↔ rho P v (head P A i) ≤ r := by simp [ball]

theorem back_mem {r : ℚ} : v ∈ back P x r ↔ P.d v x ≤ r := by simp [back]

theorem front_mem {r : ℚ} : v ∈ front P x r ↔ P.d x v ≤ r := by simp [front]

theorem length_budget (P : Family n k C) :
    (k:ℚ)*(4*a C) < 1/16 := by
  have h : (k:ℚ) < 4*fragments C := by exact_mod_cast P.count
  have l := P.many
  unfold a
  field_simp
  linarith

abbrev Mark (k : ℕ) := Sigma fun _ : Fin k ↦ ℕ

theorem good_ball (P : Family n k C) (A : Config n k) (i : Fin k) :
    ∃ r, Good P A i r := by
  let d x := rho P x (head P A i)
  let H j := d (head P A j)
  let I : Finset (Mark k) := univ.sigma fun j ↦ range (P.last j + 1)
  let lo (p : Mark k) := if p.2 < P.last p.1 then d (P.x p.1 (p.2+1)) else H p.1
  let hi (p : Mark k) := if p.2 < P.last p.1 then d (P.x p.1 p.2) else H p.1 + 3*a C
  let w (p : Mark k) := if p.2 < P.last p.1 then P.psi p.1 p.2 - P.psi p.1 (p.2+1) else 3*a C
  have le (p) (_ : p ∈ I) : 0 ≤ w p ∧ hi p - lo p ≤ w p := by
    unfold w hi lo
    split
    next l =>
      have z := P.along (i := p.1) (Nat.le_succ p.2) l
      exact ⟨(P.nonnegative ..).trans z,by
        unfold d
        linarith [P.triangle (P.x p.1 p.2) (P.x p.1 (p.2+1)) (head P A i)]⟩
    constructor <;> linarith [P.small.1]
  have bound : ∑ p ∈ I, w p < ((0:ℕ)+1:ℚ)/16 := by
    have one (j : Fin k) (_ : j ∈ univ) :
        (∑ t ∈ range (P.last j+1), w ⟨j,t⟩) ≤ 4*a C := by
      rw [sum_range_succ]
      have eq : (∑ t ∈ range (P.last j), w ⟨j,t⟩) = P.psi j 0 - P.psi j (P.last j) := by
        rw [← sum_range_sub' (P.psi j) (P.last j)]
        exact sum_congr rfl fun t m ↦ ite_eq_left (mem_range.mp m)
      rw [eq,show w ⟨j,P.last j⟩ = 3*a C from ite_eq_right (lt_irrefl _)]
      linarith [P.short j,P.nonneg j (P.last j) le_rfl]
    unfold I
    rw [Finset.sum_sigma]
    refine (sum_le_sum one).trans_lt ?_
    simpa using length_budget P
  obtain ⟨r,l,u,none⟩ := Flow.Orders.average I lo hi w 0 le bound
  have avoid (j : Fin k) (t) (m : t ≤ P.last j) (e : lo ⟨j,t⟩ ≤ r) :
      hi ⟨j,t⟩ ≤ r := by
    by_contra! g
    have mem : (⟨j,t⟩ : Mark k) ∈ I := mem_sigma.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le m)⟩
    exact (not_lt_of_ge none) (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem,e,g⟩⟩)
  refine ⟨r,l,u,?_,?_,?_,⟨_,rfl⟩,P.eighth.floor P.positive l,(floor_le P.positive).trans u⟩
  · intro j t _ m h
    rw [ball_mem] at h ⊢
    simpa [hi,m,d] using avoid j t m.le (by simpa [lo,m,d] using h)
  · intro j _ h
    rw [ball_mem] at h
    have b := avoid j (P.last j) le_rfl (by simpa [lo,H,d] using h)
    simp [hi,H,d] at b
    linarith
  ext v
  rw [ball_mem,back_mem,← P.test (show Grid C n (floorAt C n r) from ⟨_,rfl⟩)
    (by linarith [floor_le (s := r) P.positive])]
  exact ⟨fun h ↦ (P.grid (h.trans_lt (by linarith))).floor P.positive h,
    fun h ↦ h.trans (floor_le P.positive)⟩

theorem goodBalls : GoodBalls := by
  intro n k C P A
  choose s h using good_ball P A
  exact ⟨s,h⟩

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
