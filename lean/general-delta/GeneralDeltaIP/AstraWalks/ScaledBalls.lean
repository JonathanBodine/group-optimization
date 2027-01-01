import GeneralDeltaChallenges.AstraWalksCells
import GeneralDeltaIP.FlowOrder.Distance

/-! # Enumerating all finite-radius balls, including those above radius one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

open Flow.Orders
variable {D : GainMultidigraph (Fin n) (Fin e) PUnit} {w : Fin e → ℚ}
    {d : Space n} {A : Mask n}

open private coverByPairsOfBalls_aux_shorten from
  GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

def scale (n : ℕ) (w : Fin e → ℚ) := 1+(n:ℚ)*(∑ i, w i)
def scaled (n : ℕ) (w : Fin e → ℚ) := fun i ↦ w i / scale n w

theorem pos (h : 0 ≤ w) : 0 < scale n w := by
  have t : 0 ≤ ∑ i, w i := sum_nonneg fun i _ ↦ h i
  unfold scale
  positivity

theorem valid (n : ℕ) (h : 0 ≤ w) : 0 ≤ scaled n w := fun i ↦ div_nonneg (h i) (pos h).le

theorem scaled_sum (n : ℕ) (w : Fin e → ℚ) (l : List (Fin e)) :
    (l.map (scaled n w)).sum = (l.map w).sum / scale n w := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,scaled,add_div]

theorem finite (h : 0 ≤ w) {x y} {l} (p : Follows D x l y) :
    distance D (scaled n w) x y < 1 := by
  obtain ⟨r,f,a,_⟩ := coverByPairsOfBalls_aux_shorten h p
  have l := distance_le D (scaled n w) (valid n h) _ _ f
  have short : r.length ≤ n := by simpa using a.length_le_card
  have t : 0 ≤ ∑ i, w i := sum_nonneg fun i _ ↦ h i
  have u := List.sum_le_length_nsmul (r.map w) (∑ i, w i) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact single_le_sum (fun j _ ↦ h j) (mem_univ i))
  rw [scaled_sum] at l
  rw [List.length_map,nsmul_eq_mul] at u
  refine l.trans_lt ((div_lt_iff₀ (pos h)).mpr ?_)
  unfold scale
  linarith [mul_le_mul_of_nonneg_right (show (r.length:ℚ) ≤ n by exact_mod_cast short) t]

theorem distance_test (h : 0 ≤ w) (x y : Fin n) (r : ℚ) :
    Within D w x y r ↔ distance D (scaled n w) x y < 1 ∧
      distance D (scaled n w) x y ≤ r / scale n w := by
  constructor
  · rintro ⟨l,p,a⟩
    exact ⟨finite h p,(distance_le D _ (valid n h) _ _ p).trans (by
      rw [scaled_sum]; exact div_le_div_of_nonneg_right a (pos h).le)⟩
  rintro ⟨a,b⟩
  obtain ⟨p,g,k,l,_⟩ := route D _ (valid n h) x y a
  rw [scaled_sum] at l
  exact ⟨p.arcs,g ▸ k ▸ p.follows,(div_le_div_iff_of_pos_right (pos h)).mp (l.trans b)⟩

def side (d : Space n) (b : Bool) (x y : Fin n) := if b then d.dist x y else d.dist y x

def disk (d : Space n) (b : Bool) (p : Fin n × Fin n) :=
  ball d b p.1 (if side d b p.1 p.2 < 1 then side d b p.1 p.2 else 0)

def disks (d : Space n) (b : Bool) :=
  ((List.finRange n).product (List.finRange n)).map (disk d b)

def allDisks (d : Space n) := disks d false ++ disks d true

theorem mem_disks : A ∈ allDisks d ↔ ∃ b c y, disk d b (c,y) = A := by
  simp [allDisks,disks,Bool.exists_bool]

def normal (D : GainMultidigraph (Fin n) (Fin e) PUnit) (w : Fin e → ℚ) (h : 0 ≤ w) :=
  metric D (scaled n w) (valid n h)

theorem all_basic (h : 0 ≤ w) : A ∈ allDisks (normal D w h) ↔ Basic D w A := by
  let d := normal D w h
  have aux (b : Bool) (x y : Fin n) (r : ℚ) :
      (if b then Within D w x y r else Within D w y x r) ↔
      side d b x y < 1 ∧ side d b x y ≤ r / scale n w := by
    cases b <;> exact distance_test h _ _ _
  rw [mem_disks]
  constructor
  · rintro ⟨b,c,y,rfl⟩
    let r := if side d b c y < 1 then side d b c y else 0
    have nn : 0 ≤ r := by
      unfold r
      split
      · unfold side; split <;> exact d.nn _ _
      exact le_rfl
    have lt : r < 1 := by unfold r; split <;> linarith
    refine ⟨b,c,r * scale n w,mul_nonneg nn (pos h).le,fun x ↦ ?_⟩
    rw [aux,mul_div_cancel_right₀ _ (pos h).ne']
    rw [disk,ball,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun p ↦ ⟨lt_of_le_of_lt p lt,p⟩,And.right⟩
  rintro ⟨b,c,r,nn,g⟩
  have m (x) : x ∈ A ↔ side d b c x < 1 ∧ side d b c x ≤ r / scale n w :=
    (g x).trans (aux ..)
  have init : c ∈ A := (m c).mpr (by simp [side,d.self,div_nonneg nn (pos h).le])
  obtain ⟨y,u,mx⟩ := A.exists_max_image (side d b c) ⟨c,init⟩
  obtain ⟨l,t⟩ := (m y).mp u
  refine ⟨b,c,y,?_⟩
  ext x
  change x ∈ disk d b (c,y) ↔ _
  simp only [disk,l,ite_true,ball,mem_filter,mem_univ,true_and]
  exact ⟨fun p ↦ (m x).mpr ⟨lt_of_le_of_lt p l,le_trans p t⟩,mx _⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
