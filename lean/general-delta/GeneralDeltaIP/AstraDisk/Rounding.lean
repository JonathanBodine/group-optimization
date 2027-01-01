import GeneralDeltaIP.AstraDisk.Frame

/-! # Realizing a square mesh with prescribed integral sites -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}
    {s : Fin c → Fin (n+1)} {P : Fin v → Vertex n} {w : Fin e → Vertex n}
    {R t : ℕ}

abbrev size (R t : ℕ) := (R+R)*t

lemma roundAxis (pos : 0 < t) {x : ℝ} (k : |x| < R) :
    ∃ i : Fin (size R t + 1), |x - (i.val * (t:ℝ)⁻¹ - R)| ≤ (t:ℝ)⁻¹ / 2 := by
  obtain ⟨m,b⟩ := abs_lt.mp k
  have a : (0:ℝ) < t := by exact_mod_cast pos
  let z := (x + R)*t + 1/2
  have l : 0 ≤ z := by
    have q : 0 ≤ x + R := by linarith
    unfold z
    linarith [mul_nonneg q a.le]
  have le := Nat.floor_le l
  have lt := Nat.lt_floor_add_one z
  have up : ⌊z⌋₊ < size R t + 1 := by
    have e : (⌊z⌋₊:ℝ) < ((R:ℝ)+R)*t + 1 := by
      refine le.trans_lt ?_
      unfold z
      linarith [mul_lt_mul_of_pos_right b a]
    unfold size
    exact_mod_cast e
  refine ⟨⟨_,up⟩,?_⟩
  change |x - (⌊z⌋₊ * (t:ℝ)⁻¹ - R)| ≤ (t:ℝ)⁻¹ / 2
  rw [abs_le]
  constructor <;> field_simp <;> unfold z at le lt <;> linarith

lemma round (pos : 0 < t) (k : dist x 0 < R) :
    ∃ p : Vertex (size R t), x ∈ closedBall (view R (t:ℝ)⁻¹ p) ((t:ℝ)⁻¹ / 2) := by
  simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] at k
  obtain ⟨u,l⟩ := roundAxis pos k.1
  obtain ⟨v,m⟩ := roundAxis pos k.2
  exact ⟨(u,v),inSquare.mpr ⟨l,m⟩⟩

def place (R t i : ℕ) : Fin (size R t + 1) :=
  ⟨min ((R+i)*t) (size R t),Nat.lt_succ_of_le (min_le_right ..)⟩

lemma place_val {i} (l : i < R) : (place R t i).val = (R+i)*t :=
  min_eq_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left l.le _))

lemma place_core (pos : 0 < t) {i} (l : i < R) :
    0 < (place R t i).val ∧ (place R t i).val < size R t := by
  rw [place_val l]
  exact ⟨Nat.mul_pos (by omega) pos,Nat.mul_lt_mul_of_pos_right (by omega) pos⟩

lemma place_axis (pos : 0 < t) {i} (l : i < R) :
    (place R t i).val * (t:ℝ)⁻¹ - R = i := by
  rw [place_val l]
  push_cast
  field_simp
  ring

def site (R t : ℕ) (z : ℕ × ℕ) : Vertex (size R t) := (place R t z.1,place R t z.2)

lemma bounds {z} (l : dist (lattice z) 0 < R) : z.1 < R ∧ z.2 < R := by
  simp [lattice,max_lt_iff] at l
  exact l

lemma site_eq (pos : 0 < t) {z} (l : dist (lattice z) 0 < R) :
    view R (t:ℝ)⁻¹ (site R t z) = lattice z :=
  Prod.ext (place_axis pos (bounds l).1) (place_axis pos (bounds l).2)

lemma site_core (pos : 0 < t) {z} (l : dist (lattice z) 0 < R) :
    core (site R t z) := by
  rintro (_|_)
  · exact place_core pos (bounds l).1
  exact place_core pos (bounds l).2

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
