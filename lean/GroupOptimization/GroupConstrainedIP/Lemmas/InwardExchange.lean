import GroupOptimization.GroupConstrainedIP.Lemmas.PrefixBounds

/-!
# Inward exchanges on integer levels

Partition the moves into blocks preserving the remaining labels, and
collect bounded increments into batches of the prescribed size. Inward
exchanges extend linear inequalities from a level to the entire box.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Stages.Activity

open Polyhedra Finset IP

section
variable {ι : Type*} {s : Finset ι} {a : ι → ℤ} {E : ℕ}

/-- Obtain one full batch by grouping positive terms of the same size. -/
private theorem batch (h : ∀ i ∈ s, a i ≤ E)
    (hs : (E : ℤ) * E.factorial < ∑ i ∈ s, a i) :
    ∃ t ⊆ s, ∑ i ∈ t, a i = (E.factorial : ℤ) := by
  classical
  let p := s.filter fun i ↦ 0 < a i
  let levels := Icc (1 : ℤ) E
  have hp : ∀ i ∈ p, a i ∈ levels := by
    intro i hi
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨by omega, h i hi⟩
  have hsum : (E : ℤ) * E.factorial < ∑ i ∈ p, a i := by
    have hn : ∑ i ∈ s with ¬ 0 < a i, a i ≤ 0 :=
      sum_nonpos fun i hi ↦ not_lt.mp (mem_filter.mp hi).2
    have he : (∑ i ∈ p, a i) + ∑ i ∈ s with ¬ 0 < a i, a i = ∑ i ∈ s, a i :=
      sum_filter_add_sum_filter_not _ _ _
    omega
  obtain ⟨d, hd, hmany⟩ : ∃ d ∈ levels,
      (E.factorial : ℤ) < ∑ i ∈ p with a i = d, a i := by
    by_contra! no
    have hc : levels.card = E := by rw [Int.card_Icc]; omega
    have hn := sum_le_sum no
    rw [sum_fiberwise_of_maps_to hp, sum_const, nsmul_eq_mul, hc] at hn
    exact hsum.not_ge hn
  obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < d.toNat) (by omega : d.toNat ≤ E)
  have he : (E.factorial : ℤ) = (k : ℤ) * d := by
    rw [hk, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ d), mul_comm]
  let S := p.filter fun i ↦ a i = d
  have eval (t : Finset ι) (ht : t ⊆ S) : ∑ i ∈ t, a i = (t.card : ℤ) * d := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi ↦ (mem_filter.mp (ht hi)).2
  have hcount : k ≤ S.card := by
    rw [he, eval S subset_rfl] at hmany
    by_contra! hlt
    exact hmany.not_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (by omega))
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq hcount
  refine ⟨t, ht.trans ((filter_subset _ _).trans (filter_subset _ _)), ?_⟩
  rw [eval t ht, hc, he]

/-- Leave a reserve of E·E! while forming the requested number of batches. -/
private theorem batches (k : ℕ) (h : ∀ i ∈ s, a i ≤ E)
    (hs : (E : ℤ) * E.factorial + (k : ℤ) * E.factorial ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, ∑ i ∈ t, a i = (k : ℤ) * E.factorial := by
  classical
  induction k generalizing s with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ k ih =>
    have hp : 0 < (E.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos E
    have hn : 0 ≤ (k : ℤ) * E.factorial := by positivity
    rw [Nat.cast_succ, add_mul, one_mul] at hs
    obtain ⟨u, hu, he⟩ := batch h (by omega)
    have hr : (E : ℤ) * E.factorial + (k : ℤ) * E.factorial ≤ ∑ i ∈ s \ u, a i := by
      rw [sum_sdiff_eq_sub hu, he]; omega
    obtain ⟨t, ht, he'⟩ := ih (fun i hi ↦ h i (mem_sdiff.mp hi).1) hr
    refine ⟨t ∪ u, union_subset (ht.trans sdiff_subset) hu, ?_⟩
    have hd : Disjoint t u := disjoint_left.mpr fun _ hi ↦ (mem_sdiff.mp (ht hi)).2
    rw [sum_union hd, he', he, Nat.cast_succ, add_mul, one_mul]

/-- Modulus for a level whose changes have magnitude at most B. -/
def modulus (B : ℕ) : ℕ := max 1 B * (max 1 B).factorial

theorem extract {B : ℕ} (h : ∀ i ∈ s, |a i| ≤ B)
    (hs : 2 * (modulus B : ℤ) ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, ∑ i ∈ t, a i = (modulus B : ℤ) := by
  unfold modulus at *
  rw [Nat.cast_mul] at hs ⊢
  apply batches
  · intro i hi
    exact (le_abs_self _).trans ((h i hi).trans (by exact_mod_cast le_max_right 1 B))
  · rwa [← two_mul]

end

section
variable {n B : ℕ} {G : Type} [AddCommGroup G]
variable {U : AddSubgroup (Vec ℤ n)} {W : Set (Vec ℤ n)} {X : Set (Vec ℤ n)}

/-- Every displacement in U splits conformally into integral moves changing
each monitored row by at most B. Empty decompositions are allowed. -/
def Splits (U : AddSubgroup (Vec ℤ n)) (W : Set (Vec ℤ n)) (B : ℕ) : Prop :=
  ∀ z ∈ U, ∃ (k : ℕ) (v : Fin k → Vec ℤ n), (∑ i, v i) = z ∧
    ∀ i, v i ∈ U ∧ Ports.Within (v i) z ∧ ∀ w ∈ W, |rowMap w (v i)| ≤ B

/-- The data needed from the box constraints and the current set of equations. -/
structure Movable (X : Set (Vec ℤ n)) (U : AddSubgroup (Vec ℤ n)) : Prop where
  sub : ∀ ⦃x y⦄, x ∈ X → y ∈ X → y - x ∈ U
  add : ∀ ⦃x y d⦄, x ∈ X → y ∈ X → d ∈ U → Ports.Within d (y - x) → x + d ∈ X

/-- This operation imposes an equation, a group label, or a combination
of the two, according to the choice of codomain. -/
def restrict (X : Set (Vec ℤ n)) (f : Vec ℤ n →+ G) (r : G) : Set (Vec ℤ n) :=
  {x | x ∈ X ∧ f x = r}

theorem Movable.restrict (h : Movable X U) (f : Vec ℤ n →+ G) (r : G) :
    Movable (Activity.restrict X f r) (U ⊓ f.ker) where
  sub := by
    intro x y hx hy
    exact ⟨h.sub hx.1 hy.1, AddMonoidHom.mem_ker.mpr
      (by rw [map_sub, hx.2, hy.2, sub_self])⟩
  add := by
    intro x y d hx hy hd hc
    have hz := AddMonoidHom.mem_ker.mp hd.2
    exact ⟨h.add hx.1 hy.1 hd.1 hc, by rw [map_add, hx.2, hz, add_zero]⟩

theorem Movable.both (h : Movable X U) {x y d : Vec ℤ n} (hx : x ∈ X) (hy : y ∈ X)
    (hd : d ∈ U) (hc : Ports.Within d (y - x)) : x + d ∈ X ∧ y - d ∈ X := by
  refine ⟨h.add hx hy hd hc, ?_⟩
  rw [sub_eq_add_neg]
  apply h.add hy hx (U.neg_mem hd)
  intro j
  have hj := hc j
  simp only [Pi.sub_apply, Pi.neg_apply] at hj ⊢
  omega

namespace Splits

/-- Common argument for the two kinds of grouping. -/
theorem group (h : Splits U W B) (f : Vec ℤ n →+ G) {m : ℕ}
    (blocks : ∀ (k : ℕ) (v : Fin k → Vec ℤ n),
      (∀ i, ∀ w ∈ W, |rowMap w (v i)| ≤ B) →
      Nonempty (Balance.Blocks univ (fun i ↦ f (v i)) m)) :
    Splits (U ⊓ f.ker) W (m * B) := by
  intro z hz
  obtain ⟨k, v, hv, hm⟩ := h z hz.1
  obtain ⟨b⟩ := blocks k v (fun i ↦ (hm i).2.2)
  have zero : ∑ i, f (v i) = 0 := by
    rw [← map_sum, hv]
    exact AddMonoidHom.mem_ker.mp hz.2
  refine ⟨b.count, fun j ↦ ∑ i ∈ b.block j, v i, (b.sum_of_zero zero v).trans hv, ?_⟩
  intro j
  refine ⟨⟨U.sum_mem fun i _ ↦ (hm i).1, ?_⟩, ?_, ?_⟩
  · change f (∑ i ∈ b.block j, v i) = 0
    rw [map_sum]
    exact b.zero j
  · have hc := Ports.conformal_subsum (c := v) (fun i _ ↦ (hm i).2.1) (b.sub j)
    rwa [hv] at hc
  · intro w hw
    exact b.eval_bound v (rowMap w) (fun i _ ↦ (hm i).2.2 w hw) j

theorem labels [Fintype G] (h : Splits U W B) (f : Vec ℤ n →+ G) :
    Splits (U ⊓ f.ker) W (Fintype.card G * B) :=
  h.group _ fun _ _ _ ↦ Balance.group_blocks _ _

end Splits

/-- Two points sufficiently far apart in level admit one inward exchange
which preserves their sum vector, hence the sum of every linear cost. -/
def Exchange (X : Set (Vec ℤ n)) (w : Vec ℤ n) (M : ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ X → y ∈ X → 2 * (M : ℤ) ≤ rowMap w y - rowMap w x →
    ∃ x' ∈ X, ∃ y' ∈ X, x' + y' = x + y ∧
      rowMap w x' = rowMap w x + M ∧ rowMap w y' = rowMap w y - M

theorem exchange (hm : Movable X U) (hs : Splits U W B) {w : Vec ℤ n} (hw : w ∈ W) :
    Exchange X w (modulus B) := by
  intro x y hx hy hgap
  obtain ⟨k, v, hv, h⟩ := hs _ (hm.sub hx hy)
  rw [← map_sub, ← hv, map_sum] at hgap
  obtain ⟨s, hsub, he⟩ := extract (fun i _ ↦ (h i).2.2 w hw) hgap
  let d := ∑ i ∈ s, v i
  have hd : d ∈ U := U.sum_mem fun i _ ↦ (h i).1
  have hc := Ports.conformal_subsum (c := v) (fun i _ ↦ (h i).2.1) hsub
  rw [hv] at hc
  obtain ⟨hu, ht⟩ := hm.both hx hy hd hc
  have level : rowMap w d = modulus B := by unfold d; rw [map_sum]; exact he
  refine ⟨_, hu, _, ht, ?_, ?_, ?_⟩
  · abel
  · rw [map_add, level]
  · rw [map_sub, level]

end

section
variable {n M : ℕ} {X : Set (Vec ℤ n)} {w x y : Vec ℤ n} {t : ℤ}

/-- All levels in X agree with t modulo M. -/
def Aligned (X : Set (Vec ℤ n)) (w : Vec ℤ n) (t : ℤ) (M : ℕ) : Prop :=
  ∀ x ∈ X, (M : ℤ) ∣ rowMap w x - t

theorem Aligned.lower (h : Aligned X w t M) (hx : x ∈ X) (ha : rowMap w x < t) :
    (M : ℤ) ≤ t - rowMap w x :=
  Int.le_of_dvd (sub_pos.mpr ha) (by simpa using dvd_neg.mpr (h x hx))

theorem Aligned.upper (h : Aligned X w t M) (hy : y ∈ X) (hb : t < rowMap w y) :
    (M : ℤ) ≤ rowMap w y - t :=
  Int.le_of_dvd (sub_pos.mpr hb) (h y hy)

section Score

variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exchange preserves the sum of the two endpoint scores. -/
def AffineScore (f : Vec ℤ n → K) : Prop :=
  ∀ ⦃x y u v⦄, u + v = x + y → f u + f v = f x + f y

/-- Use the shorter chords from the new lower endpoint to the old upper,
and from the old lower to the new upper. -/
private theorem combine {a b u v p q m : K} (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ q)
    (he : u + v = a + b) (h₁ : 0 ≤ p * u + (q - m) * b)
    (h₂ : 0 ≤ (p - m) * a + q * v) : 0 ≤ p * a + q * b := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < p + q - m by linarith)
  have id : (p + q - m) * (p * a + q * b) =
      q * (p * u + (q - m) * b) + p * ((p - m) * a + q * v) -
        p * q * (u + v - (a + b)) := by ring
  rw [id, he, sub_self, mul_zero, sub_zero]
  exact add_nonneg (mul_nonneg (hm.le.trans hq) h₁) (mul_nonneg (hm.le.trans hp) h₂)

/-- Affine inequalities valid on the level set hold at the point of a
crossing chord with the prescribed level. -/
theorem Exchange.chord (h : Exchange X w M) (hm : 0 < M) (ha : Aligned X w t M)
    {f : Vec ℤ n → K} (hf : AffineScore f)
    (ht : ∀ x ∈ X, rowMap w x = t → 0 ≤ f x)
    (hx : x ∈ X) (hy : y ∈ X) (hl : rowMap w x ≤ t) (hu : t ≤ rowMap w y) :
    0 ≤ ((rowMap w y - t : ℤ) : K) * f x + ((t - rowMap w x : ℤ) : K) * f y := by
  suffices aux : ∀ N : ℕ, ∀ x ∈ X, ∀ y ∈ X, rowMap w x ≤ t → t ≤ rowMap w y →
      rowMap w y - rowMap w x ≤ N →
      0 ≤ ((rowMap w y - t : ℤ) : K) * f x + ((t - rowMap w x : ℤ) : K) * f y from
    aux (rowMap w y - rowMap w x).toNat x hx y hy hl hu (by omega)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x hx y hy hl hu hN
    rcases hl.eq_or_lt with hxt | hxt
    · rw [hxt, sub_self, Int.cast_zero, zero_mul, add_zero]
      exact mul_nonneg (Int.cast_nonneg (sub_nonneg.mpr hu)) (ht _ hx hxt)
    rcases hu.eq_or_lt with hyt | hyt
    · rw [← hyt, sub_self, Int.cast_zero, zero_mul, zero_add]
      exact mul_nonneg (Int.cast_nonneg (sub_nonneg.mpr hl)) (ht _ hy hyt.symm)
    have hp := ha.upper hy hyt
    have hq := ha.lower hx hxt
    obtain ⟨u, hux, v, hvx, he, heu, hev⟩ := h hx hy (by omega)
    have h₁ := ih (N - 1) (by omega) u hux y hy (by omega) hu (by omega)
    have h₂ := ih (N - 1) (by omega) x hx v hvx hl (by omega) (by omega)
    rw [heu, ← sub_sub, Int.cast_sub _ (M : ℤ)] at h₁
    rw [hev, sub_right_comm, Int.cast_sub _ (M : ℤ)] at h₂
    exact combine (m := ((M : ℤ) : K)) (by exact_mod_cast hm)
      (by exact_mod_cast hp) (by exact_mod_cast hq) (hf he) h₁ h₂

end Score

end

section
variable {n M : ℕ} {X : Set (Vec ℤ n)} {w : Vec ℤ n} {t : ℤ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A single slope works simultaneously for all points. Lower levels give
upper bounds on the slope and upper levels give lower bounds. -/
theorem Exchange.extend_score (h : Exchange X w M) (hm : 0 < M) (ha : Aligned X w t M)
    (fin : X.Finite) {f : Vec ℤ n → K} (hf : AffineScore f)
    (ht : ∀ z ∈ X, rowMap w z = t → 0 ≤ f z) :
    ∃ θ : K, ∀ z ∈ X, θ * ((t - rowMap w z : ℤ) : K) ≤ f z := by
  let L := {z ∈ X | rowMap w z < t}
  let H := {z ∈ X | t < rowMap w z}
  by_cases low : L.Nonempty
  · obtain ⟨a, ⟨ha', hl⟩, hmin⟩ := Set.exists_min_image L
      (fun z ↦ f z / ((t - rowMap w z : ℤ) : K))
      (fin.subset (fun _ hz ↦ hz.1)) low
    refine ⟨f a / ((t - rowMap w a : ℤ) : K), fun z hz ↦ ?_⟩
    rcases lt_trichotomy (rowMap w z) t with h₁ | h₁ | h₁
    · exact (le_div_iff₀ (Int.cast_pos.mpr (sub_pos.mpr h₁))).mp (hmin _ ⟨hz, h₁⟩)
    · simpa [h₁] using ht z hz h₁
    · have cross := h.chord hm ha hf ht ha' hz hl.le h₁.le
      rw [div_mul_eq_mul_div, div_le_iff₀ (Int.cast_pos.mpr (sub_pos.mpr hl)),
        ← neg_sub (rowMap w z), Int.cast_neg]
      linarith
  by_cases high : H.Nonempty
  · obtain ⟨a, ⟨_, _⟩, hmax⟩ := Set.exists_max_image H
      (fun z ↦ -f z / ((rowMap w z - t : ℤ) : K))
      (fin.subset (fun _ hz ↦ hz.1)) high
    refine ⟨-f a / ((rowMap w a - t : ℤ) : K), fun z hz ↦ ?_⟩
    rcases lt_trichotomy (rowMap w z) t with h₁ | h₁ | h₁
    · exact (low ⟨z, hz, h₁⟩).elim
    · simpa [h₁] using ht z hz h₁
    · rw [← neg_sub (rowMap w z), Int.cast_neg, mul_neg, neg_le]
      exact (div_le_iff₀ (Int.cast_pos.mpr (sub_pos.mpr h₁))).mp (hmax _ ⟨hz, h₁⟩)
  refine ⟨0, fun z hz ↦ ?_⟩
  rw [zero_mul]
  exact ht z hz (le_antisymm (le_of_not_gt (fun h₁ ↦ high ⟨z, hz, h₁⟩))
    (le_of_not_gt (fun h₁ ↦ low ⟨z, hz, h₁⟩)))

end

variable {n M : ℕ} {X : Set (Vec ℤ n)} {w : Vec ℤ n} {t : ℤ}

theorem cast_row (w x : Vec ℤ n) :
    ((rowMap w x : ℤ) : ℝ) = intVec ℝ w ⬝ᵥ intVec ℝ x := by
  simp [evaluate_int,intVec,dotProduct]

theorem Exchange.slice (h : Exchange X w M) (hm : 0 < M) (ha : Aligned X w t M)
    (fin : X.Finite) {z : Vec ℝ n} (hz : z ∈ convexHull ℝ (intVec ℝ '' X))
    (ht : intVec ℝ w ⬝ᵥ z = t) :
    z ∈ convexHull ℝ {y ∈ intVec ℝ '' X | intVec ℝ w ⬝ᵥ y = t} := by
  by_contra hn
  have hf := ((fin.image (intVec ℝ)).inter_of_left {y | intVec ℝ w ⬝ᵥ y = t})
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (hf.isClosed_convexHull ℝ) hn
  have affine : AffineScore (fun x ↦ b - f (intVec ℝ x)) := by
    intro x y u v hs
    have hsum : intVec ℝ u + intVec ℝ v = intVec ℝ x + intVec ℝ y := by
      funext j
      simpa [intVec] using congrArg (fun a : ℤ ↦ (a : ℝ)) (congrFun hs j)
    have he := congrArg f hsum
    rw [map_add,map_add] at he
    linarith
  obtain ⟨θ,hθ⟩ := h.extend_score hm ha fin affine (fun x hx he ↦
    sub_nonneg.mpr (hf _ (subset_convexHull ℝ _ ⟨⟨x,hx,rfl⟩,
      (cast_row w x).symm.trans (congrArg Int.cast he)⟩)).le)
  let d := fun x ↦ f x - θ * (intVec ℝ w ⬝ᵥ x)
  have sub : intVec ℝ '' X ⊆ {x | d x ≤ b - θ * t} := by
    rintro _ ⟨x,hx,rfl⟩
    have hh := hθ x hx
    rw [Int.cast_sub,cast_row] at hh
    change f (intVec ℝ x) - θ * (intVec ℝ w ⬝ᵥ intVec ℝ x) ≤ b - θ * t
    linarith
  have lin : IsLinearMap ℝ d := by
    constructor
    · intro x y; simp [d,dotProduct_add,mul_add]; ring
    · intro a x; simp [d,dotProduct_smul]; ring
  have hz' : d z ≤ b - θ * t := convexHull_min sub (convex_halfSpace_le lin _) hz
  unfold d at hz'
  rw [ht] at hz'
  exact hb.not_ge ((sub_le_sub_iff_right _).mp hz')

end GroupOptimization.GroupConstrainedIP.Stages.Activity
