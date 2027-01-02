import TrimodularIP.Rounding.RealPacking
import TrimodularIP.Rounding.BatchCount

/-!
# Rounding a good batch (lem:dyadic)

A pass carries the total vector, including the reserve. The inequality on
its D-coordinates says that the unlisted remainder belongs to K. The
quantity ε times the number of entries minus their total loss accounts for
expensive entries when they permanently leave the list.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Batching

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} {n : ℕ}

abbrev Rays (n : ℕ) := Multiset (Fin n → ℤ)

/-- Sum with multiplicity, before weighting the batch. -/
def totalVec (s : Rays n) := realVec s.sum

@[simp] theorem totalVec_empty : totalVec (0 : Rays n) = 0 := by simp [totalVec]

@[simp] theorem totalVec_cons (r : Fin n → ℤ) (s : Rays n) :
    totalVec (r ::ₘ s) = realVec r + totalVec s := by
  rw [totalVec, Multiset.sum_cons, realVecAdd]
  rfl

@[simp] theorem totalVec_add (s t : Rays n) :
    totalVec (s + t) = totalVec s + totalVec t := by
  rw [totalVec, Multiset.sum_add, realVecAdd]
  rfl

/-- Membership in the position face defined by setting the rows I to zero.
The ambient nonnegativity conditions are imposed separately. -/
def Fixed (D : Matrix ι (Fin n) ℤ) (I : Set ι) (x : Fin n → ℝ) : Prop :=
  ∀ i ∈ I, (realMat D *ᵥ x) i = 0

variable [Fintype ι]

/-- An entry eligible for the next scale. -/
def Eligible (D : Matrix ι (Fin n) ℤ) (I : Set ι) (L H : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (q ε : ℝ) (r : Fin n → ℤ) : Prop :=
  PositionRay D r ∧ Fixed D I (realVec r) ∧ H (realVec r) = q ∧ L (realVec r) ≤ ε

/-- The extra condition on the support face of a good batch. -/
def Good (D : Matrix ι (Fin n) ℤ) (H : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (q : ℝ) (s : Rays n) : Prop :=
  ∀ r, PositionRay D r → OnSupportFace D (totalVec s) (realVec r) →
    H (realVec r) = 0 ∨ H (realVec r) = q

/-- The extraction hypothesis, with repetitions and a strictly positive
batch size even at a low value of the constant c. -/
def Extracts (D : Matrix ι (Fin n) ℤ) (I : Set ι) (L H : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (q ε c : ℝ) : Prop :=
  ∀ s : Rays n, (∀ r ∈ s, Eligible D I L H q ε r) → 0 < s.card →
    ∃ b ≤ s, 0 < b.card ∧ batchSize c s.card ≤ b.card ∧ Good D H q b

/-- Parameters shared by all scales. -/
structure System (ι κ : Type) [Fintype ι] (n : ℕ) where
  D : Matrix ι (Fin n) ℤ
  F : Matrix κ (Fin n) ℝ
  γ : Fin n → ℤ
  I : Set ι
  L : (Fin n → ℝ) →ₗ[ℝ] ℝ
  H : (Fin n → ℝ) →ₗ[ℝ] ℝ
  q : ℝ
  ε : ℝ
  rows : RoundingRows D F γ
  tu : D.IsTotallyUnimodular
  price : ConePrice D L
  height : 1 ≤ q
  threshold_pos : 0 < ε
  row : ∃ (j : ι ⊕ κ) (a : ℝ), |a| ≤ 3 ∧ ∀ x, H x = a * (stacked D F *ᵥ x) j

namespace System

variable (X : System ι κ n)

def ListOK (s : Rays n) : Prop := ∀ r ∈ s, Eligible X.D X.I X.L X.H X.q X.ε r

def credit (s : Rays n) : ℝ := X.ε * s.card - X.L (totalVec s)

@[simp] theorem credit_add (s t : Rays n) : X.credit (s+t) = X.credit s + X.credit t := by
  simp [credit]
  ring

@[simp] theorem credit_empty : X.credit 0 = 0 := by simp [credit]

theorem ListOK.rays {X : System ι κ n} {s : Rays n} (h : X.ListOK s) :
    ∀ r ∈ s, PositionRay X.D r := fun r hr ↦ (h r hr).1

theorem ListOK.subset {X : System ι κ n} {s t : Rays n} (h : X.ListOK s) (ht : t ≤ s) :
    X.ListOK t := fun r hr ↦ h r (Multiset.mem_of_le ht hr)

theorem ListOK.sum {X : System ι κ n} {s : Rays n} (h : X.ListOK s) :
    0 ≤ realMat X.D *ᵥ totalVec s ∧ Fixed X.D X.I (totalVec s) ∧
      X.H (totalVec s) = X.q * s.card := by
  refine ⟨positionRaySum_nonneg h.rays, ?_⟩
  induction s using Multiset.induction_on with
  | empty => simp [Fixed]
  | cons r s ih =>
    obtain ⟨_, hr, he, _⟩ := h r (Multiset.mem_cons_self _ _)
    obtain ⟨hfixed, hsum⟩ := ih fun t ht ↦ h t (Multiset.mem_cons_of_mem ht)
    rw [totalVec_cons, map_add, he, hsum, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨fun i hi ↦ ?_, by ring⟩
    rw [mulVec_add, Pi.add_apply, hr i hi, hfixed i hi, add_zero]

/-- The entries surviving decomposition, excluding both zero height and
positive height with loss above the threshold. -/
def keep (s : Rays n) :=
  s.filter fun r ↦ X.H (realVec r) = X.q ∧ X.L (realVec r) ≤ X.ε

/-- Count by height, charging the discarded expensive entries to their loss. -/
theorem keep_bounds {s : Rays n}
    (hs : ∀ r ∈ s, PositionRay X.D r ∧
      (X.H (realVec r) = 0 ∨ X.H (realVec r) = X.q)) :
    X.q * (X.keep s).card ≤ X.H (totalVec s) ∧
      X.ε * X.H (totalVec s) ≤ X.q * (X.L (totalVec s) + X.credit (X.keep s)) := by
  have hq := X.height
  have hq' : 0 ≤ X.q := by linarith
  induction s using Multiset.induction_on with
  | empty => simp [keep]
  | cons r s ih =>
    obtain ⟨hr, hh⟩ := hs r (Multiset.mem_cons_self _ _)
    obtain ⟨h1, h2⟩ := ih fun t ht ↦ hs t (Multiset.mem_cons_of_mem ht)
    have hL := X.price (realVec r) hr.nonneg
    have hp := mul_nonneg hq' hL
    rw [totalVec_cons, map_add, map_add]
    by_cases hk : X.H (realVec r) = X.q ∧ X.L (realVec r) ≤ X.ε
    · have he : X.keep (r ::ₘ s) = r ::ₘ X.keep s := Multiset.filter_cons_of_pos _ hk
      rw [he, Multiset.card_cons, Nat.cast_add, Nat.cast_one, hk.1]
      unfold credit at h2 ⊢
      rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, totalVec_cons, map_add]
      constructor <;> linarith
    · have he : X.keep (r ::ₘ s) = X.keep s := Multiset.filter_cons_of_neg _ hk
      rw [he]
      rcases hh with hh | hh
      · rw [hh]
        constructor <;> linarith
      · have heps := lt_of_not_ge (fun e ↦ hk ⟨hh, e⟩)
        rw [hh]
        constructor <;> linarith [mul_le_mul_of_nonneg_left heps.le hq']

/-- A rounding pass from list s to list t with unscaled total vector v
and error at most e units. The reserve is v - 2·totalVec t. -/
structure Pass (s t : Rays n) (v : Fin n → ℝ) (e : ℝ) : Prop where
  ok : X.ListOK t
  dominates : realMat X.D *ᵥ ((2 : ℝ) • totalVec t) ≤ realMat X.D *ᵥ v
  loss : X.L v ≤ X.L (totalVec s)
  rows : ∀ i, |(stacked X.D X.F *ᵥ (v - totalVec s)) i| ≤ 12 * e
  upper : 2 * (t.card : ℝ) ≤ s.card + 36 * e
  lower : X.credit s ≤ 2 * X.credit t + 36 * X.ε * e
  split : ∃ u, v = (2 : ℝ) • totalVec u ∧ t = X.keep u ∧
    ∀ r ∈ u, PositionRay X.D r ∧ (X.H (realVec r) = 0 ∨ X.H (realVec r) = X.q)

theorem emptyPass : X.Pass 0 0 0 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,⟨0,?_⟩⟩ <;> simp [ListOK,keep]

variable {X : System ι κ n} {s s' t t' : Rays n} {v v' : Fin n → ℝ} {e e' : ℝ}

theorem Pass.mono (h : X.Pass s t v e) (hh : e ≤ e') : X.Pass s t v e' where
  ok := h.ok
  split := h.split
  dominates := h.dominates
  loss := h.loss
  rows i := (h.rows i).trans (by linarith)
  upper := h.upper.trans (by linarith)
  lower := h.lower.trans (by linarith [mul_le_mul_of_nonneg_left hh X.threshold_pos.le])

theorem Pass.add (h : X.Pass s t v e) (h' : X.Pass s' t' v' e') :
    X.Pass (s + s') (t + t') (v + v') (e + e') where
  ok := fun r hr ↦ (Multiset.mem_add.mp hr).elim (h.ok r) (h'.ok r)
  dominates := by
    rw [totalVec_add, smul_add, mulVec_add, mulVec_add]
    exact add_le_add h.dominates h'.dominates
  split := by
    obtain ⟨u,hv,ht,hu⟩ := h.split
    obtain ⟨u',hv',ht',hu'⟩ := h'.split
    refine ⟨u + u',by rw [hv,hv',totalVec_add,smul_add],?_,?_⟩
    · rw [ht,ht',keep,keep,keep,Multiset.filter_add]
    · intro r hr
      exact (Multiset.mem_add.mp hr).elim (hu r) (hu' r)
  loss := by
    rw [map_add, totalVec_add, map_add]
    exact add_le_add h.loss h'.loss
  rows i := by
    rw [totalVec_add, add_sub_add_comm, mulVec_add, Pi.add_apply, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h.rows i) (h'.rows i))
  upper := by
    rw [Multiset.card_add, Multiset.card_add, Nat.cast_add, Nat.cast_add]
    linarith [h.upper, h'.upper]
  lower := by rw [credit_add, credit_add]; linarith [h.lower, h'.lower]

theorem heightDiscrepancy (X : System ι κ n) {u w : Fin n → ℝ}
    (hv : ∀ i, |(stacked X.D X.F *ᵥ (w - (1 / 2 : ℝ) • u)) i| ≤ 6) :
    |2 * X.H w - X.H u| ≤ 36 := by
  obtain ⟨i, a, ha, he⟩ := X.row
  have h : |X.H (w - (1 / 2 : ℝ) • u)| ≤ 18 := by
    rw [he, abs_mul]
    exact (mul_le_mul ha (hv i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [map_sub, map_smul, smul_eq_mul, abs_le] at h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Fintype κ]

/-- Round a single good batch at scale 1/2, adding all discarded terms
to the reserve implicitly. -/
theorem round_good (hs : X.ListOK s) (hg : Good X.D X.H X.q s) :
    ∃ (t : Rays n) (v : Fin n → ℝ), X.Pass s t v 1 := by
  obtain ⟨hsn, hsf, hsh⟩ := hs.sum
  obtain ⟨w, hw, hcost, herr⟩ :=
    roundingSmallLoss X.rows hsn X.L (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hd := abs_le.mp (X.heightDiscrepancy herr)
  rw [hsh] at hd
  obtain ⟨u, hu, hus⟩ := decomposePositionVector X.rows X.tu hw.1
  have hface (r) (hr : r ∈ u) : OnSupportFace X.D (totalVec s) (realVec r) := by
    apply hw.trans
    have h := positionRaySum_face hu hr
    rwa [hus] at h
  obtain ⟨h1, h2⟩ := X.keep_bounds (s := u)
    (fun r hr ↦ ⟨hu r hr, hg r (hu r hr) (hface r hr)⟩)
  have he : totalVec u = realVec w := by rw [totalVec, hus]
  rw [he] at h1 h2
  have hq := X.height
  have hqp : 0 < X.q := by linarith
  have hε := X.threshold_pos
  refine ⟨X.keep u, (2 : ℝ) • realVec w, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨u,by rw [he],rfl,fun r hr ↦ ⟨hu r hr,hg r (hu r hr) (hface r hr)⟩⟩⟩
  · intro r hr
    obtain ⟨hr, hh⟩ := Multiset.mem_filter.mp hr
    exact ⟨hu r hr, fun i hi ↦ (hface r hr).2 i (hsf i hi), hh⟩
  · have hle := positionRaySum_le hu (show X.keep u ≤ u from Multiset.filter_le _ _)
    rw [hus] at hle
    rw [mulVec_smul, mulVec_smul]
    exact smul_le_smul_of_nonneg_left hle (by norm_num)
  · rw [map_smul, smul_eq_mul]
    linarith
  · intro i
    have h := abs_le.mp (herr i)
    change |(stacked X.D X.F *ᵥ ((2 : ℝ) • realVec w - totalVec s)) i| ≤ _
    change -6 ≤ (stacked X.D X.F *ᵥ (realVec w - (1 / 2 : ℝ) • totalVec s)) i ∧
      (stacked X.D X.F *ᵥ (realVec w - (1 / 2 : ℝ) • totalVec s)) i ≤ 6 at h
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_le] at h ⊢
    constructor <;> linarith
  · apply le_of_mul_le_mul_left _ hqp
    linarith
  · apply le_of_mul_le_mul_left _ hqp
    unfold credit at h2 ⊢
    linarith [mul_le_mul_of_nonneg_left hd.1 hε.le, mul_le_mul_of_nonneg_left hcost hqp.le,
      mul_le_mul_of_nonneg_right hq hε.le]

/-- Remove one good batch, then recurse on the strictly smaller remainder.
The output total v is independent of any choice of ordering of the rays. -/
theorem round_scale {s : Rays n} {c : ℝ} (hc : 0 < c) (hex : Extracts X.D X.I X.L X.H X.q X.ε c)
    (hs : X.ListOK s) :
    ∃ (t : Rays n) (v : Fin n → ℝ), X.Pass s t v (potential (threshold c) s.card) := by
  by_cases hz : s = 0
  · subst s
    refine ⟨0, 0, X.emptyPass.mono ?_⟩
    simp [potential, min_eq_left (Batching.threshold_pos c).le]
  have hsp : 0 < s.card := Multiset.card_pos.mpr hz
  obtain ⟨b, hb, hb0, hsize, hgood⟩ := hex s hs hsp
  obtain ⟨u, hu⟩ := exists_add_of_le hb
  have hle : u ≤ s := by rw [hu]; exact le_add_self
  have hcard : s.card = b.card + u.card := by rw [hu, Multiset.card_add]
  have hlt : u.card < s.card := by omega
  obtain ⟨t, v, htv⟩ := round_good (hs.subset hb) hgood
  obtain ⟨t', v', htv'⟩ := round_scale (s := u) hc hex (hs.subset hle)
  refine ⟨t + t', v + v', ?_⟩
  have hp := potential_drop (k := b.card) (m := s.card) hc (by exact_mod_cast hb0)
    (by exact_mod_cast Multiset.card_le_card hb) hsize
  have hu' : (s.card : ℝ) - b.card = u.card := by rw [hcard, Nat.cast_add]; ring
  rw [hu'] at hp
  have ha := (htv.add htv').mono hp
  rwa [← hu] at ha
termination_by s.card

end System
end GroupOptimization.TrimodularIP.Batching
