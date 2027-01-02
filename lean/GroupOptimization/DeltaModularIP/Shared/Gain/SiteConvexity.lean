import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import GroupOptimization.DeltaModularIP.Shared.Display.Clearing
import GroupOptimization.DeltaModularIP.Shared.Gain.GroundTest
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! # An extremal integer site and a choice of its weights

Scale the weights to have total mass m. The integer sites lie in a
bounded box. We first maximize the violation of the desired inequality,
then maximize the sum of squared weights on the maximizing set. This
second maximization also distinguishes representations of the same site.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Site

variable {r : ℕ} {ι : Type} [Fintype ι]

def Feasible (m : ℕ) (v : ι → Fin r → ℤ) (z : Fin r → ℤ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = (m : ℝ) ∧
    ∀ j, ∑ i, w i * (v i j : ℝ) = (z j : ℝ)

def gap (m : ℕ) (F : (Fin r → ℤ) → ℤ) (v : ι → Fin r → ℤ) (z : Fin r → ℤ) (w : ι → ℝ) :=
  (m : ℝ) * F z - ∑ i, w i * (F ((m : ℤ) • v i) : ℝ)

def energy (w : ι → ℝ) := ∑ i, (w i)^2

variable {m : ℕ} {v : ι → Fin r → ℤ} {z : Fin r → ℤ} {w : ι → ℝ}

theorem Feasible.le (h : Feasible m v z w) (i) : w i ≤ m := by
  rw [← h.2.1]
  exact Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ i)

theorem Feasible.bound (h : Feasible m v z w) (j) :
    |z j| ≤ ∑ i, (m : ℤ) * |v i j| := by
  have hh : |(z j : ℝ)| ≤ ∑ i, (m : ℝ) * |(v i j : ℝ)| := by
    rw [← h.2.2 j]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul, abs_of_nonneg (h.1 i)]
    exact mul_le_mul_of_nonneg_right (h.le i) (abs_nonneg _)
  exact_mod_cast hh

private theorem compact (m : ℕ) (v : ι → Fin r → ℤ) :
    IsCompact {p : (Fin r → ℤ) × (ι → ℝ) | Feasible m v p.1 p.2} := by
  let b := fun j => ∑ i, (m : ℤ) * |v i j|
  let box := Set.Icc (-b) b ×ˢ Set.Icc (0 : ι → ℝ) (fun _ => (m : ℝ))
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let total := fun p : (Fin r → ℤ) × (ι → ℝ) => ∑ i, p.2 i
  let coord := fun (j : Fin r) (p : (Fin r → ℤ) × (ι → ℝ)) => ∑ i, p.2 i * (v i j : ℝ)
  have ht : Continuous total := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp continuous_snd
  have hc (j) : Continuous (coord j) := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).mul continuous_const
  have hz (j : Fin r) : Continuous (fun p : (Fin r → ℤ) × (ι → ℝ) => (p.1 j : ℝ)) :=
    (continuous_of_discreteTopology (f := fun u : Fin r → ℤ => (u j : ℝ))).comp continuous_fst
  have h := (hb.inter_right (isClosed_eq ht (continuous_const (y := (m : ℝ))))).inter_right
    (isClosed_iInter fun j => isClosed_eq (hc j) (hz j))
  suffices box ∩ {p | total p = (m : ℝ)} ∩ (⋂ j, {p | coord j p = (p.1 j : ℝ)}) =
      {p : (Fin r → ℤ) × (ι → ℝ) | Feasible m v p.1 p.2} by rwa [← this]
  ext p
  constructor
  · rintro ⟨⟨hb', ht'⟩, hc'⟩
    exact ⟨hb'.2.1, ht', fun j => Set.mem_iInter.mp hc' j⟩
  · intro hp
    exact ⟨⟨⟨⟨fun j => (abs_le.mp (hp.bound j)).1, fun j => (abs_le.mp (hp.bound j)).2⟩,
      hp.1, hp.le⟩, hp.2.1⟩, Set.mem_iInter.mpr hp.2.2⟩

def Optimal (m : ℕ) (F : (Fin r → ℤ) → ℤ) (v : ι → Fin r → ℤ)
    (z : Fin r → ℤ) (w : ι → ℝ) : Prop :=
  Feasible m v z w ∧ ∀ y u, Feasible m v y u →
    gap m F v y u ≤ gap m F v z w ∧
    (gap m F v y u = gap m F v z w → energy u ≤ energy w)

theorem exists_optimal (F : (Fin r → ℤ) → ℤ) (h : Feasible m v z w) :
    ∃ y u, Optimal m F v y u := by
  let g := fun p : (Fin r → ℤ) × (ι → ℝ) => gap m F v p.1 p.2
  let e := fun p : (Fin r → ℤ) × (ι → ℝ) => energy p.2
  have hf : Continuous (fun p : (Fin r → ℤ) × (ι → ℝ) => (F p.1 : ℝ)) :=
    (continuous_of_discreteTopology (f := fun u => (F u : ℝ))).comp continuous_fst
  have hg : Continuous g := (continuous_const.mul hf).sub
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      continuous_const)
  have he : Continuous e := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).pow 2
  obtain ⟨p, hp, hmax⟩ := (compact m v).exists_isMaxOn ⟨(z,w), h⟩ hg.continuousOn
  have hc := (compact m v).inter_right (isClosed_eq hg (continuous_const (y := g p)))
  obtain ⟨q, ⟨hq, heq⟩, hbest⟩ := hc.exists_isMaxOn ⟨p, hp, rfl⟩ he.continuousOn
  change g q = g p at heq
  refine ⟨q.1, q.2, hq, fun y u hy => ?_⟩
  change g (y,u) ≤ g q ∧ (g (y,u) = g q → e (y,u) ≤ e q)
  rw [heq]
  exact ⟨hmax hy, fun h' => hbest ⟨hy, h'⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Site

end

/-! # Reflection at an extremal representation

If a second feasible weight vector stays below twice the extremal one
coordinatewise, its reflection is feasible as well. Midpoint convexity
forces both to maximize the gap. The squared-weight tie breaker then
forces the two vectors to coincide.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Site

variable {r m : ℕ} {ι : Type} [Fintype ι] {v : ι → Fin r → ℤ}
  {z y : Fin r → ℤ} {w u : ι → ℝ}

theorem Feasible.reflect (hw : Feasible m v z w) (hu : Feasible m v y u)
    (hle : ∀ i, u i ≤ 2 * w i) :
    Feasible m v ((2 : ℤ) • z - y) (fun i => 2 * w i - u i) := by
  refine ⟨fun i => sub_nonneg.mpr (hle i), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2.1, hu.2.1]
    ring
  · intro j
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2.2 j,
      hu.2.2 j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat]

private theorem energy_eq (h : energy u ≤ energy w)
    (h' : energy (fun i => 2 * w i - u i) ≤ energy w) : u = w := by
  have he : energy u + energy (fun i => 2 * w i - u i) =
      2 * energy w + 2 * ∑ i, (u i - w i)^2 := by
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext i
  have hi := Finset.single_le_sum (f := fun j => (u j - w j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

variable {F : (Fin r → ℤ) → ℤ}

theorem Optimal.rigid (h : Optimal m F v z w)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hu : Feasible m v y u) (hle : ∀ i, u i ≤ 2 * w i) : u = w := by
  let b := fun i => 2 * w i - u i
  let x := (2 : ℤ) • z - y
  obtain ⟨h₁, e₁⟩ := h.2 y u hu
  obtain ⟨h₂, e₂⟩ := h.2 x b (h.1.reflect hu hle)
  have hg : 2 * gap m F v z w ≤ gap m F v y u + gap m F v x b := by
    have hc : 2 * (F z : ℝ) ≤ (F x : ℝ) + F y := by
      exact_mod_cast hm x y z (sub_add_cancel _ _)
    have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m)
    unfold gap b
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  exact energy_eq (e₁ (by linarith)) (e₂ (by linarith))

end GroupOptimization.DeltaModularIP.Shared.Gain.Site

end

/-! # Extremal representations on a small family are vertices

Two weights at least one permit a unit transfer, moving the represented
site by an integer vector. Thus at most one weight can be that large.
When the family has size at most half the total mass, this weight alone
supports reflection of the entire corresponding vertex.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Site

variable {r m : ℕ} {ι : Type} [Fintype ι] {v : ι → Fin r → ℤ}
  {z : Fin r → ℤ} {w : ι → ℝ}
  {F : (Fin r → ℤ) → ℤ}

private theorem Optimal.small_others (h : Optimal m F v z w)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    {i : ι} (hi : 1 ≤ w i) (j : ι) (hne : j ≠ i) : w j < 1 := by
  classical
  by_contra! hj
  let u := fun k => w k + (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hu : Feasible m v (z + v i - v j) u := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have := h.1.1 k
      unfold u
      split_ifs with hki hkj <;> subst_vars <;> linarith
    · simp [u, Finset.sum_sub_distrib, Finset.sum_add_distrib, h.1.2.1]
    · intro l
      simp [u, sub_mul, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.1.2.2]
  have hle (k) : u k ≤ 2 * w k := by
    have := h.1.1 k
    unfold u
    split_ifs with hki hkj <;> subst_vars <;> linarith
  have he := congrFun (h.rigid hm hu hle) i
  simp [u, Ne.symm hne] at he

private theorem Optimal.heavy (h : Optimal m F v z w)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 0 < m) (hc : 2 * Fintype.card ι ≤ m) :
    ∃ i, (m : ℝ) ≤ 2 * w i := by
  classical
  have hc' : 2 * (Fintype.card ι : ℝ) ≤ m := by exact_mod_cast hc
  have hp' : 0 < (m : ℝ) := by exact_mod_cast hp
  have hx : ∃ i, 1 ≤ w i := by
    by_contra! hn
    have hs : ∑ i, w i ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hn i).le
    rw [h.1.2.1] at hs
    simp at hs
    linarith
  obtain ⟨i, hi⟩ := hx
  have hs : ∑ k, w k ≤ ∑ k, ((1 : ℝ) + if k = i then w i else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = i
    · subst k
      simp
    · simpa [hk] using (h.small_others hm hi k hk).le
  rw [h.1.2.1, Finset.sum_add_distrib] at hs
  simp at hs
  exact ⟨i, by linarith⟩

theorem Optimal.gap_nonpos (h : Optimal m F v z w)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 0 < m) (hc : 2 * Fintype.card ι ≤ m) : gap m F v z w ≤ 0 := by
  classical
  obtain ⟨i, hi⟩ := h.heavy hm hp hc
  let u : ι → ℝ := fun j => if j = i then m else 0
  have hu : Feasible m v ((m : ℤ) • v i) u := by
    refine ⟨fun j => by unfold u; split <;> positivity, by simp [u], ?_⟩
    intro l
    simp [u, ite_mul]
  have he : u = w := h.rigid hm hu (by
    intro j
    by_cases hj : j = i
    · simpa [u, hj] using hi
    · simpa [u, hj] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (h.1.1 j))
  have hz : z = (m : ℤ) • v i := by
    funext l
    apply Int.cast_injective (α := ℝ)
    rw [← h.1.2.2, ← hu.2.2, he]
  rw [hz, ← he]
  simp [gap, u, ite_mul]

end GroupOptimization.DeltaModularIP.Shared.Gain.Site

end

/-! # Interpolation of midpoint-convex integer site prices -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

namespace Site

/-- On a fixed family, twice the cardinality suffices for the scale. -/
theorem small_family {r m : ℕ} {ι : Type} [Fintype ι] (F : (Fin r → ℤ) → ℤ)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (v : ι → Fin r → ℤ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (hz : ∀ j, ∑ i, a i * (v i j : ℝ) = 0)
    (hp : 0 < m) (hc : 2 * Fintype.card ι ≤ m) :
    (F 0 : ℝ) ≤ ∑ i, a i * (F ((m : ℤ) • v i) : ℝ) := by
  let w := fun i => (m : ℝ) * a i
  have hw : Feasible m v 0 w := by
    refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) (ha i), ?_, ?_⟩
    · simp [w, ← Finset.mul_sum, hs]
    · intro j
      simp [w, mul_assoc, ← Finset.mul_sum, hz]
  obtain ⟨z, u, h⟩ := exists_optimal F hw
  have hle := (h.2 _ _ hw).1.trans (h.gap_nonpos hm hp hc)
  have hpos : (0 : ℝ) < m := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ hpos
  simpa only [gap, w, mul_assoc, ← Finset.mul_sum] using sub_nonpos.mp hle

end Site

theorem siteConvexity :
    ∀ (r : ℕ) (F : (Fin r → ℤ) → ℤ),
      (∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y) →
      ∀ {ι : Type} [Fintype ι] (v : ι → Fin r → ℤ) (a : ι → ℝ),
        (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        (∀ j, ∑ i, a i * (v i j : ℝ) = 0) →
        (F 0 : ℝ) ≤ ∑ i, a i * (F (((4 * (r + 1) : ℕ) : ℤ) • v i) : ℝ) := by
  intro r F hm ι _ v a ha hs hz
  let m := 4 * (r+1)
  let price := fun i => (F ((m : ℤ) • v i) : ℝ)
  obtain ⟨κ, hκ, f, b, hc, hb, hsum, he, hp⟩ := Site.sparse v price a ha hs
  change (F 0 : ℝ) ≤ ∑ i, a i * price i
  rw [← hp]
  exact Site.small_family (m := m) F hm (v ∘ f) b hb hsum
    (fun j => (he j).trans (hz j)) (by unfold m; omega) (by unfold m; omega)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # From a labelled half-step to exact interpolation

Only the half-step and reachability of all sites constrain the period.
This implication also applies to periods obtained by a different argument.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r d m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

theorem Halves.interpolate (half : Halves T W γ m)
    (full : FullGains T W d) (hm : 0 < m)
    (hd : d.factorial * (Fintype.card G).factorial ∣ m) :
    InterpolationAt T W γ (4 * (r + 1) * m) := by
  intro I f t g c ι _ x w hx hp hw mean
  let l := 4 * (r+1)
  have hl : 0 < l := Nat.mul_pos (by decide) (Nat.succ_pos _)
  choose v hv using fun i ↦ (hx i).2.2.2
  have hs (i : ι) : Site T W γ m f t g ((l : ℤ) • v i) (x i) := by
    refine ⟨(hx i).2.1,(hx i).2.2.1,?_⟩
    rw [hv,← mul_smul,Nat.cast_mul,mul_comm (m : ℤ)]
  have hmean (j : Fin r) : ∑ i, w i * (v i j : ℝ) = 0 := by
    refine centered (v := fun i ↦ v i j) (u := fun i ↦ (W *ᵥ x i) j)
      (Nat.mul_pos hl hm) hw (mean j) ?_
    intro i
    exact congrFun (hv i) j
  obtain ⟨i,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne one_ne_zero)
  obtain ⟨F,hF,hconv⟩ := minima T W γ d m f t g I c full hd half ⟨_,_,hs i⟩
  obtain ⟨y,⟨hy,hy',ht⟩,hc⟩ := (hF 0).1
  rw [smul_zero,add_zero] at ht
  have hprice : (price I c y : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ) := by
    rw [← hc]
    apply (siteConvexity r F hconv v w hp hw hmean).trans
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hp j)
    have h := (hF _).2 _ (hs j)
    rw [(price_in I c _ (hx j).1).1] at h
    exact_mod_cast h
  have ⟨hi,hlow⟩ := enforce_box hw hp (fun i ↦ (hx i).1) hprice
  exact ⟨y,hi,hy,hy',ht,hlow⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Lots of a fixed factorial weight

Once the total reaches K times K!, some weight class has enough terms to
form one lot of weight K!. Repeating this leaves room for the desired half.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

variable {ι : Type} {K : ℕ} (s : Finset ι) (w : ι → ℕ)

theorem one_lot (hK : 0 < K) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ K)
    (hbig : K * K.factorial ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, ∑ i ∈ t, w i = K.factorial := by
  have hmem : ∀ i ∈ s, w i ∈ Icc 1 K := fun i hi ↦ mem_Icc.mpr (hw i hi)
  have hsum : (∑ _j ∈ Icc 1 K, K.factorial) ≤
      ∑ j ∈ Icc 1 K, ∑ i ∈ s with w i = j, w i := by
    rw [sum_fiberwise_of_maps_to hmem w, sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    exact hbig
  obtain ⟨j, hj, hjbig⟩ := exists_le_of_sum_le ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩ hsum
  obtain ⟨hjpos, hjle⟩ := mem_Icc.mp hj
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hjpos hjle
  have heq (t : Finset ι) (ht : t ⊆ s.filter (fun i ↦ w i = j)) :
      ∑ i ∈ t, w i = j * t.card := by
    rw [sum_congr rfl (g := fun _ ↦ j) (fun i hi ↦ (mem_filter.mp (ht hi)).2),
      sum_const, Nat.mul_comm]
    rfl
  rw [heq _ subset_rfl, hr] at hjbig
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left hjbig hjpos)
  exact ⟨t, ht.trans (filter_subset ..), by rw [heq t ht, hc, hr]⟩

theorem lots (hK : 0 < K) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ K)
    (r : ℕ) (hbig : K * K.factorial + r * K.factorial ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, ∑ i ∈ t, w i = r * K.factorial := by
  classical
  induction r generalizing s with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hbig ⊢
    obtain ⟨t, ht, he⟩ := one_lot s w hK hw (by omega)
    have hdiff := sum_sdiff (f := w) ht
    obtain ⟨u, hu, hue⟩ := ih (s \ t) (fun i hi ↦ hw i (sdiff_subset hi)) (by omega)
    refine ⟨u ∪ t, union_subset (hu.trans sdiff_subset) ht, ?_⟩
    rw [sum_union (disjoint_sdiff.symm.mono_left hu), hue, he]

theorem half_lots (hK : 0 < K) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ K)
    {m : ℕ} (hm : K * K.factorial ∣ m) (hmpos : 0 < m)
    (hd : 2 * m ∣ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, 2 * ∑ i ∈ t, w i = ∑ i ∈ s, w i := by
  obtain ⟨q, hq⟩ := hd
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · exact ⟨∅, empty_subset _, by simp [hq]⟩
  have hle := (Nat.le_of_dvd hmpos hm).trans (Nat.le_mul_of_pos_right m hpos)
  have hdiv : K.factorial ∣ m * q :=
    (Nat.dvd_mul_left _ K).trans (hm.trans (Nat.dvd_mul_right _ _))
  obtain ⟨r, hr⟩ := hdiv
  rw [Nat.mul_assoc, hr, Nat.mul_comm K.factorial r] at hq
  rw [hr, Nat.mul_comm K.factorial r] at hle
  obtain ⟨t, ht, he⟩ := lots s w hK hw r (by omega)
  exact ⟨t, ht, by rw [he, hq]⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Halving the total weight by a union of zero-sum blocks -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

theorem batching :
    ∀ {ι G : Type} [AddCommGroup G] [Fintype G] (s : Finset ι) (γ : ι → G)
      (w : ι → ℕ) (B m : ℕ), 0 < B → (∀ i ∈ s, 1 ≤ w i ∧ w i ≤ B) →
      ∑ i ∈ s, γ i = 0 →
      let K := Fintype.card G * B
      K * K.factorial ∣ m → 0 < m → 2 * m ∣ ∑ i ∈ s, w i →
      ∃ t ⊆ s, ∑ i ∈ t, γ i = 0 ∧ 2 * ∑ i ∈ t, w i = ∑ i ∈ s, w i := by
  classical
  intro ι G _ _ s γ w B m hB hw hz K hdiv hm htotal
  obtain ⟨p, hd, hu, hb⟩ := zero_blocks s γ hz
  let weight (u : Finset ι) := ∑ i ∈ u, w i
  have hsub : ∀ u ∈ p, u ⊆ s := biUnion_subset.mp (show p.biUnion id ⊆ s from hu.le)
  have hbound : ∀ u ∈ p, 1 ≤ weight u ∧ weight u ≤ K := by
    intro u h
    obtain ⟨hne, hc, _⟩ := hb u h
    refine ⟨sum_pos (f := w) (fun i hi ↦ (hw i (hsub u h hi)).1) hne, ?_⟩
    calc
      weight u ≤ ∑ _i ∈ u, B := sum_le_sum (fun i hi ↦ (hw i (hsub u h hi)).2)
      _ = u.card * B := by rw [sum_const]; rfl
      _ ≤ K := Nat.mul_le_mul_right B hc
  have hsum : ∑ u ∈ p, weight u = ∑ i ∈ s, w i := by
    rw [← hu, sum_biUnion hd]
    rfl
  obtain ⟨q, hq, he⟩ := half_lots p weight (Nat.mul_pos Fintype.card_pos hB)
    hbound hdiv hm (by rwa [hsum])
  have hqd := hd.subset (coe_subset.mpr hq)
  refine ⟨q.biUnion id, biUnion_subset.mpr (fun u h ↦ hsub u (hq h)), ?_, ?_⟩
  · rw [sum_biUnion hqd]
    exact sum_eq_zero (fun u h ↦ (hb u (hq h)).2.2)
  · rw [sum_biUnion hqd, ← hsum]
    exact he

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # The explicit interpolation modulus -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem halving :
    open Matrix in
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
      (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (γ : Fin N → G) (B m : ℕ), 0 < B → Splits T W B →
        let K := Fintype.card G * B
        K * K.factorial ∣ m → 0 < m → Halves T W γ m := halving_of_batching batching

theorem period_pos {a B : ℕ} (ha : 0 < a) (hB : 0 < B) (d : ℕ) :
    0 < period a B d :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hB)
    (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)

/-- The residue period is independent of the right side, prices and pins. -/
theorem interpolation :
    open Matrix in
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
      (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (γ : Fin N → G) (B d : ℕ), 0 < B → 0 < d → 0 < r →
      Splits T W B → FullGains T W d →
      InterpolationAt T W γ (modulus r (Fintype.card G) B d) := by
  intro N h r G _ _ T W γ B d hB _ _ split full
  let a := Fintype.card G
  let m := period a B d
  have hm : 0 < m := period_pos Fintype.card_pos hB d
  have hK : a * B * (a * B).factorial ∣ m :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply (halving T W γ B m hB split hK hm).interpolate full hm
  unfold m period
  rw [mul_assoc]
  exact dvd_mul_left _ _

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Normalizing the separating combination

A nonnegative combination with vanishing centered gains and strictly
negative centered cost has positive total weight. Dividing by the total
produces a mixture at the target that violates the threshold.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain.DualPrice

variable {ι : Type} [Fintype ι] {r : ℕ} {v : ι → Fin r → ℤ} {c : ι → ℤ}
  {t : Fin r → ℤ} {V : ℤ}

theorem normalize {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hg : ∀ j, ∑ i, y i * ((v i j : ℝ) - t j) = 0)
    (hc : ∑ i, y i * ((c i : ℝ) - V) < 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) ∧ ∑ i, w i * (c i : ℝ) < V := by
  have hsum : 0 < ∑ i, y i := by
    have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hy i)
    apply lt_of_le_of_ne hn
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp he.symm
    have h0 (i) := hz i (Finset.mem_univ _)
    simp [h0] at hc
  refine ⟨fun i => y i / ∑ j, y j, fun i => div_nonneg (hy i) hsum.le,
    by rw [← Finset.sum_div, div_self hsum.ne'], ?_, ?_⟩
  · intro j
    have h := hg j
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] at h
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_iff hsum.ne', h, mul_comm]
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_neg] at hc
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_lt_iff₀ hsum, mul_comm (V : ℝ)]
    exact hc

end GroupOptimization.DeltaModularIP.Shared.Gain.DualPrice

/-! # Rational dual prices for a real mixture bound

A rational Farkas certificate for infeasibility of the price inequalities
would give a real mixture violating the lower bound. Conversely, summing
the price inequalities against the mixture cancels the centered gains.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

namespace DualPrice

open Matrix

private theorem real_cast_sum {α : Type} [Fintype α] (f : α → ℚ) :
    ((∑ i, f i : ℚ) : ℝ) = ∑ i, (f i : ℝ) :=
  map_sum (Rat.castHom ℝ) f Finset.univ

variable {ι : Type} [Fintype ι] {r : ℕ} {v : ι → Fin r → ℤ} {c : ι → ℤ}
  {t : Fin r → ℤ} {V : ℤ}

theorem exists_price (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) → (V : ℝ) ≤ ∑ i, w i * (c i : ℝ)) :
    ∃ p : Fin r → ℚ, ∀ i, (V : ℚ) + ∑ j, p j * ((v i j : ℚ) - (t j : ℚ)) ≤ (c i : ℚ) := by
  let A : Matrix ι (Fin r) ℚ := Matrix.of fun i j => (v i j : ℚ) - t j
  let b := fun i => (c i : ℚ) - V
  suffices ∃ p, A *ᵥ p ≤ b by
    obtain ⟨p, hp⟩ := this
    refine ⟨p, fun i => ?_⟩
    rw [add_comm, ← le_sub_iff_add_le]
    simpa only [A, b, mulVec, dotProduct, of_apply, mul_comm] using hp i
  by_contra hn
  obtain ⟨y, hy, hg, hc⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hn
  have hg' (j) : ∑ i, (y i : ℝ) * ((v i j : ℝ) - t j) = 0 := by
    have hj := congrFun hg j
    simp only [vecMul, dotProduct, A, of_apply, Pi.zero_apply] at hj
    simpa only [real_cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_zero]
      using congrArg (fun q : ℚ => (q : ℝ)) hj
  have hc' : ∑ i, (y i : ℝ) * ((c i : ℝ) - V) < 0 := by
    simp only [dotProduct, b] at hc
    simpa only [real_cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_zero]
      using (Rat.cast_lt (K := ℝ)).mpr hc
  obtain ⟨w, hw, hs, ht, hlt⟩ := normalize (fun i => Rat.cast_nonneg.mpr (hy i)) hg' hc'
  exact hlt.not_ge (h w hw hs ht)

theorem real_bound (hp : ∃ p : Fin r → ℚ, ∀ i,
    (V : ℚ) + ∑ j, p j * ((v i j : ℚ) - (t j : ℚ)) ≤ (c i : ℚ))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ht : ∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) :
    (V : ℝ) ≤ ∑ i, w i * (c i : ℝ) := by
  obtain ⟨p, hp⟩ := hp
  have h (i) : (V : ℝ) + ∑ j, (p j : ℝ) * ((v i j : ℝ) - (t j : ℝ)) ≤ (c i : ℝ) := by
    simpa only [real_cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_intCast]
      using (Rat.cast_le (K := ℝ)).mpr (hp i)
  have he (j) : ∑ i, w i * ((v i j : ℝ) - (t j : ℝ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, hs, one_mul, sub_self]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hw i))
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [Finset.sum_comm]
  have hz (j) : ∑ i, w i * ((p j : ℝ) * ((v i j : ℝ) - (t j : ℝ))) = 0 := by
    simp_rw [mul_left_comm (w _) (p j : ℝ)]
    rw [← Finset.mul_sum, he, mul_zero]
  simp [hz]

end DualPrice

theorem dualPrice :
    ∀ {ι : Type} [Fintype ι] {r : ℕ} (v : ι → Fin r → ℤ) (c : ι → ℤ) (t : Fin r → ℤ) (V : ℤ),
      (∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        (∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) → (V : ℝ) ≤ ∑ i, w i * (c i : ℝ)) ↔
      ∃ p : Fin r → ℚ, ∀ i, (V : ℚ) + ∑ j, p j * ((v i j : ℚ) - (t j : ℚ)) ≤ (c i : ℚ) :=
  fun _ _ _ _ => ⟨DualPrice.exists_price, DualPrice.real_bound⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Exact lower bounds via relaxed factor prices

Farkas over the rationals supplies a price at every valid integral
threshold. The same equivalence covers the empty attainable set.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r S : ℕ} {G : Type} [AddCommGroup G] {P : Fiber N h r G}

theorem Fiber.threshold_of_interpolation (hi : InterpolationAt P.T P.W P.γ S) :
    P.ThresholdAt S := by
  intro I c V
  constructor
  · intro lower
    let Ω := {x // P.Relaxed I S x}
    have : Finite Ω := Box.finite (I := I) (fun _ h ↦ h.1)
    let _ := Fintype.ofFinite Ω
    let x : Ω → Fin N → ℤ := Subtype.val
    have hh : ∃ p, ∀ i : Ω, P.Cut c V (x i) p := by
      apply (dualPrice (fun i ↦ P.W *ᵥ x i) (fun i ↦ c ⬝ᵥ x i) P.t V).mp
      intro w hw hs hm
      obtain ⟨y,h₁,h₂,h₃,h₄,hy⟩ := hi I P.f P.t P.g c x w
        (fun i ↦ relaxed_iff.mp i.property) hw hs hm
      have hl := lower y ⟨h₁,h₂,h₃,h₄⟩
      exact le_trans (by exact_mod_cast hl) hy
    obtain ⟨p,hp⟩ := hh
    exact ⟨p,fun y hy ↦ hp ⟨y,hy⟩⟩
  · rintro ⟨p,hp⟩ x hx
    exact (hp x (hx.relaxed S)).lower hx

/-- Exact dual test, including the case of infeasibility. -/
theorem threshold :
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
      (P : Fiber N h r G) (B d : ℕ), 0 < B → 0 < d → 0 < r →
      Splits P.T P.W B → FullGains P.T P.W d →
      P.ThresholdAt (modulus r (Fintype.card G) B d) := by
  intro N h r G _ _ P B d hB hd hr hs hg
  exact Fiber.threshold_of_interpolation (interpolation _ _ _ _ _ hB hd hr hs hg)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Generating the interpolation modulus

Only the bounded group order and the number of gains select the
index constant. No presentation of the group is hardwired.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine TrimodularIP.Margin

def Task.tune (J : Task) (B d : ℕ) : Task :=
  { J with S := modulus J.r J.L.m B d }

variable {R M g B d : ℕ} {J : Task}

theorem Task.order_eq (J : Task) : Fintype.card J.L.G = J.L.m :=
  (Fintype.card_congr J.L.e.symm).trans (Fintype.card_fin _)

variable {Ω : Type} {K : Ω → Task} {src : Ω → Value}

theorem Task.tuneCode (R g B d : ℕ) (hr : ∀ i, (K i).r ≤ R) (hg : ∀ i, (K i).L.m ≤ g)
    (arg : Binary src (fun i ↦ (K i).data)) :
    Binary src (fun i ↦ ((K i).tune B d).data) := by
  have mod : Binary src (fun i ↦ .idx (modulus (K i).r (K i).L.m B d)) := by
    refine Binary.map arg.fst arg fun E h ↦ ?_
    let key := fun i ↦ ((⟨_,Nat.lt_succ_of_le (hr i)⟩,⟨_,Nat.lt_succ_of_le (hg i)⟩) :
      Fin (R+1) × Fin (g+1))
    refine Run.finiteBranch (key := key)
      (body := fun a _ ↦ .idx (modulus a.1.val a.2.val B d)) ?_ (fun a ↦ Run.const E _)
    intro a
    refine ((h.snd.fst.snd.len.eq (Run.const E a.1.val)).conj
      (h.snd.snd.snd.fst.fst.len.eq (Run.const E a.2.val))).iff fun i ↦ ?_
    constructor
    · exact fun h ↦ Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · rintro rfl
      exact ⟨rfl,rfl⟩
  exact arg.fst.pair (arg.snd.fst.pair (mod.pair arg.snd.snd.snd))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Pricing the exact gain fiber with bounded oracle calls -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]
  (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ)

/-- Recovery can be reused with any threshold implementation. -/
theorem recover_correct (f : Box N → ℤ → Bool)
    (hf : ∀ J V, f J V = true ↔ ∀ x, P.Exact J x → V ≤ c ⬝ᵥ x) :
    P.Optimal c I (recover c f I).1 ∧
      (recover c f I).2.length ≤ (2 * (norm c).natAbs).size + N + 2 := by
  obtain ⟨hlen,hnone,hval⟩ := valueSearch P I c (f I) (hf I)
  unfold recover
  dsimp only
  cases hv : (bestRun (f I) c).1 with
  | none =>
    refine ⟨hnone.mp hv,?_⟩
    simp only [List.length_map]
    omega
  | some v =>
    obtain ⟨hl,hu⟩ := hval v hv
    obtain ⟨hcount,_,_,hopt⟩ :=
      pinning P I c v (fun J ↦ f J (v+1)) fun J ↦ hf J (v+1)
    obtain ⟨x,hx,ha,_,hb⟩ := hopt hl hu
    unfold pin at hx
    dsimp only
    rw [hx]
    refine ⟨⟨ha,hb⟩,?_⟩
    rw [List.length_append,List.length_map,List.length_map]
    omega

/-- This is an oracle reduction. Factor prices are requested only for
the augmented label group. No execution time assumption is hidden in it. -/
theorem fiberPricing :
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
      (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ)
      (M B d : ℕ) (O : Calls N r), 0 < B → 0 < d →
      (∀ i j, |P.W i j| ≤ (M : ℤ)) →
      Splits P.T P.W B → FullGains P.T P.W d →
      (∀ J V, (O J V).Valid P J (modulus r (Fintype.card G) B d) c V) →
      let f := decideAt P c O M
      let result := recover c f I
      P.Optimal c I result.1 ∧
        result.2.length ≤ (2 * (norm c).natAbs).size + N + 2 ∧
        ∀ q ∈ result.2,
          (O q.1 q.2).run P c q.2 ((2*N*M+1)^r + 1) [] = some (f q.1 q.2) ∧
            (f q.1 q.2 = true ↔ ∀ x, P.Exact q.1 x → q.2 ≤ c ⬝ᵥ x) := by
  intro N h r G _ _ P I c M B d O hB hd hw hs hg ho f result
  let S := modulus r (Fintype.card G) B d
  have ht : P.ThresholdAt S := by
    cases r with
    | zero => exact P.no_gains _
    | succ r => exact threshold P B d hB hd (Nat.succ_pos _) hs hg
  have run (J : Box N) (V : ℤ) :
      (O J V).run P c V ((2*N*M+1)^r + 1) [] = some (f J V) ∧
        (f J V = true ↔ ∀ x, P.Exact J x → V ≤ c ⬝ᵥ x) := by
    obtain ⟨b,hb,hv⟩ := cutting P J S M c V (O J V) ht hw (ho J V)
    simp only [f,decideAt,hb,Option.getD_some]
    exact ⟨trivial,hv⟩
  have h := recover_correct P I c f (fun J V ↦ (run J V).2)
  exact ⟨h.1,h.2,fun q _ ↦ run q.1 q.2⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A full pivot using as many supported columns as possible

Replacing a pivot column outside the prescribed support by any
supported column must give a singular matrix. By Cramer's rule
the corresponding rows of the adjugate product vanish on the support.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.BasicLift

open Matrix Finset

variable {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ}

private theorem replacement (I : J → Fin N) (i : J) (j : Fin N) :
    ((A.submatrix id I).adjugate * A) i j =
      (A.submatrix id (Function.update I i j)).det := by
  let D := A.submatrix id I
  have he : D.updateCol i (A.col j) = A.submatrix id (Function.update I i j) := by
    ext a b
    simp only [updateCol_apply,D,submatrix_apply,Function.update_apply,id_eq,col_apply]
    split <;> rfl
  change (D.adjugate *ᵥ A.col j) i = _
  rw [← cramer_eq_adjugate_mulVec,cramer_apply,he]

theorem pivot (h : MaxMinors A d) (F : Finset (Fin N)) :
    ∃ I : J → Fin N, (A.submatrix id I).det ≠ 0 ∧
      ∀ i, I i ∉ F → ∀ j ∈ F, ((A.submatrix id I).adjugate * A) i j = 0 := by
  classical
  let B := univ.filter fun I : J → Fin N ↦ (A.submatrix id I).det ≠ 0
  let inside := fun I : J → Fin N ↦ univ.filter fun i ↦ I i ∈ F
  obtain ⟨I₀,h₀⟩ := h.pivot
  have hB : B.Nonempty := ⟨I₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  obtain ⟨I,hI,best⟩ := exists_max_image B (fun I ↦ (inside I).card) hB
  refine ⟨I,(mem_filter.mp hI).2,?_⟩
  intro i hi j hj
  rw [replacement]
  by_contra hdet
  let K := Function.update I i j
  have hk : K ∈ B := mem_filter.mpr ⟨mem_univ _,hdet⟩
  apply (not_lt_of_ge (best K hk))
  apply card_lt_card
  constructor
  · intro a ha
    have hf := (mem_filter.mp ha).2
    have hai : a ≠ i := by rintro rfl; exact hi hf
    exact mem_filter.mpr ⟨mem_univ _,by simpa [K,hai] using hf⟩
  · intro sub
    have hmem : i ∈ inside K := by simp [inside,K,hj]
    exact hi (mem_filter.mp (sub hmem)).2

end GroupOptimization.DeltaModularIP.Shared.Gain.BasicLift

/-! # Supported integral lifts after clearing denominators

The chosen pivot can contain columns outside the support. The real
preimage makes their adjugate coefficients vanish. Multiply by the
signed quotient of the factorial by the pivot determinant and scatter
the resulting integers back to their column positions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ}

omit [DecidableEq J] in
private theorem off_support {F : Finset (Fin N)} {x : Fin N → ℝ} {b : J → ℤ}
    (hx : On F x) (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)))
    {D : Matrix J J ℤ} {i : J} (hz : ∀ j ∈ F, (D * A) i j = 0) :
    (D *ᵥ b) i = 0 := by
  apply Int.cast_injective (α := ℝ)
  refine ((Int.castRingHom ℝ).map_mulVec D b i).trans ?_
  change ((D.map (Int.castRingHom ℝ)) *ᵥ (fun j ↦ (b j : ℝ))) i = _
  rw [← he,realMatrix,mulVec_mulVec,← Matrix.map_mul,Int.cast_zero]
  simp only [mulVec,dotProduct]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ F
  · simp [hz j hj]
  · simp [hx j hj]

/-- After clearing denominators, a preimage can be chosen on the original
support, even if the columns that remain do not have full rank. -/
theorem basicLift :
    ∀ {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
      (A : Matrix J (Fin N) ℤ), MaxMinors A d →
      ∀ (F : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ),
        On F x → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
        ∃ y : Fin N → ℤ, On F y ∧ A *ᵥ y = (d.factorial : ℤ) • b := by
  intro J inst dec N d A h F x b hx he
  obtain ⟨I,hI,outside⟩ := BasicLift.pivot h F
  let D := A.submatrix id I
  have dvd : D.det ∣ (d.factorial : ℤ) :=
    Int.dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hI) (h.bound I))
  obtain ⟨k,hk⟩ := dvd
  let v := k • (D.adjugate *ᵥ b)
  have hv : D *ᵥ v = (d.factorial : ℤ) • b := by
    unfold v
    rw [mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,
      one_mulVec,hk,mul_comm,mul_smul]
  refine ⟨∑ i, Pi.single (I i) (v i),?_,?_⟩
  · intro j hj
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hji : j = I i
    · subst j
      have hz : (D.adjugate *ᵥ b) i = 0 := off_support hx he (outside i hj)
      simp [v,hz]
    · exact Pi.single_eq_of_ne hji _
  · rw [← hv,mulVec_sum]
    simp_rw [mulVec_single]
    funext j
    rw [Finset.sum_apply]
    rfl

/-- When no kernel direction is supported on `F`, the lift must agree
with the given preimage scaled by the factorial. -/
theorem lift_independent (h : MaxMinors A d) (F : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ)
    (hx : On F x) (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On F w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * x i = t := by
  obtain ⟨y,hy,eq⟩ := basicLift A h F x b hx he
  let z : Fin N → ℝ := fun i ↦ y i
  have hz : realMatrix A *ᵥ z = (d.factorial : ℝ) • (fun j ↦ (b j : ℝ)) := by
    funext j
    refine ((Int.castRingHom ℝ).map_mulVec A y j).symm.trans ?_
    simp [eq]
  have unique : (d.factorial : ℝ) • x - z = 0 := by
    refine ind _ ?_ ?_
    · intro i hi
      simp [z,hx i hi,hy i hi]
    · rw [mulVec_sub,mulVec_smul,he,hz,sub_self]
  exact fun i ↦ ⟨y i,congrFun (sub_eq_zero.mp unique) i⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A support-preserving integral preimage at a smaller scale

Dividing all readings before the basic lift makes the smaller modulus
available after restriction, regardless of how much rank is lost.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r d L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)} {x : Fin N → ℝ} {p : Fin r → ℤ}

theorem BoundedStack.minors (s : BoundedStack T W d) :
    MaxMinors (fromRows T W) d := ⟨s.pivot,s.bound⟩

theorem stacked_reading (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = (L : ℝ) • realGain p) :
    realMatrix (fromRows T W) *ᵥ x =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) ((L : ℤ) • p) j : ℤ) : ℝ)) := by
  funext j
  cases j with
  | inl i =>
    change (realMatrix T *ᵥ x) i = _
    simp [hT]
  | inr i =>
    change (realMatrix W *ᵥ x) i = _
    simp [hW,realGain]

theorem split_reading
    (h : realMatrix (fromRows T W) *ᵥ x =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) ((L : ℤ) • p) j : ℤ) : ℝ))) :
    realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = (L : ℝ) • realGain p := by
  constructor
  · funext i
    have he := congrFun h (.inl i)
    simp only [Sum.elim_inl,Pi.zero_apply,Int.cast_zero] at he
    exact he
  funext i
  have he := congrFun h (.inr i)
  simp only [Sum.elim_inr,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast] at he
  exact he

theorem BoundedStack.divide (s : BoundedStack T W d) (hL : 0 < L) (hx : On F x)
    (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ z : Fin N → ℤ, On F z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • p := by
  let k := L * d.factorial
  have hk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hL (Nat.factorial_pos d)).ne'
  let y := (k : ℝ)⁻¹ • x
  have hy : On F y := fun i hi ↦ by simp [y,hx i hi]
  have eq : realMatrix (fromRows T W) *ᵥ y =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) p j : ℤ) : ℝ)) := by
    have ht : realMatrix T *ᵥ y = 0 := by simp [y,mulVec_smul,hT]
    have hw : realMatrix W *ᵥ y = (1 : ℕ) • realGain p := by
      unfold y
      rw [mulVec_smul,hW,inv_smul_smul₀ hk,one_smul]
    simpa using stacked_reading (L := 1) (p := p) ht (by simpa using hw)
  obtain ⟨z,hz,he⟩ := basicLift _ s.minors F y (Sum.elim 0 p) hy eq
  rw [fromRows_mulVec] at he
  refine ⟨z,hz,funext fun i ↦ ?_,funext fun i ↦ ?_⟩
  · simpa using congrFun he (.inl i)
  exact congrFun he (.inr i)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Supported integral representatives of divisible readings

An integral pivot lift of the rescaled real point clears the factorial
without spending the modulus needed by the solver.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem Frame.divide {N h r d L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)} {x : Fin N → ℝ} {p : Fin r → ℤ}
    (s : Frame T W d) (hL : 0 < L) (hx : On F x)
    (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ z : Fin N → ℤ, On F z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • p := by
  let k := L * d.factorial
  have hk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hL (Nat.factorial_pos d)).ne'
  let y := (k : ℝ)⁻¹ • x
  have hy : On F y := fun i hi ↦ by simp [y, hx i hi]
  have ht : realMatrix T *ᵥ y = 0 := by simp [y, mulVec_smul, hT]
  have hw : realMatrix W *ᵥ y = realGain p := by
    unfold y
    rw [mulVec_smul, hW, inv_smul_smul₀ hk]
  have eq : realMatrix (fromRows T W) *ᵥ y =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) p j : ℤ) : ℝ)) := by
    simpa using stacked_reading (L := 1) (p := p) ht (by simpa using hw)
  obtain ⟨z, hz, he⟩ := basicLift _ s.joint F y (Sum.elim 0 p) hy eq
  rw [fromRows_mulVec] at he
  refine ⟨z, hz, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa using congrFun he (.inl i)
  exact congrFun he (.inr i)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Moving a free coordinate to the boundary of a unit box -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

/-- Coordinates strictly between the two bounds. -/
def free {N : ℕ} (x : Fin N → ℝ) : Finset (Fin N) :=
  univ.filter fun i ↦ 0 < x i ∧ x i < 1

@[simp] theorem mem_free {N : ℕ} {x : Fin N → ℝ} {i : Fin N} :
    i ∈ free x ↔ 0 < x i ∧ x i < 1 := by
  simp [free]

namespace BoxVertex

/-- For a moving coordinate, time to the endpoint in its direction. -/
private def limit (x w : ℝ) : ℝ := if 0 < w then (1 - x) / w else -x / w

private theorem hit {x w : ℝ} (hx : 0 < x ∧ x < 1) (hw : w ≠ 0) :
    0 < limit x w ∧ (x + limit x w * w = 0 ∨ x + limit x w * w = 1) := by
  unfold limit
  split
  · exact ⟨div_pos (sub_pos.mpr hx.2) ‹0 < w›, .inr (by rw [div_mul_cancel₀ _ hw]; linarith)⟩
  · have hn : w < 0 := lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < w›) hw
    exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos hx.1) hn,
      .inl (by rw [div_mul_cancel₀ _ hw, add_neg_cancel])⟩

private theorem before {x w t : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hw : w ≠ 0)
    (ht : 0 < t) (hb : t ≤ limit x w) : 0 ≤ x + t * w ∧ x + t * w ≤ 1 := by
  unfold limit at hb
  split at hb
  · rename_i hp
    exact ⟨add_nonneg hx.1 (mul_pos ht hp).le, by linarith [(le_div_iff₀ hp).mp hb]⟩
  · have hn : w < 0 := lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < w›) hw
    constructor
    · linarith [(le_div_iff_of_neg hn).mp hb]
    · exact (add_le_of_nonpos_right (mul_neg_of_pos_of_neg ht hn).le).trans hx.2

/-- Only moving coordinates enter the minimum. Every fixed coordinate
stays fixed, and at least one previously free coordinate reaches a bound. -/
theorem step {N : ℕ} {x w : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : On (free x) w) (hw : w ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ (x + t • w) i ∧ (x + t • w) i ≤ 1) ∧
      free (x + t • w) ⊂ free x := by
  let D := univ.filter fun i ↦ w i ≠ 0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  obtain ⟨i, hi, hm⟩ := D.exists_min_image (fun k ↦ limit (x k) (w k))
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hn := (mem_filter.mp hi).2
  have hf : i ∈ free x := by by_contra h; exact hn (hs i h)
  obtain ⟨ht, he⟩ := hit (mem_free.mp hf) hn
  refine ⟨_, ht, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : w k = 0
    · simpa [hk] using hx k
    exact before (hx k) hk ht (hm k (mem_filter.mpr ⟨mem_univ _, hk⟩))
  · intro k hk
    by_contra h
    exact h (by simpa [hs k h] using hk)
  · intro h
    have hb := mem_free.mp (h hf)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb
    rcases he with e | e <;> linarith

end BoxVertex
end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # A basic point in a box without increasing a prescribed coordinate sum -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

namespace BoxVertex

variable {J : Type} {N : ℕ} {A : Matrix J (Fin N) ℤ}
  {F : Finset (Fin N)} {x w : Fin N → ℝ}

private theorem orient (S : Finset (Fin N)) (hs : On (free x) w)
    (hk : realMatrix A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ v : Fin N → ℝ, On (free x) v ∧ realMatrix A *ᵥ v = 0 ∧ v ≠ 0 ∧
      (∑ i ∈ S, v i) ≤ 0 := by
  by_cases h : (∑ i ∈ S, w i) ≤ 0
  · exact ⟨w, hs, hk, hn, h⟩
  refine ⟨-w, fun i hi ↦ by simp [hs i hi], by rw [mulVec_neg, hk, neg_zero],
    neg_ne_zero.mpr hn, ?_⟩
  rw [← neg_nonneg] at h
  simp only [Pi.neg_apply, sum_neg_distrib]
  exact le_of_not_ge h

theorem improve (S : Finset (Fin N)) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : On (free x) w) (hk : realMatrix A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
      (free y).card < (free x).card := by
  obtain ⟨v, hv, hvk, hvn, hvS⟩ := orient S hs hk hn
  obtain ⟨t, ht, hy, hf⟩ := step box hv hvn
  refine ⟨x + t • v, ?_, hy, ?_, ?_, card_lt_card hf⟩
  · intro i hi
    have h : i ∉ free x := by simp [hx i hi]
    simp [hx i hi, hv i h]
  · rw [mulVec_add, mulVec_smul, hvk, smul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hvS)

end BoxVertex

/-- Minimize the number of free coordinates over the feasible points
whose sum on S is no larger than the original sum. Any dependence on
the remaining free columns would give a further improvement. -/
theorem vertex {J : Type} [Fintype J] {N : ℕ} (A : Matrix J (Fin N) ℤ)
    (F S : Finset (Fin N)) (x : Fin N → ℝ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
      ∀ w : Fin N → ℝ, On (free y) w → realMatrix A *ᵥ w = 0 → w = 0 := by
  classical
  let P (n : ℕ) := ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
    (free y).card = n
  have ex : ∃ n, P n := ⟨_, x, hx, box, rfl, le_rfl, rfl⟩
  obtain ⟨y, hy, hybox, he, hl, hm⟩ := Nat.find_spec ex
  refine ⟨y, hy, hybox, he, hl, ?_⟩
  intro w hs hk
  by_contra hn
  obtain ⟨z, hz, bz, hze, hzl, hlt⟩ := BoxVertex.improve S hy hybox hs hk hn
  exact hlt.not_ge (hm.trans_le (Nat.find_min' ex
    (show P (free z).card from ⟨z, hz, bz, hze.trans he, hzl.trans hl, rfl⟩)))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Clearing denominators at a vertex of the unit box

Fixed coordinates are zero or one. Subtracting their contribution
leaves an integral right side supported by the free columns. Their
independence identifies the supported lift with the scaled free part.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

theorem vertex_denominators {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ} (h : MaxMinors A d) (y : Fin N → ℝ) (b : J → ℤ)
    (box : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (he : realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On (free y) w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t := by
  classical
  let z : Fin N → ℤ := fun i ↦ if y i = 1 then 1 else 0
  let u : Fin N → ℝ := fun i ↦ z i
  have hs : On (free y) (y - u) := by
    intro i hi
    by_cases e : y i = 1
    · simp [u, z, e]
    have hz : y i = 0 := by
      by_contra hn
      exact hi (mem_free.mpr ⟨lt_of_le_of_ne (box i).1 (Ne.symm hn),
        lt_of_le_of_ne (box i).2 e⟩)
    simp [u, z, hz]
  have hu : realMatrix A *ᵥ u = (fun j ↦ ((A *ᵥ z) j : ℝ)) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A z j).symm
  have hr : realMatrix A *ᵥ (y - u) = (fun j ↦ ((b - A *ᵥ z) j : ℝ)) := by
    rw [mulVec_sub, he, hu]
    ext j
    simp
  intro i
  obtain ⟨t, ht⟩ := lift_independent h _ _ _ hs hr ind i
  refine ⟨t + (d.factorial : ℤ) * z i, ?_⟩
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ← ht, Pi.sub_apply, mul_sub, sub_add_cancel]

/-- In the unit box with an integral right side, one
can choose a point with denominators dividing d!, without increasing
the sum on prescribed coordinates. -/
theorem basicBox :
    open Finset in
    ∀ {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
      (A : Matrix J (Fin N) ℤ), MaxMinors A d →
      ∀ (F S : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ),
        On F x → (∀ i, 0 ≤ x i ∧ x i ≤ 1) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
        ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
          realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
          ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t := by
  intro J inst dec N d A h F S x b hx box he
  obtain ⟨y, hy, hybox, eq, le, ind⟩ := vertex A F S x hx box
  exact ⟨y, hy, hybox, eq.trans he, le, vertex_denominators h y b hybox (eq.trans he) ind⟩

/-- Delete a bounded set while preserving the exact right hand side. -/
theorem smallDeletion :
    open Finset in
    ∀ d c : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}
        (A : Matrix J (Fin N) ℤ), MaxMinors A d →
        ∀ (F S : Finset (Fin N)), S.card ≤ c → ∀ (x : Fin N → ℝ) (b : J → ℤ),
          On F x → (∀ i, 0 ≤ x i ∧ x i ≤ δ) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
          ∃ y : Fin N → ℝ, On (F \ S) y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ ε) ∧
            realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) := smallDeletion_of_box basicBox

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Improving a linear objective on the original face of the cube -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.WordVertex

open Matrix Finset

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {x w : Fin N → ℝ}

private theorem orient (c : Fin N → ℝ) (hs : On (free x) w)
    (hk : realMatrix T *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ v : Fin N → ℝ, On (free x) v ∧ realMatrix T *ᵥ v = 0 ∧ v ≠ 0 ∧ 0 ≤ c ⬝ᵥ v := by
  by_cases hp : 0 ≤ c ⬝ᵥ w
  · exact ⟨w, hs, hk, hn, hp⟩
  refine ⟨-w, fun i hi ↦ by simp [hs i hi], by rw [mulVec_neg, hk, neg_zero],
    neg_ne_zero.mpr hn, ?_⟩
  rw [dotProduct_neg]
  exact neg_nonneg.mpr (le_of_not_ge hp)

/-- In the face where all original endpoints stay fixed, choose a point
with the fewest free coordinates among those with no loss of value. -/
theorem face (c : Fin N → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ realMatrix T *ᵥ y = 0 ∧
      c ⬝ᵥ x ≤ c ⬝ᵥ y ∧ (∀ i, i ∉ free x → y i = x i) ∧
      ∀ w : Fin N → ℝ, On (free y) w → realMatrix T *ᵥ w = 0 → w = 0 := by
  classical
  let P (n : ℕ) := ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ realMatrix T *ᵥ y = 0 ∧
    c ⬝ᵥ x ≤ c ⬝ᵥ y ∧ (∀ i, i ∉ free x → y i = x i) ∧ (free y).card = n
  have ex : ∃ n, P n := ⟨_, x, box, ht, le_rfl, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨y, bys, hy, hc, he, hm⟩ := Nat.find_spec ex
  refine ⟨y, bys, hy, hc, he, ?_⟩
  intro w hs hk
  by_contra hn
  obtain ⟨v, hv, hvk, hvn, hp⟩ := orient c hs hk hn
  obtain ⟨t, ht', bz, hf⟩ := BoxVertex.step bys hv hvn
  apply (card_lt_card hf).not_ge
  apply hm.trans_le
  apply Nat.find_min' ex
  refine ⟨_, bz, ?_, hc.trans ?_, ?_, rfl⟩
  · rw [mulVec_add, mulVec_smul, hy, hvk, smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht'.le hp)
  · intro i hi
    have hiy : i ∉ free y := by simpa [he i hi] using hi
    simp [hv i hiy, he i hi]

end GroupOptimization.DeltaModularIP.Shared.Gain.WordVertex

/-! # Rounding a kernel point of a TU matrix to a binary word -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

/-- Full row rank supplies the pivot, while TU bounds every minor by one. -/
theorem MaxMinors.of_tu (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) : MaxMinors T 1 := by
  constructor
  · obtain ⟨I, hi⟩ :=
      (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ T)ᵀ).mp full
    rw [← transpose_submatrix, det_transpose] at hi
    change ((T.submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0 at hi
    rw [← Int.cast_det] at hi
    exact ⟨I, by exact_mod_cast hi⟩
  · intro I
    obtain ⟨s, he⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin h) id I
    rw [← he]
    cases s <;> decide

/-- Round inside the face determined by the original endpoints. The
vertex denominator divides 1!, so every coordinate is zero or one. -/
theorem tu_word (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (x c : Fin N → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      c ⬝ᵥ x ≤ c ⬝ᵥ realGain y ∧ (∀ i, (x i = 0 → y i = 0) ∧ (x i = 1 → y i = 1)) := by
  obtain ⟨z, bz, hz, hc, he, ind⟩ := WordVertex.face c box ht
  have ints : ∀ i, ∃ t : ℤ, z i = t := by
    simpa using vertex_denominators (.of_tu tu full) z 0 bz
      (by rw [hz]; ext; simp) ind
  choose y hy using ints
  have eq : z = realGain y := funext hy
  refine ⟨y, ?_, ?_, by rwa [← eq], ?_⟩
  · intro i
    have b := bz i
    rw [hy i] at b
    have : 0 ≤ y i ∧ y i ≤ 1 := by exact_mod_cast b
    omega
  · have cast : realMatrix T *ᵥ realGain y = realGain (T *ᵥ y) :=
      funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T y i).symm
    rw [eq, cast] at hz
    simpa [realGain, funext_iff] using hz
  · intro i
    constructor <;> intro hi <;>
      have e := (hy i).symm.trans ((he i (by simp [hi])).trans hi) <;>
      exact_mod_cast e

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# From positive kernel vectors to positive circuits

Scaling a nonzero vector by its largest coordinate pins a one while
rounding. A binary word of minimum support therefore has minimal support
even among real nonnegative kernel vectors. Replacing each packed word
by such a circuit can only reduce the load of each column.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}

theorem positive_subword (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (x : Fin N → ℝ) (pos : ∀ i, 0 ≤ x i) (nz : x ≠ 0) (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ y ≠ 0 ∧
      ∀ i, x i = 0 → y i = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nz
  obtain ⟨i, _, top⟩ := univ.exists_max_image x ⟨j, mem_univ j⟩
  have hi : 0 < x i := (lt_of_le_of_ne (pos j) (Ne.symm hj)).trans_le (top j (mem_univ j))
  have box (k) : 0 ≤ ((x i)⁻¹ • x) k ∧ ((x i)⁻¹ • x) k ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.mpr hi.le) (pos k),
      (inv_mul_le_iff₀ hi).mpr (by rw [mul_one]; exact top k (mem_univ k))⟩
  obtain ⟨y, bin, ker, _, pins⟩ := tu_word tu full ((x i)⁻¹ • x) 0 box
    (by rw [mulVec_smul, ht, smul_zero])
  refine ⟨y, bin, ker, ?_, fun k hk ↦ (pins k).1 (by simp [hk])⟩
  have one : y i = 1 := (pins i).2 (by simp [hi.ne'])
  exact fun e ↦ zero_ne_one ((congrFun e i).symm.trans one)

theorem positive_subcircuit (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) {x : Fin N → ℤ} (hx : PositiveWord T F x) :
    ∃ y, PositiveCircuit T F y ∧ y ≤ x := by
  classical
  have ex : ∃ n : ℕ, ∃ y, PositiveWord T F y ∧ y ≤ x ∧ (∑ i, (y i).toNat) = n :=
    ⟨_, x, hx, le_rfl, rfl⟩
  obtain ⟨y, hy, le, size⟩ := Nat.find_spec ex
  refine ⟨y, ⟨hy, ?_⟩, le⟩
  intro v pos nz ker sub i hi
  obtain ⟨z, bin, hz, hne, pins⟩ := positive_subword tu full v pos nz ker
  have zeros (k) (hk : y k = 0) : z k = 0 := pins k (sub k hk)
  have word : PositiveWord T F z :=
    ⟨fun k hk ↦ zeros k (hy.1 k hk), bin, hz, hne⟩
  have zy : z ≤ y := by
    intro k
    rcases hy.2.1 k with hk | hk
    · exact (zeros k hk).trans_le hk.ge
    · rw [hk]
      exact (bin k).elim (fun e ↦ e.trans_le zero_le_one) Eq.le
  by_contra hn
  have smaller : (∑ k, (z k).toNat) < ∑ k, (y k).toNat := by
    apply sum_lt_sum (fun k _ ↦ Int.toNat_le_toNat (zy k))
    refine ⟨i, mem_univ i, ?_⟩
    rw [pins i hi, (hy.2.1 i).resolve_left hn]
    decide
  exact smaller.not_ge (size.trans_le (Nat.find_min' ex ⟨z, word, zy.trans le, rfl⟩))

theorem packed_words (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (pack : Packed (PositiveCircuit T F) b) : Packed (PositiveWord T F) b := by
  intro ι _ f w words pos load
  choose g circuits le using fun j ↦ positive_subcircuit tu full (words j)
  apply pack g w circuits pos
  intro i
  refine le_trans (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (pos j)) (load i)
  exact_mod_cast le j i

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A support bound from two residue sites

Perturb the interior point by the difference of the two word lifts.
The coordinate margins keep the perturbation in the same face of the
unit box. Rounding there preserves the outside zeros and can only
increase the chosen linear objective.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r d Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
  {x : Fin N → ℝ} {u w : Fin r → ℝ}

private theorem site_lift (hu : u ∈ sites T W F Q) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
      realMatrix T *ᵥ y = 0 ∧ realMatrix W *ᵥ y = u := by
  obtain ⟨p,⟨z,hz,hb,ht,hw⟩,rfl⟩ := hu
  have cast {k : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) :
      realMatrix A *ᵥ realGain z = realGain (A *ᵥ z) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A z j).symm
  refine ⟨realGain z, fun j hj ↦ by simp [realGain,hz j hj],?_,?_,?_⟩
  · intro j
    rcases hb j with eq | eq <;> simp [realGain,eq]
  · rw [cast,ht]
    ext
    simp [realGain]
  rw [cast,hw]

private theorem perturb_bound {x y z : ℝ}
    (hx : 1 / (2 * (d.factorial : ℝ)) ≤ x ∧ x ≤ 1 / 2)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ x + 2 * fraction d * (y - z) ∧ x + 2 * fraction d * (y - z) ≤ 1 := by
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have eq : 2 * fraction d = 1 / (2 * (d.factorial : ℝ)) := by unfold fraction; ring
  have le : 2 * fraction d ≤ 1 / 2 := by
    rw [eq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have pos : 0 ≤ 2 * fraction d := by rw [eq]; positivity
  have lo := mul_le_mul_of_nonneg_left (show -1 ≤ y - z by linarith) pos
  have hi := mul_le_mul_of_nonneg_left (show y - z ≤ 1 by linarith) pos
  constructor <;> linarith

/-- A word on F attains at least the value of the perturbed lift. The
returned gain need not be divisible by Q. -/
theorem face_support (s : BoundedStack T W d) (hx : InFace T F d x)
    (hu : u ∈ sites T W F Q) (hw : w ∈ sites T W F Q) (c : Fin r → ℝ) :
    ∃ v : Fin r → ℤ, WordGain T W F v ∧
      c ⬝ᵥ (realMatrix W *ᵥ x) + 2 * fraction d * (c ⬝ᵥ u - c ⬝ᵥ w) ≤ c ⬝ᵥ realGain v := by
  obtain ⟨y,hy,by',ty,wy⟩ := site_lift hu
  obtain ⟨z,hz,bz,tz,wz⟩ := site_lift hw
  let p := x + (2 * fraction d) • (y - z)
  have off : On F p := fun j hj ↦ by simp [p,hx.1 j hj,hy j hj,hz j hj]
  have box (j) : 0 ≤ p j ∧ p j ≤ 1 := by
    by_cases hj : j ∈ F
    · exact perturb_bound (hx.2.1 j hj) (by' j) (bz j)
    simp [off j hj]
  have kernel : realMatrix T *ᵥ p = 0 := by
    unfold p
    rw [mulVec_add,mulVec_smul,mulVec_sub,hx.2.2,ty,tz]
    simp
  obtain ⟨a,ba,ta,hc,ha⟩ := tu_word s.tu s.full p (c ᵥ* realMatrix W) box kernel
  refine ⟨W *ᵥ a,⟨a,fun j hj ↦ (ha j).1 (off j hj),ba,ta,rfl⟩,?_⟩
  have cast : realMatrix W *ᵥ realGain a = realGain (W *ᵥ a) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec W a j).symm
  unfold p at hc
  rw [← dotProduct_mulVec, ← dotProduct_mulVec,cast,mulVec_add,mulVec_smul,
    mulVec_sub,wy,wz,dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul] at hc
  exact hc

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Extracting a positive circuit with a nonzero residue

Each nonzero nonnegative integral kernel vector contains a positive
circuit. If the circuit has divisible weight, removing it preserves
the nonzero residue and strictly decreases the coordinate sum.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem extract_circuit (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) {x : Fin N → ℤ}
    (pos : 0 ≤ x) (hx : T *ᵥ x = 0) (nz : x ≠ 0) :
    ∃ y, PositiveCircuit T univ y ∧ y ≤ x := by
  have cast : realMatrix T *ᵥ realGain x = realGain (T *ᵥ x) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T x i).symm
  have ne : realGain x ≠ 0 := by simpa [realGain, funext_iff] using nz
  have nonneg (i) : 0 ≤ realGain x i := by
    change 0 ≤ (x i : ℝ)
    exact_mod_cast (show 0 ≤ x i from pos i)
  obtain ⟨w, bin, ker, hn, pins⟩ := positive_subword tu full (realGain x) nonneg ne
    (by rw [cast, hx]; ext; simp [realGain])
  have word : PositiveWord T univ w := ⟨fun i hi ↦ (hi (mem_univ i)).elim, bin, ker, hn⟩
  obtain ⟨y, hy, le⟩ := positive_subcircuit tu full word
  refine ⟨y, hy, le.trans ?_⟩
  intro i
  have hi : 0 ≤ x i := pos i
  rcases hi.eq_or_lt with he | hp
  · rw [pins i (by simp [realGain, ← he])]
    exact hi
  exact (bin i).elim (fun e ↦ e.trans_le hi) (fun e ↦ e.trans_le (show 1 ≤ x i by omega))

theorem marked_subcircuit (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) (a : Fin N → ℤ) (p : ℕ)
    (x : Fin N → ℤ) (pos : 0 ≤ x) (hx : T *ᵥ x = 0) (mark : ¬ ((p : ℤ) ∣ a ⬝ᵥ x)) :
    ∃ y, PositiveCircuit T univ y ∧ ¬ ((p : ℤ) ∣ a ⬝ᵥ y) ∧ y ≤ x := by
  induction hn : (∑ i, x i).toNat using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have nz : x ≠ 0 := by
      intro he
      exact mark (by rw [he, dotProduct_zero]; exact dvd_zero _)
    obtain ⟨y, hy, le⟩ := extract_circuit tu full pos hx nz
    by_cases hd : (p : ℤ) ∣ a ⬝ᵥ y
    · have hrem : ¬ ((p : ℤ) ∣ a ⬝ᵥ (x - y)) := by
        intro h
        have := dvd_add h hd
        rw [dotProduct_sub, sub_add_cancel] at this
        exact mark this
      have ker : T *ᵥ (x - y) = 0 := by rw [mulVec_sub, hx, hy.1.2.2.1, sub_zero]
      have yp : 0 ≤ y := fun i ↦ (hy.1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
      have smaller : (∑ i, (x - y) i).toNat < n := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hy.1.2.2.2
        have sum : 0 < ∑ i, y i :=
          sum_pos' (fun i _ ↦ yp i) ⟨j, mem_univ j, lt_of_le_of_ne (yp j) (Ne.symm hj)⟩
        have lim : ∑ i, y i ≤ ∑ i, x i := sum_le_sum fun i _ ↦ le i
        simp only [Pi.sub_apply, sum_sub_distrib]
        omega
      obtain ⟨z, hz, hm, hle⟩ := ih _ smaller (x - y) (sub_nonneg.mpr le) ker hrem rfl
      exact ⟨z, hz, hm, hle.trans (sub_le_self _ yp)⟩
    · exact ⟨y, hy, hd, le⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A short objective for every pinning of a binary fiber -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.FiberCost

open Matrix GroupSFM GroupSFM.Machine Pricing TrimodularIP.PriceReduction

variable {n : ℕ} {I : Box n} {x y : Fin n → ℤ}

/-- The compression cutoff is strict. Two words in the box differ by
at most one per coordinate, so the cutoff n + 1 covers every pair. -/
theorem compare (c : Fin n → ℤ) (hx : I.Contains x) (hy : I.Contains y) :
    weights c ⬝ᵥ x ≤ weights c ⬝ᵥ y ↔ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  have h : (∑ j, |(y - x) j|) < ((n + 1 : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℤ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := hx.binary j
        have := hy.binary j
        rw [Pi.sub_apply, abs_le]
        omega
      _ < _ := by simp
  have he := (weights_spec c).2 (y - x) h
  rwa [dotProduct_sub, dotProduct_sub, sub_nonneg, sub_nonneg] at he

theorem correct (J : Task) (B : Box J.n) (c : Fin J.n → ℤ) (out : Value)
    (h : J.optimal B (weights c) out) : J.optimal B c out := by
  rcases h with h | ⟨z, hz, hf, hm⟩
  · exact .inl h
  exact .inr ⟨z, hz, hf, fun w hw ↦ (compare c hf.1 hw.1).mp (hm w hw)⟩

/-- Convert a per-coordinate bit bound to a bound on the diameter
used by the value search. This includes the empty cost vector. -/
theorem diameter (c : Fin n → ℤ) {b : ℕ} (h : ∀ j, (c j).natAbs.size ≤ b) :
    (2 * (norm c).natAbs).size ≤ 2 * n + b := by
  have hn : (norm c).natAbs ≤ n * 2 ^ b := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonneg (norm_nonneg c)]
    calc
      norm c ≤ ∑ _j : Fin n, ((2 ^ b : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Int.natCast_natAbs, Int.ofNat_le]
        exact (Nat.size_le.mp (h j)).le
      _ = _ := by simp
  apply Nat.size_le.mpr
  rw [pow_add]
  refine (Nat.mul_le_mul_left 2 hn).trans_lt ?_
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

/-- One degree works simultaneously for every task, box and price vector. -/
theorem degree : ∃ k : ℕ, ∀ (n : ℕ) (c : Fin n → ℤ),
    (2 * (norm (weights c)).natAbs).size ≤ (n + 2)^k := by
  have hn : Time (fun n : ℕ ↦ n) (fun n ↦ n) := Small.base
  obtain ⟨k, hk⟩ := Time.bound (((Small.const 2).mul hn).add (radixTime hn (hn.add (.const 1))))
  exact ⟨k, fun n c ↦ (diameter (weights c) (weights_spec c).1).trans (hk n)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.FiberCost

/-! # Removing the objective width restriction on exact pricing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates Pricing
open TrimodularIP.Margin TrimodularIP.PriceReduction

namespace FiberCost

variable {Ω : Type} {src : Ω → Value}

/-- Read the cutoff from the array length. The empty array needs no
compression and the positive branch uses the units in the task header. -/
theorem compress {n : Ω → ℕ} {c : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ .integerVector (c i))) :
    Binary src (fun i ↦ .integerVector (weights (c i))) := by
  refine Binary.split (C := fun i ↦ n i = 0) (Act.empty (Act.len arg)) ?_ ?_
  · exact (arg.pull Subtype.val).congr fun i ↦ by
      rw [weights, ite_eq_left i.property]
  let π := Subtype.val (p := fun i ↦ ¬ n i = 0)
  refine Binary.map (seed.pull π) (arg.pull π) fun D hw ↦ ?_
  have hp (i : {i // ¬ n i = 0}) : 0 < n (π i) := Nat.pos_of_ne_zero i.property
  have short := roundCode hw (hw.len.add (.one D)) hp (fun _ ↦ Nat.succ_pos _)
  exact short.congr fun i ↦ by rw [weights, ite_eq_right i.property]

/-- Reuse the complete answer, including the tag for an empty fiber. -/
theorem solve {J : Ω → Task} (h : ExactCode J) {Ξ : Type} (π : Ξ → Ω)
    (I : ∀ i, Box (J (π i)).n) (c : ∀ i, Fin (J (π i)).n → ℤ) :
    Procedure (fun i ↦ (J (π i)).query (I i) (c i))
      (fun i ↦ (J (π i)).optimal (I i) (c i)) := by
  obtain ⟨k, hk⟩ := degree
  obtain ⟨q, d, e, run⟩ := h k
  let x := fun i ↦ (J (π i)).query (I i) (c i)
  let a := fun i ↦ weights (c i)
  have arg : Binary x x := Binary.arg _ _
  have query : Binary x (fun i ↦ (J (π i)).query (I i) (a i)) :=
    arg.fst.pair (arg.snd.fst.pair (compress (c := c) arg.fst.fst arg.snd.snd))
  have short : Procedure (fun i ↦ (J (π i)).query (I i) (a i))
      (fun i ↦ (J (π i)).optimal (I i) (a i)) :=
    ⟨q, d, e, fun i ↦ run (π i) (I i) (a i) (hk _ (c i))⟩
  exact (short.pre query).mono fun i ↦ correct (J (π i)) (I i) (c i)

end FiberCost

theorem costReduction :
    ∀ {Ω : Type} (J : Ω → Task), ExactCode J → UnrestrictedCode J := by
  intro Ω J h
  let X := Σ i : Ω, Box (J i).n × (Fin (J i).n → ℤ)
  obtain ⟨q, d, e, run⟩ := FiberCost.solve h (fun i : X ↦ i.1)
    (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  exact ⟨q, d, e, fun i I c ↦ run ⟨i, I, c⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Advancing an admissible state on the integer machine -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Margin

variable {Ω Ξ : Type} {J : Ω → Task} {src : Ξ → Value}

theorem FactorCode.more (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    (π : Ξ → Ω) {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {V : Ξ → ℤ} {k : Ξ → ℕ} (xs : ∀ i, (J (π i)).Pool (I i) (c i) (k i))
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (list : Binary src (fun i ↦ WordList.encode (xs i).val)) :
    Procedure src (fun i ↦ (J (π i)).Frame (I i) (c i) (V i) (k i + 1)) := by
  have call := h.step R M good π (fun i ↦ (xs i).property.1) arg list
  obtain ⟨v,code,sound⟩ := Procedure.iff_binary.mp call
  let A (i) := (J (π i)).Answer (I i) (c i) (V i)
  let B (i) := {x // Oracles.Stored (J (π i)).fiber (I i) (J (π i)).S (c i) (x :: (xs i).val)}
  refine tagged (A := A) (B := B) (fun _ a ↦ .bit a.val)
    (fun _ b ↦ .integerVector b.val) code ?_ ?_ ?_
  · intro i
    rcases sound i with ⟨b,he,hb⟩ | ⟨x,he,hx⟩
    · exact .inl ⟨⟨b,hb⟩,he⟩
    exact .inr ⟨⟨x,hx⟩,he⟩
  · intro Λ f b hb
    have stop : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst.fst.fst false
    exact ((stop.pull f).pair hb).result fun i ↦ .inl ⟨b i,rfl⟩
  intro Λ f x hx
  have next := WordList.extend (xs := fun i ↦ (xs (f i)).val) (x := fun i ↦ (x i).val)
    (arg.fst.fst.fst.pull f) (list.pull f) hx
  refine next.result fun i ↦ .inr ⟨⟨_,(x i).property,?_⟩,rfl⟩
  rw [List.length_cons,(xs (f i)).property.2]

theorem FactorCode.advance (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    (π : Ξ → Ω) {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {V : Ξ → ℤ} {k : Ξ → ℕ} {v : Ξ → Value}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (state : Binary src v)
    (hv : ∀ i, (J (π i)).Frame (I i) (c i) (V i) (k i) (v i)) :
    Procedure src (fun i ↦ (J (π i)).Frame (I i) (c i) (V i) (k i + 1)) := by
  refine tagged (A := fun i ↦ (J (π i)).Answer (I i) (c i) (V i))
    (B := fun i ↦ (J (π i)).Pool (I i) (c i) (k i)) (fun _ b ↦ .bit b.val)
    (fun _ xs ↦ WordList.encode xs.val) state hv ?_ ?_
  · intro Λ f b hb
    have stop : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst.fst.fst false
    exact ((stop.pull f).pair hb).result fun i ↦ .inl ⟨b i,rfl⟩
  exact fun f xs list ↦ h.more R M good (fun i ↦ π (f i)) xs (arg.pull f) list

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Bounded cutting-plane iteration without oracle calls

The number of available rounds depends on the input dimension and
the fixed gain bounds. Early answers are carried through later rounds.
The final output drops the internal state tag.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates
open TrimodularIP.Margin TrimodularIP.RepresentativeCode TrimodularIP.Program

variable {Ω Ξ : Type} {J : Ω → Task}

set_option maxHeartbeats 1000000 in
theorem FactorCode.decideTest (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    (π : Ξ → Ω) (I : ∀ i, Box (J (π i)).n) (c : ∀ i, Fin (J (π i)).n → ℤ)
    (V : Ξ → ℤ) :
    Procedure (fun i ↦ (J (π i)).test (I i) (c i) (V i))
      (fun i out ↦ ∃ b : Bool, out = .bit b ∧ (b = true ↔ (J (π i)).lower (I i) (c i) (V i))) := by
  let K := fun i ↦ J (π i)
  let src := fun i ↦ (K i).test (I i) (c i) (V i)
  let n := fun i ↦ (K i).fuel R M
  let X := fun i k ↦ {v // (K i).Frame (I i) (c i) (V i) k v}
  let enc := fun i k (v : X i k) ↦ v.val
  let init := fun i ↦ (⟨.pair (.bit true) (WordList.encode ([] : List (Fin (K i).n → ℤ))),
    .inr ⟨⟨[],by simp [Oracles.Stored]⟩,rfl⟩⟩ : X i 0)
  have arg : Binary src src := Binary.arg _ _
  have count := Task.countCode (J := K) (I := I) (c := c) (V := V) R M arg
  have sizeCount : Time (fun i ↦ size (src i)) n := indexBound count
  have dim : Time (fun i ↦ size (src i)) (fun i ↦ (K i).n) :=
    indexBound (Act.len arg.fst.snd.snd)
  have loop : ∃ out : ∀ i, X i (n i), Binary src (fun i ↦ (out i).val) := by
    refine binaryIterate (n := n) (X := X) (enc := enc) (init := init) count
      (WordList.initial (fun i ↦ (K i).n) arg.fst.fst.fst) ?_ ?_
    · let f := fun i : States n X ↦ i.1.1
      have stages : Time (fun i ↦ size (src (f i))) (fun i ↦ i.1.2.val) :=
        (sizeCount.pull f).mono fun i ↦ i.1.2.isLt.le
      have row := ((dim.add dim).add (.const 1)).pull f
      exact (((stages.mul row).add stages).add (.const 6)).mono fun i ↦
        Task.Frame.space i.2.property
    let f := fun i : States n X ↦ i.1.1
    have a := Binary.arg (fun i : States n X ↦ src (f i))
      (fun i ↦ .pair (.idx i.1.2.val) i.2.val)
    have run := h.advance R M good (fun i ↦ π (f i)) (I := fun i ↦ I (f i))
      (c := fun i ↦ c (f i)) (V := fun i ↦ V (f i)) (k := fun i ↦ i.1.2.val)
      a.fst a.snd.snd (fun i ↦ i.2.property)
    obtain ⟨v,code,hv⟩ := Procedure.iff_binary.mp run
    exact ⟨fun i ↦ ⟨v i,hv i⟩,code⟩
  obtain ⟨out,code⟩ := loop
  choose b hb using fun i ↦ Task.Frame.complete (out i).property (good (π i))
  exact (code.congr hb).snd.result fun i ↦ ⟨_,rfl,(b i).property⟩

theorem decisionReduction :
    open Matrix GroupSFM in
    ∀ {Ω : Type} (J : Ω → Task) (R M : ℕ),
      (∀ i, (J i).Good R M) → FactorCode J → DecisionCode J := by
  intro Ω J R M good h
  let X := Σ i : Ω, Box (J i).n × (Fin (J i).n → ℤ) × ℤ
  obtain ⟨q,d,e,run⟩ := h.decideTest R M good (fun i : X ↦ i.1) (fun i ↦ i.2.1)
    (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2)
  exact ⟨q,d,e,fun i I c V ↦ run ⟨i,I,c,V⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Recovering an optimal word from its value on the integer machine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {J : Ω → Task}

namespace PinCode

/-- One iteration per coordinate. The immutable input supplies the data,
cost vector and threshold. Only the current box is carried by the loop. -/
theorem sweep (h : DecisionCode J) {Ξ : Type} (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {src : Ξ → Value} {T : Ξ → ℤ}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (T i))) :
    Binary src (fun i ↦
      (state (fun B ↦ (J (π i)).answer B (c i) (T i)) (I i) (J (π i)).n).input) := by
  let n := fun i ↦ (J (π i)).n
  let B := fun i ↦ state (fun D ↦ (J (π i)).answer D (c i) (T i)) (I i)
  let x := fun i ↦ (J (π i)).test (I i) (c i) (T i)
  refine arg.seq ?_
  have input : Binary x x := Binary.arg _ _
  have init : Binary x (fun i ↦ (I i).input) := input.fst.snd.fst
  have count : Binary x (fun i ↦ .idx (n i)) := Act.len init.fst
  refine Binary.loop (v := fun i k ↦ (B i k).input) count init ?_ ?_
  · exact ((init.sized.pull Sigma.fst).add (.const 3)).mono fun i ↦ storage _ _
  have d := Binary.arg (fun i : Steps n ↦ x i.1)
    (fun i ↦ .pair (.idx i.2.val) (B i.1 i.2.val).input)
  have fixed := d.fst
  have next := step h (fun i : Steps n ↦ π i.1) (I := fun i ↦ B i.1 i.2.val)
    (c := fun i ↦ c i.1) (T := fun i ↦ T i.1) (j := fun i ↦ i.2)
    ((fixed.fst.fst.pair (d.snd.snd.pair fixed.fst.snd.snd)).pair fixed.snd) d.snd.fst
  exact next.congr fun i ↦ congrArg Box.input (state_succ _ _ i.2).symm

end PinCode

/-- A matching lower bound and attainable budget certify the optimal value.
Testing at V + 1 lets the sweep retain a word of cost at most V. -/
theorem DecisionCode.pin (h : DecisionCode J) {Ξ : Type} (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {src : Ξ → Value} {V : Ξ → ℤ}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (hl : ∀ i, (J (π i)).lower (I i) (c i) (V i))
    (hu : ∀ i, ∃ x, (J (π i)).fiber.Exact (I i) x ∧ c i ⬝ᵥ x ≤ V i) :
    Procedure src fun i ↦ (J (π i)).optimal (I i) (c i) := by
  -- Materialize the supplied value once, even when it comes from a search.
  refine Procedure.pre ?_ arg
  let x := fun i ↦ (J (π i)).test (I i) (c i) (V i)
  have input : Binary x x := Binary.arg _ _
  have seed : Binary x (fun _ ↦ Seed.seed true) := input.fst.fst.fst
  have threshold : Binary x (fun i ↦ .rat ((V i + 1 : ℤ) : ℚ)) :=
    Binary.map seed input.snd fun D v ↦ (v.addQ (Run.oneQ D)).congr fun _ ↦ by simp
  have box := PinCode.sweep h π (I := I) (c := c) (T := fun i ↦ V i + 1)
    (input.fst.pair threshold)
  have out := Binary.map seed box.fst fun D y ↦ (Run.yes D).both y
  refine out.result fun i ↦ ?_
  obtain ⟨hy, hc⟩ := PinCode.state_final _ _ _ _ (hu i)
  exact .inr ⟨_, rfl, hy, fun z hz ↦ hc.trans (hl i z hz)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # From threshold tests to a certificate of emptiness or a minimizer -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Margin

theorem DecisionCode.search {Ω Ξ : Type} {J : Ω → Task} (h : DecisionCode J) (k : ℕ)
    (π : Ξ → Ω) (I : ∀ i, Box (J (π i)).n) (c : ∀ i, Fin (J (π i)).n → ℤ)
    (hw : ∀ i, (2 * (norm (c i)).natAbs).size ≤ ((J (π i)).n + 2)^k) :
    Procedure (fun i ↦ (J (π i)).query (I i) (c i))
      (fun i ↦ (J (π i)).optimal (I i) (c i)) := by
  let src := fun i ↦ (J (π i)).query (I i) (c i)
  have a : Binary src src := Binary.arg _ _
  have call := h.value k π (I := I) (c := c) hw a
  refine StepCode.dispatch (Y := fun _ ↦ ℤ) (pack := fun _ v ↦ .rat v) call ?_ ?_
  · intro Λ f v value hv
    exact h.pin (fun i ↦ π (f i)) (I := fun i ↦ I (f i)) (c := fun i ↦ c (f i))
      (V := v) ((a.pull f).pair value) (fun i ↦ (hv i).1) fun i ↦ (hv i).2
  intro Λ f empty
  have no : Binary src (fun _ ↦ .bit false) := Act.bool a.fst.fst.fst false
  exact ((no.pair no).pull f).result fun i ↦ .inl ⟨rfl,empty i⟩

theorem searchReduction :
    open Matrix GroupSFM in
    ∀ {Ω : Type} (J : Ω → Task), DecisionCode J → ExactCode J := by
  intro Ω J h k
  let X := Σ i : Ω, {p : Box (J i).n × (Fin (J i).n → ℤ) //
    (2 * (norm p.2).natAbs).size ≤ ((J i).n + 2)^k}
  obtain ⟨q,d,e,run⟩ := h.search k (fun i : X ↦ i.1) (fun i ↦ i.2.val.1)
    (fun i ↦ i.2.val.2) (fun i ↦ i.2.property)
  exact ⟨q,d,e,fun i I c hw ↦ run ⟨i,(I,c),hw⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Compiled reduction from exact gains to gain residues -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem factorReduction :
    open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {Ω : Type} (J : Ω → Task) (R M : ℕ),
      (∀ i, (J i).Good R M) → FactorCode J → ExactCode J :=
  fun _ R M good h ↦ searchReduction _ (decisionReduction _ R M good h)

theorem exactPricing :
    open GroupSFM.Machine GroupConstrainedIP in
    ∀ {Ω : Type} (J : Ω → Task) (R M : ℕ),
      (∀ i, (J i).Good R M) → FactorCode J → UnrestrictedCode J :=
  fun _ R M good h ↦ costReduction _ (factorReduction _ R M good h)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Uniformity for arbitrary tabulations

A task contains a finite group whose carrier can be any small type,
so the class of all tasks lives one universe higher than a machine code.
If no single triple of program and degrees works, one failing request
per triple already forms a small counterexample family.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine GroupConstrainedIP

theorem uniformExact_of_families {P : Task → Prop}
    (families : ∀ {Ω : Type} (J : Ω → Task), (∀ i, P (J i)) → UnrestrictedCode J) :
    UniformExact P := by
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ J : Task, P J ∧ ¬ ∀ (I : Box J.n) (c : Fin J.n → ℤ),
      Runs a.1 a.2.1 a.2.2 (cost (J.query I c)) (J.query I c) (J.optimal I c) := by
    by_contra h
    refine bad ⟨a.1,a.2.1,a.2.2,fun J hJ ↦ ?_⟩
    exact not_not.mp fun hf ↦ h ⟨J,hJ,hf⟩
  choose J hp hn using failure
  obtain ⟨q,d,e,run⟩ := families J hp
  exact hn (q,d,e) (run (q,d,e))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Exact pricing with a cap-one equation space

The solver chooses the modulus, builds the product table, and handles
all subsequent costs and fixes. Only the assumptions on the original
algebraic data remain.
-/


/-! # Exact gains on a displayed equation space

Use the same modulus as in regular pricing. Only the factor solver
needs the display. Changing the modulus preserves its input data.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine TrimodularIP.Margin

private theorem SplitData.tuned {E : Encoding} {D R M g B d : ℕ} {J : Task}
    (h : SplitData E D R M g B d J) (hB : 0 < B) (hd : 0 < d) :
    let K := J.tune B d
    K.Good R M ∧ K.r ≤ R ∧ 0 < K.S ∧ K.S ≤ modulus R g B d ∧ Displayed E D g K := by
  refine ⟨⟨h.rank,h.entry,h.target,?_⟩,h.rank,?_,?_,
    ⟨h.full,h.cap,h.order,h.display⟩⟩
  · change J.fiber.ThresholdAt (modulus J.r J.L.m B d)
    rw [← J.order_eq]
    rcases Nat.eq_zero_or_pos J.r with hr | hr
    · have zero {n m r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber n m r G) (S : ℕ)
          (hr : r = 0) : P.ThresholdAt S := by
        subst r
        exact P.no_gains S
      exact zero _ _ hr
    exact threshold J.fiber B d hB hd hr h.split h.lattice
  · have ha : 0 < J.L.m := J.order_eq ▸ Fintype.card_pos (α := J.L.G)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (period_pos ha hB d)
  · have hk := Nat.mul_le_mul_right B h.order
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.succ_le_succ h.rank))
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hk
        (Nat.factorial_le hk))) (Nat.factorial_le h.order))

theorem displayExactOfFactor : (
    open Finset Matrix Module GroupSFM GroupConstrainedIP Cap in
    open scoped Classical in
    ∀ (E : Encoding) (D : ℕ), BasePricing E D →
      ∀ {Ω : Type} (J : Ω → Task) (R U g : ℕ),
        (∀ i, (J i).r ≤ R ∧ 0 < (J i).S ∧ (J i).S ≤ U ∧ Displayed E D g (J i)) →
          FactorCode J) → (
    open Finset Matrix Module GroupSFM GroupConstrainedIP Cap in
    open scoped Classical in
    ∀ (E : Encoding) (D : ℕ), BasePricing E D →
      ∀ R M g B d : ℕ, 0 < B → 0 < d → UniformExact (SplitData E D R M g B d)) := by
  intro factor E D base R M g B d hB hd
  apply uniformExact_of_families
  intro Ω J good
  let K := fun i ↦ (J i).tune B d
  have tuned := fun i ↦ (good i).tuned hB hd
  have price := factor E D base K R (modulus R g B d) g fun i ↦ (tuned i).2
  obtain ⟨q,d₁,e₁,run⟩ := exactPricing K R M (fun i ↦ (tuned i).1) price
  let X := Σ i, Box (J i).n × (Fin (J i).n → ℤ)
  let src := fun i : X ↦ (J i.1).query i.2.1 i.2.2
  have arg : Binary src src := Binary.arg _ _
  have code := Task.tuneCode (K := fun i : X ↦ J i.1) R g B d
    (fun i ↦ (good i.1).rank) (fun i ↦ (good i.1).order) arg.fst
  have call : Procedure (fun i : X ↦ (K i.1).query i.2.1 i.2.2)
      (fun i ↦ (J i.1).optimal i.2.1 i.2.2) :=
    ⟨q,d₁,e₁,fun i ↦ run _ _ _⟩
  obtain ⟨p,s,t,solve⟩ := call.pre (code.pair arg.snd)
  exact ⟨p,s,t,fun i I c ↦ solve ⟨i,I,c⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A single nonzero minor controls every full minor

Cross multiplication of the normalized ratio gives an equality of
natural numbers. Its positive denominator can only decrease the bound.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Display Schur Cap

variable {ι E : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι E ℤ)

private theorem cast_minor_mem (I : ι → E) (hi : (M.submatrix id I).det ≠ 0) :
    ((M.submatrix id I).det.natAbs : ℚ) ∈ magnitudes (M.map (Int.castRingHom ℚ)) := by
  refine ⟨Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hi), I, ?_⟩
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
  rfl

theorem full_minor_le_of_pivot [Fintype E] {C : ℕ}
    (hc : rho (space (M.map (Int.castRingHom ℚ))) ≤ C)
    (J : ι → E) (hj : (M.submatrix id J).det ≠ 0) (I : ι → E) :
    (M.submatrix id I).det.natAbs ≤ C * (M.submatrix id J).det.natAbs := by
  by_cases hi : (M.submatrix id I).det = 0
  · simp [hi]
  obtain ⟨a, ha, b, hb, he⟩ := ratio_of_magnitudes (cast_minor_mem M I hi) (cast_minor_mem M J hj)
  have h₁ := atMost_iff_spectrum.mp (rho_le_iff.mp hc) a ha
  have h₂ := pos_of_mem_spectrum hb
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hj))
    (Nat.cast_ne_zero.mpr h₂.ne')] at he
  have heq : (M.submatrix id I).det.natAbs * b = a * (M.submatrix id J).det.natAbs := by
    exact_mod_cast he
  exact (Nat.le_mul_of_pos_right _ h₂).trans (heq.le.trans (Nat.mul_le_mul_right _ h₁))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Transporting the chart pivot to the stacked equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.StackedBound

open Matrix Cap

variable {N h q r a : ℕ} {K : Matrix (Fin q) (Fin N) ℤ}
    {I : Fin q → Fin N}

theorem chart_presents (ha : 0 < a) (hp : K.submatrix id I = (a : ℤ) • 1) :
    Presents K (rowSpace K) ∧ magnitude K I ≠ 0 := by
  have hn : (K.submatrix id I).det ≠ 0 := by
    rw [hp, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by exact_mod_cast ha.ne')
  refine ⟨⟨?_, rfl⟩, Int.natAbs_ne_zero.mpr hn⟩
  apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ K)ᵀ).mpr
  refine ⟨I, ?_⟩
  rw [← transpose_submatrix, det_transpose]
  change (((K.submatrix id I).map fun z ↦ (z : ℚ)).det) ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast hn

/-- Two bases of the same row space have the same nonzero normalized
coordinates. In particular the chart pivot survives the change of basis. -/
theorem pivot_ne {A : Matrix (Fin q) (Fin N) ℤ} (ha : Presents A (rowSpace K))
    (hk : Presents K (rowSpace K)) (hi : magnitude K I ≠ 0) :
    (A.submatrix id I).det ≠ 0 := by
  have hn := (normalized_ne_zero_iff K I).mpr hi
  rw [hk.normalized_eq ha] at hn
  exact Int.natAbs_ne_zero.mp ((normalized_ne_zero_iff A I).mp hn)

variable (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

theorem reindex : (stack T W).submatrix finSumFinEquiv id = fromRows T W := by
  ext (i | i) j <;> simp [stack]
  · exact congrFun (Fin.append_left T W i) j
  · exact congrFun (Fin.append_right T W i) j

theorem span_of_stack :
    Display.space ((fromRows T W).map (Int.castRingHom ℚ)) = rowSpace (stack T W) := by
  rw [← reindex, Display.space, rowSpace]
  change Submodule.span ℚ (Set.range
    (((stack T W).map (Int.castRingHom ℚ)).row ∘ finSumFinEquiv)) = _
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

theorem pivot_det (J : Fin (h + r) → Fin N) :
    ((fromRows T W).submatrix id (J ∘ finSumFinEquiv)).det =
      ((stack T W).submatrix id J).det := by
  rw [← reindex]
  exact det_submatrix_equiv_self finSumFinEquiv ((stack T W).submatrix id J)

end GroupOptimization.DeltaModularIP.Shared.Gain.StackedBound

/-! # Factoring the scale of the added rows out of a pivot -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.StackedBound

open Matrix

variable {N h q r a : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {K : Matrix (Fin q) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {I : Fin q → Fin N}

private theorem scale_det :
    (diagonal (Sum.elim (fun _ : Fin h ↦ (1 : ℤ)) (fun _ : Fin r ↦ (a : ℤ)))).det =
      (a : ℤ)^r := by
  rw [det_diagonal, Fintype.prod_sum_type]
  simp

/-- On the chart pivot the lower rows are selected identity rows
scaled by a. The top rows are a restriction of the given TU matrix. -/
theorem pivot_bound (ht : T.IsTotallyUnimodular)
    (hp : K.submatrix id I = (a : ℤ) • 1)
    (hs : ∃ f : Fin r → Fin q, W = K.submatrix f id)
    (e : Fin h ⊕ Fin r → Fin q) :
    ((fromRows T W).submatrix id (I ∘ e)).det.natAbs ≤ a^r := by
  obtain ⟨f, rfl⟩ := hs
  let U := ((T.submatrix id I)ᵀ.fromCols (1 : Matrix (Fin q) (Fin q) ℤ))ᵀ
  let S := Sum.elim (fun _ : Fin h ↦ (1 : ℤ)) (fun _ : Fin r ↦ (a : ℤ))
  let B := U.submatrix (Sum.map id f) e
  have hu : U.IsTotallyUnimodular := (ht.submatrix id I).transpose.fromCols_one.transpose
  have hb : |B.det| ≤ 1 := (Polyhedra.sign_iff_abs_le _).mp
    ((isTotallyUnimodular_iff_fintype U).mp hu _ (Sum.map id f) e)
  have he : (fromRows T (K.submatrix f id)).submatrix id (I ∘ e) = diagonal S * B := by
    ext i j
    rw [diagonal_mul]
    cases i with
    | inl i =>
      change T i (I (e j)) = 1 * T i (I (e j))
      rw [one_mul]
    | inr i =>
      have hv := congrFun (congrFun hp (f i)) (e j)
      simpa [B, U, S, Matrix.one_apply, eq_comm] using hv
  have hb' : B.det.natAbs ≤ 1 := by
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb
  rw [he, det_mul, scale_det, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ hb').trans (Nat.mul_one _).le

end GroupOptimization.DeltaModularIP.Shared.Gain.StackedBound

/-! # Full minor bounds after adjoining scaled chart rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Cap StackedBound

/-- Transport the chart pivot to the new basis. Its magnitude costs
at most one scale factor per added row. The cap controls the ratio
of every other nonzero minor to this one. -/
theorem stackedBound :
    ∀ {N h q r C a : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ) (I : Fin q → Fin N),
      T.IsTotallyUnimodular → Cap.rowSpace T ≤ Cap.rowSpace K →
      0 < a → K.submatrix id I = (a : ℤ) • (1 : Matrix (Fin q) (Fin q) ℤ) →
      Cap.rho (Cap.rowSpace K) ≤ C → Additional T K W →
      (∃ J, ((fromRows T W).submatrix id J).det ≠ 0) ∧
      (∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ C * a^r) := by
  intro N h q r C a T K W I ht hsub ha hp hc hw
  obtain ⟨hk, hi⟩ := chart_presents ha hp
  have hs : Presents (stack T W) (rowSpace K) :=
    ⟨hw.full, hw.span.trans (sup_eq_right.mpr hsub)⟩
  have he : q = h + r := hk.dim.symm.trans hs.dim
  subst q
  let J := I ∘ (finSumFinEquiv (m := h) (n := r))
  have hj : ((fromRows T W).submatrix id J).det ≠ 0 := by
    rw [pivot_det]
    exact pivot_ne hs hk hi
  have hcap : rho (Display.space ((fromRows T W).map (Int.castRingHom ℚ))) ≤ C := by
    rw [span_of_stack, hs.2]
    exact hc
  refine ⟨⟨J, hj⟩, fun F ↦ (full_minor_le_of_pivot _ hcap J hj F).trans ?_⟩
  exact Nat.mul_le_mul_left C (pivot_bound ht hp hw.selected finSumFinEquiv)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Restricting the stacked equations to a set of columns

Reindex the full stack to obtain the original cap bound. Projection
cannot increase it, even when columns are deleted across a rank drop.
The gain rank is bounded separately by the number of gain rows.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Cap Replication

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

/-- Reading a list of coordinates is a projection followed by a
surjective relabelling of the retained coordinates. -/
private theorem read_cap {q : ℕ} (U : Submodule ℚ (Fin N → ℚ)) (f : Fin q → Fin N) :
    rho (copies U f) ≤ rho U := by
  classical
  let g : Fin q → Set.range f := fun i ↦ ⟨f i,i,rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  have he : copies (Binary.project U (Set.range f)) g = copies U f := by
    rw [copies,Binary.project,← Submodule.map_comp]
    rfl
  rw [← he,rho_copies hg]
  exact rho_project_le _ _

theorem BoundedStack.joint_cap (s : BoundedStack T W d) :
    rho (rowSpace T ⊔ rowSpace W) ≤ d := by
  obtain ⟨I,hI⟩ := s.pivot
  let K := I ∘ (finSumFinEquiv (m := h) (n := r)).symm
  have hp : ((stack T W).submatrix id K).det ≠ 0 := by
    rw [← StackedBound.pivot_det]
    simpa [K,Function.comp_def] using hI
  rw [← Complement.stack_space,rho_le_iff]
  refine ⟨_,stack T W,⟨?_,rfl⟩,fun J ↦ (Nat.div_le_self _ _).trans ?_⟩
  · apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ (stack T W))ᵀ).mpr
    refine ⟨K,?_⟩
    rw [← transpose_submatrix,det_transpose]
    change (((stack T W).submatrix id K).map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hp
  · rw [magnitude,← StackedBound.pivot_det]
    exact s.bound _

theorem BoundedStack.restricted_cap (s : BoundedStack T W d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W)) ≤ d := by
  let f : Fin F.card → Fin N := F.orderEmbOfFin rfl
  have he : rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W) =
      copies (rowSpace T ⊔ rowSpace W) f := by
    rw [copies,Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (span_read T f) (span_read W f)
  rw [he]
  exact (read_cap _ f).trans s.joint_cap

theorem gainRank_le (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) : gainRank T W F ≤ r := by
  have hw : finrank ℚ ↥(rowSpace (restrictCols F W)) ≤ r := by
    rw [rowSpace,← rank_eq_finrank_span_row]
    exact (rank_le_card_height _).trans (Fintype.card_fin _).le
  have := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpace (restrictCols F T)) (rowSpace (restrictCols F W))
  unfold gainRank
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Restricting to a TU row basis

A unit column minor recovers integral coordinates for every discarded
row. At full gain rank the retained rows and the gain rows together
form a basis of the restricted row space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.FullRestriction

open Matrix Module Cap

variable {N t h r : ℕ} {U : Matrix (Fin t) (Fin N) ℤ} {T : Matrix (Fin h) (Fin N) ℤ}

/-- A row basis of a TU matrix spans all of the rows over the integers. -/
theorem integral_factor (tu : U.IsTotallyUnimodular) (basis : Presents U (rowSpace T)) :
    ∃ C : Matrix (Fin h) (Fin t) ℤ, T = C * U := by
  obtain ⟨I, hi⟩ := basis.exists_ne_zero
  let P := U.submatrix id I
  have unit : IsUnit P.det := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    refine le_antisymm ?_ (Nat.pos_of_ne_zero hi)
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin t) id I
    unfold P
    rw [← hs]
    cases s <;> decide
  obtain ⟨A, ha⟩ := Cap.factor basis.2.ge
  have sub : (T.submatrix id I).map (Int.castRingHom ℚ) = A * P.map (Int.castRingHom ℚ) := by
    change (T.map (Int.castRingHom ℚ)).submatrix id I = _
    rw [ha, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    rfl
  let C := T.submatrix id I * P⁻¹
  have hc : C.map (Int.castRingHom ℚ) = A := by
    unfold C
    rw [Matrix.map_mul, sub, Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv P unit]
    simp
  refine ⟨C, Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective ?_⟩
  change T.map (Int.castRingHom ℚ) = (C * U).map (Int.castRingHom ℚ)
  rw [Matrix.map_mul, hc, ha]

theorem pivot (W : Matrix (Fin r) (Fin N) ℤ) (basis : Presents U (rowSpace T))
    (rank : finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) = r) :
    ∃ I, ((fromRows U W).submatrix id I).det ≠ 0 := by
  have dim := Submodule.finrank_mono
    (show rowSpace T ≤ rowSpace T ⊔ rowSpace W from le_sup_left)
  have pres : Presents (stack U W) (rowSpace T ⊔ rowSpace W) := by
    have span := Complement.stack_space U W
    rw [basis.2] at span
    refine ⟨?_, span⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    change t + r = finrank ℚ (rowSpace (stack U W))
    rw [span]
    have := basis.dim
    omega
  obtain ⟨I, hi⟩ := pres.exists_ne_zero
  exact ⟨I ∘ finSumFinEquiv, by rw [StackedBound.pivot_det]; exact Int.natAbs_ne_zero.mp hi⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.FullRestriction

/-! # Bounds for the two equation spaces after restriction

Full minors bound normalized minors even for a presentation with
nontrivial content. Projection can decrease rank but cannot raise the
largest normalized minor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Cap Replication Finset

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem MaxMinors.full (s : MaxMinors T d) : LinearIndependent ℚ (overQ T).row := by
  obtain ⟨I, hi⟩ := s.pivot
  apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ T)ᵀ).mpr
  refine ⟨I, ?_⟩
  rw [← transpose_submatrix, det_transpose]
  change ((T.submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast hi

theorem MaxMinors.cap (s : MaxMinors T d) : rho (rowSpace T) ≤ d :=
  rho_le_iff.mpr ⟨_, T, ⟨s.full, rfl⟩, fun J ↦ (Nat.div_le_self _ _).trans (s.bound J)⟩

theorem Frame.top_cap (s : Frame T W d) : rho (rowSpace T) ≤ d := s.top.cap

theorem Frame.stack_minors (s : Frame T W d) : MaxMinors (stack T W) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.joint.pivot
    refine ⟨I ∘ finSumFinEquiv.symm, ?_⟩
    rw [← StackedBound.pivot_det]
    simpa [Function.comp_def] using hi
  intro J
  rw [← StackedBound.pivot_det]
  exact s.joint.bound _

theorem Frame.joint_cap (s : Frame T W d) : rho (rowSpace T ⊔ rowSpace W) ≤ d := by
  rw [← Complement.stack_space]
  exact s.stack_minors.cap

private theorem project_cap (U : Submodule ℚ (Fin N → ℚ)) (F : Finset (Fin N)) :
    rho (copies U (F.orderEmbOfFin rfl)) ≤ rho U := by
  have eq : copies U (F.orderEmbOfFin rfl) =
      copies (Binary.project U (F : Set (Fin N))) (F.orderIsoOfFin rfl) := by
    rw [copies, copies, Binary.project, ← Submodule.map_comp]
    rfl
  rw [eq, rho_copies (F.orderIsoOfFin rfl).surjective]
  exact rho_project_le _ _

theorem Frame.restricted_top_cap (s : Frame T W d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T)) ≤ d := by
  have eq : rowSpace (restrictCols F T) = copies (rowSpace T) (F.orderEmbOfFin rfl) :=
    span_read _ _
  exact (congrArg rho eq).trans_le ((project_cap _ F).trans s.top_cap)

theorem Frame.restricted_cap (s : Frame T W d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W)) ≤ d := by
  have eq : rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W) =
      copies (rowSpace T ⊔ rowSpace W) (F.orderEmbOfFin rfl) := by
    rw [copies, Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (span_read T _) (span_read W _)
  exact (congrArg rho eq).trans_le ((project_cap _ F).trans s.joint_cap)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Bounding a pivot after adjoining scaled coordinate rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.StackedBound

open Matrix Finset Equiv

private theorem supported_perm {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℤ) (nz : B.det ≠ 0) : ∃ σ : Perm ι, ∀ i, B i (σ i) ≠ 0 := by
  by_contra! h
  apply nz
  rw [← det_transpose, det_apply]
  apply sum_eq_zero
  intro σ _
  obtain ⟨i, hi⟩ := h σ
  rw [prod_eq_zero (mem_univ i) (by exact hi), smul_zero]

/-- A nonzero term in the determinant pairs each added row with its unique
pivot column. Moving those columns to the right leaves a full minor of T. -/
theorem pivot_cap {N h q r a D : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {K : Matrix (Fin q) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    {I : Fin q → Fin N} (ht : ∀ J, (T.submatrix id J).det.natAbs ≤ D)
    (hp : K.submatrix id I = (a : ℤ) • 1)
    (hs : ∃ f : Fin r → Fin q, W = K.submatrix f id)
    (e : Fin h ⊕ Fin r → Fin q) :
    ((fromRows T W).submatrix id (I ∘ e)).det.natAbs ≤ D * a^r := by
  obtain ⟨f, rfl⟩ := hs
  let B := (fromRows T (K.submatrix f id)).submatrix id (I ∘ e)
  change B.det.natAbs ≤ _
  by_cases hz : B.det = 0
  · simp [hz]
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ne
    exact hz (det_zero_of_column_eq ne (fun k ↦ by simp [B, eq]))
  have row (i : Fin r) (j : Fin h ⊕ Fin r) :
      B (.inr i) j = if f i = e j then (a : ℤ) else 0 := by
    change K (f i) (I (e j)) = _
    simpa [Matrix.one_apply] using congrFun (congrFun hp (f i)) (e j)
  obtain ⟨σ, ok⟩ := supported_perm B hz
  have matchRow (i : Fin r) : f i = e (σ (.inr i)) := by
    by_contra ne
    exact ok (.inr i) (by simp [row, ne])
  let J := I ∘ e ∘ σ ∘ Sum.inl
  let L := I ∘ e ∘ σ ∘ Sum.inr
  have block : B.submatrix id σ =
      fromBlocks (T.submatrix id J) (T.submatrix id L) 0 ((a : ℤ) • 1) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp [row, matchRow, inj.eq_iff]
    · change B (.inr i) (σ (.inr j)) = ((a : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) i j
      rw [Matrix.smul_apply]
      simp [row, matchRow, inj.eq_iff, Matrix.one_apply]
  have hd : (B.submatrix id σ).det = (Perm.sign σ : ℤ) * B.det := det_permute' σ B
  rw [block, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one, Fintype.card_fin] at hd
  have eq := congrArg Int.natAbs hd
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul,
    Int.natAbs_of_isUnit (Units.isUnit _), one_mul] at eq
  exact eq.symm.le.trans (Nat.mul_le_mul_right _ (ht J))

end GroupOptimization.DeltaModularIP.Shared.Gain.StackedBound

/-! # Full minor bounds for a scaled chart over bounded top minors -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Cap StackedBound

theorem scaledStack :
    open Finset Module GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {N h q r C a D : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ),
      MaxMinors T D → rowSpace T ≤ rowSpace K → 0 < a → Scaled K a →
      rho (rowSpace K) ≤ C → Additional T K W →
        MaxMinors (fromRows T W) (C * (D * a^r)) := by
  intro N h q r C a D T K W ht hsub ha scaled hc hw
  obtain ⟨I, hp⟩ := scaled
  obtain ⟨hk, hi⟩ := chart_presents ha hp
  have hs : Presents (stack T W) (rowSpace K) :=
    ⟨hw.full, hw.span.trans (sup_eq_right.mpr hsub)⟩
  have he : q = h + r := hk.dim.symm.trans hs.dim
  subst q
  let J := I ∘ (finSumFinEquiv (m := h) (n := r))
  have hj : ((fromRows T W).submatrix id J).det ≠ 0 := by
    rw [pivot_det]
    exact pivot_ne hs hk hi
  have hcap : rho (Display.space ((fromRows T W).map (Int.castRingHom ℚ))) ≤ C := by
    rw [span_of_stack, hs.2]
    exact hc
  refine ⟨⟨J, hj⟩, fun F ↦ (full_minor_le_of_pivot _ hcap J hj F).trans ?_⟩
  exact Nat.mul_le_mul_left C (pivot_cap ht.bound hp hw.selected finSumFinEquiv)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Independent interfaces inside the enumeration of branch equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP

/-- Clipping makes the branch legal even if it has no feasible word. -/
def Reads (D : Panel) (M : ℕ) (v : Fin D.j → ℤ) (f : Fin D.J.h → ℤ) (t : Fin D.J.r → ℤ) :
    Prop :=
  (∀ a, |t a| ≤ ((D.J.n * M : ℕ) : ℤ)) ∧
    ∀ x : Fin D.J.n → ℤ, D.H *ᵥ x = D.b → D.P *ᵥ x = v →
      (∀ i, x i = 0 ∨ x i = 1) → D.J.T *ᵥ x = f ∧ D.J.W *ᵥ x = t

/-- The candidate tag indicates whether this position offers a word. -/
def Candidate {n : ℕ} (v : Value) : Prop :=
  v = noResult ∨ ∃ x : Fin n → ℤ, v = withResult (.integerVector x)

def Best {n l : ℕ} (c : Fin n → ℤ) (v : Fin l → Value) (out : Value) : Prop :=
  (out = noResult ∧ ∀ i, v i = noResult) ∨
  ∃ (x : Fin n → ℤ) (i : Fin l), out = withResult (.integerVector x) ∧ v i = out ∧
    ∀ (j : Fin l) (y : Fin n → ℤ), v j = withResult (.integerVector y) → c ⬝ᵥ x ≤ c ⬝ᵥ y

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

/-! # Correspondence of the two descriptions on a branch -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open Matrix

variable {D : Panel} {k L M : ℕ} {I : Box D.J.n} {x y : Fin D.J.n → ℤ}
  {v : Fin D.j → ℤ} {f : Fin D.J.h → ℤ} {t : Fin D.J.r → ℤ}

theorem mul_A (D : Panel) (x : Fin D.J.n → ℤ) :
    D.A *ᵥ x = Fin.append (D.H *ᵥ x) (D.P *ᵥ x) := by
  ext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    change Fin.append (fun a ↦ D.H a) (fun a ↦ D.P a) (Fin.castAdd D.j i) ⬝ᵥ x = _
    rw [Fin.append_left]
    rfl
  | right i =>
    rw [Fin.append_right]
    change Fin.append (fun a ↦ D.H a) (fun a ↦ D.P a) (Fin.natAdd D.p i) ⬝ᵥ x = _
    rw [Fin.append_right]
    rfl

theorem Valid.equal_H (h : D.Valid k L)
    (hT : D.J.T *ᵥ x = D.J.T *ᵥ y) (hW : D.J.W *ᵥ x = D.J.W *ᵥ y) :
    D.H *ᵥ x = D.H *ᵥ y := by
  have ha := (h.same (x-y)).mpr ⟨by rw [mulVec_sub,hT,sub_self],by rw [mulVec_sub,hW,sub_self]⟩
  rw [mulVec_sub,sub_eq_zero,D.mul_A,D.mul_A] at ha
  ext i
  simpa using congrFun ha (Fin.castAdd D.j i)

theorem Valid.cover (h : D.Valid k L) (hx : D.feasible I x) :
    ∀ a, |(D.P *ᵥ x) a| ≤ ((D.J.n * L : ℕ) : ℤ) :=
  hx.1.gain_le h.entry

theorem Reads.exact (h : D.Reads M v f t) (hx : D.feasible I x) (hp : D.P *ᵥ x = v) :
    (D.J.retarget f t).fiber.Exact I x := by
  obtain ⟨hT,hW⟩ := h.2 x hx.2.1 hp hx.1.binary
  exact ⟨hx.1,hT,hx.2.2,hW⟩

theorem Valid.transmit (h : D.Valid k L) (hx : D.feasible I x)
    (he : (D.J.retarget f t).fiber.Exact I x) (hy : (D.J.retarget f t).fiber.Exact I y) :
    D.feasible I y :=
  ⟨hy.1,(h.equal_H (hy.2.1.trans he.2.1.symm) (hy.2.2.2.trans he.2.2.2.symm)).trans hx.2.1,
    hy.2.2.1⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

/-! # Passing from base pricing to binary equation optimization -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

/-- The distance bound is a promise. The display carries no witness. -/
def closeDisplay (a : ℕ) : Encoding := fun _ X _ ↦ d₂ X ≤ a

end GroupOptimization.DeltaModularIP.Shared.Gain
