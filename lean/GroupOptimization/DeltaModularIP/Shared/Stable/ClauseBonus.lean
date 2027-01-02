import GroupOptimization.DeltaModularIP.Shared.Stable.LP
import GroupOptimization.Minimization.Selection
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! # Maximum weight and the value of one branch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP

variable {V : Type} {m : ℕ} (G : Graph V) (A : Finset V) (w : V → ℤ)

def alpha : ℤ :=
  let U := A.powerset.filter (Independent G)
  (U.image fun S ↦ ∑ i ∈ S, w i).max' (by
    have empty : Independent G ∅ := fun _ h ↦ (notMem_empty _ h).elim
    exact ⟨_, mem_image.mpr ⟨∅, by simp [U, empty], rfl⟩⟩)

def Optimum (S : Finset V) : Prop :=
  S ⊆ A ∧ Independent G S ∧ (∑ i ∈ S, w i) = alpha G A w

def enabled (a : Cut V) : Prop := a.ready ∧ Independent G a.chosen

def rest (a : Cut V) := remainder G A a.block a.chosen

def credit (a : Cut V) :=
  if enabled G a then (∑ i ∈ a.chosen, w i) + alpha G (rest G A a) w else 0

def ValueAt (r : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Pack G A r → let x := input G A w
      Runs q d e (Gain.cost x) x fun out ↦ out = .rat (alpha G A w)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # The maximum independent set value is attained -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type}

theorem attained (G : Graph V) (A : Finset V) (w : V → ℤ) : ∃ S, Optimum G A w S := by
  have mem : alpha G A w ∈ (A.powerset.filter (Independent G)).image (fun S ↦ ∑ i ∈ S, w i) :=
    max'_mem _ _
  obtain ⟨S, hs, eq⟩ := mem_image.mp mem
  obtain ⟨sub, ind⟩ := mem_filter.mp hs
  exact ⟨S, mem_powerset.mp sub, ind, eq⟩

theorem le_alpha {G : Graph V} {A S : Finset V} {w : V → ℤ}
    (sub : S ⊆ A) (ind : Independent G S) : (∑ i ∈ S, w i) ≤ alpha G A w :=
  le_max' ((A.powerset.filter (Independent G)).image (fun U ↦ ∑ i ∈ U, w i)) _
    (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr sub, ind⟩, rfl⟩)

theorem alpha_nonneg (G : Graph V) (A : Finset V) (w : V → ℤ) : 0 ≤ alpha G A w := by
  have empty : Independent G ∅ := fun _ h ↦ (notMem_empty _ h).elim
  simpa using le_alpha (w := w) (empty_subset A) empty

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Separating the fixed contribution from the optimum on the core -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A S : Finset V} {w : V → ℤ}

private theorem sum_mask (sub : S ⊆ A) :
    (∑ i ∈ S, Relax.mask w A i) = ∑ i ∈ S, w i :=
  sum_congr rfl fun _ hi ↦ ite_eq_left (sub hi)

theorem coreAlpha [Fintype V] {x : V → ℚ} (facts : Relax.CoreFacts G A w x) :
    alpha G A w = (∑ i ∈ Relax.ones x, w i) +
      alpha G (Relax.core x) (Relax.mask w (Relax.core x)) := by
  apply le_antisymm
  · obtain ⟨Y, sub, ind, eq⟩ := attained G A w
    rw [← eq]
    refine (facts.bound Y sub ind).trans (add_le_add le_rfl ?_)
    rw [← sum_mask (inter_subset_right (s₁ := Y) (s₂ := Relax.core x))]
    exact le_alpha inter_subset_right (fun _ hu _ hv ↦ ind (mem_inter.mp hu).1 (mem_inter.mp hv).1)
  · obtain ⟨S, sub, ind, eq⟩ := attained G (Relax.core x) (Relax.mask w (Relax.core x))
    have dis : Disjoint (Relax.ones x) S := facts.disjoint.mono_right sub
    rw [← eq, sum_mask sub, ← sum_union dis]
    exact le_alpha (union_subset facts.ones_sub (sub.trans facts.core_sub)) (facts.extend S sub ind)

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Diminishing marginal drops for the profit remaining after pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {V : Type}

structure Market (V : Type) where
  C : Finset V → Prop
  F : Finset V → Prop
  g : V → ℤ

namespace Market

variable [DecidableEq V] (M : Market V)

def gain (D : Finset V) := ∑ i ∈ D, M.g i

def net (p : V → ℤ) (D : Finset V) := M.gain D - ∑ i ∈ D, p i

structure Rules (b : ℕ) (W : ℤ) : Prop where
  empty : M.C ∅
  cup : ∀ {U V}, M.C U → M.C V → M.C (U ∪ V)
  cap : ∀ {U V}, M.C U → M.C V → M.C (U ∩ V)
  real : ∀ {D}, M.F D → M.C D
  bound : ∀ {U}, M.C U → M.gain U ≤ W
  hit : ∀ {D}, M.F D → ∃ H : Finset V, H.card ≤ b ∧
    ∀ U ⊆ D, M.C U → Disjoint U H → M.gain U ≤ 0

def pins (K : ℕ) := ∃ P : Finset V, P.card ≤ K ∧ ∀ D, M.F D → Disjoint D P → M.gain D ≤ 0

def gap (W : ℤ) (K : ℕ) :=
  ∃ (P : Finset V) (p : V → ℤ) (U : Finset V),
    P.card ≤ K ∧ (∀ i, i ∉ P → p i = 0) ∧ (∀ i, |p i| ≤ 2*W) ∧
    M.C U ∧ ∀ D, M.F D → 3 * M.net p D < M.net p U

variable [Fintype V]

def left (P : Finset V) : ℤ :=
  (insert 0 ((univ.filter fun U ↦ M.C U ∧ Disjoint U P).image M.gain)).max'
    (insert_nonempty _ _)

def Best (K : ℕ) (P : Finset V) :=
  P.card ≤ K ∧ ∀ Q : Finset V, Q.card ≤ K → M.left P ≤ M.left Q

def Minimal (K : ℕ) (P : Finset V) :=
  M.Best K P ∧ ∀ Q : Finset V, M.Best K Q → P.card ≤ Q.card

end Market

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Closed flips around a labelled optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {V H : Type} [DecidableEq V] [AddCommGroup H]

def wins (G : Graph V) (A : Finset V) (w : V → ℤ) (l : V → H) (Y : Finset V) :=
  Y ⊆ A ∧ Independent G Y ∧ ∀ S ⊆ A, Independent G S →
    (∑ i ∈ S, l i) = (∑ i ∈ Y, l i) → (∑ i ∈ S, w i) ≤ ∑ i ∈ Y, w i

def flip (Y D : Finset V) := (Y \ D) ∪ (D \ Y)

def signed {T : Type} [Neg T] (Y : Finset V) (w : V → T) (i : V) :=
  if i ∈ Y then -w i else w i

def closed (G : Graph V) (A Y D : Finset V) :=
  D ⊆ A ∧ ∀ i ∈ D, i ∉ Y → ∀ j ∈ Y, G.adj i j → j ∈ D

def market (G : Graph V) (A : Finset V) (w : V → ℤ) (Y : Finset V) : Market V where
  C := closed G A Y
  F D := D ⊆ A ∧ Independent G (flip Y D)
  g := signed Y w

def mid (Y D : Finset V) (i : V) : ℚ :=
  if i ∈ D then 1/2 else if i ∈ Y then 1 else 0

variable [Fintype V]

def budget (w : V → ℤ) := ∑ i, |w i|

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Signed changes of profit and group label -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

theorem flip_twice (Y S : Finset V) : flip Y (flip Y S) = S := by
  ext i
  by_cases h : i ∈ Y <;> simp [flip, h]

theorem flip_gain {T : Type} [AddCommGroup T] (Y D : Finset V) (w : V → T) :
    (∑ i ∈ flip Y D, w i) - (∑ i ∈ Y, w i) = ∑ i ∈ D, signed Y w i := by
  have disj : Disjoint (Y \ D) (D \ Y) :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have left : Y \ D = Y \ (D ∩ Y) := by ext i; simp
  have right : D = (D \ Y) ∪ (D ∩ Y) := by ext i; simp
  have split : (∑ i ∈ D, signed Y w i) =
      (∑ i ∈ D \ Y, w i) - ∑ i ∈ D ∩ Y, w i := by
    conv_lhs => rw [right]
    rw [sum_union, sub_eq_add_neg, ← sum_neg_distrib]
    · exact congrArg₂ (· + ·)
        (sum_congr rfl fun i hi ↦ ite_eq_right (mem_sdiff.mp hi).2)
        (sum_congr rfl fun i hi ↦ ite_eq_left (mem_inter.mp hi).2)
    · exact disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
  rw [split, flip, sum_union disj, left, sum_sdiff_eq_sub inter_subset_right]
  abel

variable {G : Graph V} {A Y U D : Finset V}

theorem flip_subset (hY : Y ⊆ A) (hD : D ⊆ A) : flip Y D ⊆ A :=
  union_subset (sdiff_subset.trans hY) (sdiff_subset.trans hD)

theorem closed.union (h : closed G A Y U) (k : closed G A Y D) : closed G A Y (U ∪ D) := by
  refine ⟨union_subset h.1 k.1, ?_⟩
  intro i hi out j hj e
  exact mem_union.mpr ((mem_union.mp hi).imp
    (fun hU ↦ h.2 i hU out j hj e) (fun hD ↦ k.2 i hD out j hj e))

theorem closed.inter (h : closed G A Y U) (k : closed G A Y D) : closed G A Y (U ∩ D) := by
  refine ⟨inter_subset_left.trans h.1, ?_⟩
  intro i hi out j hj e
  obtain ⟨hU,hD⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨h.2 i hU out j hj e, k.2 i hD out j hj e⟩

theorem closed_of_flip (sub : D ⊆ A) (ind : Independent G (flip Y D)) : closed G A Y D := by
  refine ⟨sub, ?_⟩
  intro i hi out j hj e
  by_contra absent
  exact ind (mem_union_right _ (mem_sdiff.mpr ⟨hi,out⟩))
    (mem_union_left _ (mem_sdiff.mpr ⟨hj,absent⟩)) e

/-- Restriction to a closed subfamily preserves independence.
Old and new vertices cannot conflict by the closure condition. -/
theorem closed.independent (h : closed G A Y U) (sub : U ⊆ D)
    (old : Independent G Y) (new : Independent G (flip Y D)) :
    Independent G (flip Y U) := by
  intro i hi j hj adj
  simp only [flip, mem_union, mem_sdiff] at hi hj
  rcases hi with ⟨iY,iU⟩ | ⟨iU,iY⟩ <;> rcases hj with ⟨jY,jU⟩ | ⟨jU,jY⟩
  · exact old iY jY adj
  · exact iU (h.2 j jU jY i iY (G.sym adj))
  · exact jU (h.2 i iU iY j jY adj)
  · exact new (mem_union_right _ (mem_sdiff.mpr ⟨sub iU,iY⟩))
      (mem_union_right _ (mem_sdiff.mpr ⟨sub jU,jY⟩)) adj

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Moving halfway along a closed flip -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {G : Graph V} {A Y D : Finset V}

/-- An endpoint still at one forces its entire neighborhood to zero. -/
private theorem forced_zero (ind : Independent G Y) (cl : closed G A Y D)
    {i j : V} (old : i ∈ Y) (fixed : i ∉ D) (adj : G.adj i j) : mid Y D j = 0 := by
  have out : j ∉ Y := fun hj ↦ ind old hj adj
  have keep : j ∉ D := fun hj ↦ fixed (cl.2 j hj out i old (G.sym adj))
  simp [mid, keep, out]

private theorem mid_feasible (sub : Y ⊆ A) (ind : Independent G Y) (cl : closed G A Y D) :
    Relax.Feasible G A (mid Y D) := by
  have half (i : V) (h : ¬ (i ∈ Y ∧ i ∉ D)) : mid Y D i ≤ 1/2 := by
    by_cases hi : i ∈ D
    · simp [mid, hi]
    have out : i ∉ Y := fun hY ↦ h ⟨hY, hi⟩
    norm_num [mid, hi, out]
  constructor
  · intro i
    unfold mid
    split_ifs <;> norm_num
  · intro i
    unfold mid
    split_ifs <;> norm_num
  · intro i h
    simp [mid, show i ∉ D from fun hi ↦ h (cl.1 hi), show i ∉ Y from fun hi ↦ h (sub hi)]
  · intro i _ j _ adj
    by_cases hi : i ∈ Y ∧ i ∉ D
    · rw [forced_zero ind cl hi.1 hi.2 adj]
      simp [mid, hi.1, hi.2]
    by_cases hj : j ∈ Y ∧ j ∉ D
    · rw [forced_zero ind cl hj.1 hj.2 (G.sym adj)]
      simp [mid, hj.1, hj.2]
    linarith [half i hi, half j hj]

private theorem cast_sum [Fintype V] (S : Finset V) (w : V → ℤ) :
    ((∑ i ∈ S, w i : ℤ) : ℚ) = ∑ i, if i ∈ S then (w i : ℚ) else 0 := by
  rw [← sum_filter]
  simp

theorem halfway :
    open Matrix in
    ∀ {V : Type} [DecidableEq V] [Fintype V] (G : Graph V) (A : Finset V)
      (w : V → ℤ) (Y D : Finset V), Y ⊆ A → Independent G Y → closed G A Y D →
      Relax.Feasible G A (mid Y D) ∧
      2 * (Relax.profit w (mid Y D) - ((∑ i ∈ Y, w i : ℤ) : ℚ)) =
        ((market G A w Y).gain D : ℚ) := by
  intro V _ _ G A w Y D sub ind cl
  refine ⟨mid_feasible sub ind cl, ?_⟩
  change 2 * (Relax.profit w (mid Y D) - _) = ((∑ i ∈ D, signed Y w i : ℤ) : ℚ)
  rw [Relax.profit, cast_sum, cast_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ D <;> by_cases hy : i ∈ Y <;>
    simp [mid, signed, hi, hy] <;> ring

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Positive transversals inside independent flips -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open GroupOptimization.Positive CongruencySubmodular

variable {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H] [Fintype H]
    {G : Graph V} {A Y D : Finset V} {w : V → ℤ} {l : V → H}

omit [Fintype V] [Fintype H] in
private theorem zero_gain (best : wins G A w l Y) (ind : Independent G (flip Y D))
    {U : Finset V} (sub : U ⊆ D) (cl : closed G A Y U)
    (zero : ∑ i ∈ U, signed Y l i = 0) : (market G A w Y).gain U ≤ 0 := by
  have eq := sub_eq_zero.mp ((flip_gain Y U l).trans zero)
  have bd := best.2.2 _ (flip_subset best.1 cl.1) (cl.independent sub best.2.1 ind) eq
  exact (flip_gain Y U w).symm.trans_le (sub_nonpos.mpr bd)

private theorem gain_le (G : Graph V) (A Y D : Finset V) (w : V → ℤ) :
    (market G A w Y).gain D ≤ budget w := by
  calc
    _ ≤ ∑ i ∈ D, |w i| := by
      refine sum_le_sum fun i _ ↦ ?_
      change signed Y w i ≤ |w i|
      unfold signed
      split
      · exact neg_le_abs _
      · exact le_abs_self _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- On closed subsets of a fixed feasible flip the gain is modular.
The signed labels of a zero-sum subset certify that its flip is an
admissible competitor to the optimum. -/
private theorem hit_closed (best : wins G A w l Y) (ind : Independent G (flip Y D)) :
    ∃ P : Finset V, P.card ≤ 12 * (Fintype.card H - 1) ∧
      ∀ U ⊆ D, closed G A Y U → Disjoint U P → (market G A w Y).gain U ≤ 0 := by
  let L := univ.filter fun U ↦ U ⊆ D ∧ closed G A Y U
  let F := fun U ↦ ((market G A w Y).gain U : ℝ)
  have mem (U) : U ∈ L ↔ U ⊆ D ∧ closed G A Y U := by simp [L]
  have ring : RingFamily L := by
    constructor
    · intro U hu T ht
      obtain ⟨u,cu⟩ := (mem U).mp hu
      obtain ⟨t,ct⟩ := (mem T).mp ht
      exact (mem _).mpr ⟨union_subset u t, cu.union ct⟩
    · intro U hu T ht
      obtain ⟨u,cu⟩ := (mem U).mp hu
      exact (mem _).mpr ⟨inter_subset_left.trans u, cu.inter ((mem T).mp ht).2⟩
  have empty : ∅ ∈ L := (mem _).mpr (by simp [closed])
  have sm : Supermodular L F := by
    intro U T _ _
    simp only [Pi.neg_apply, F, Market.gain, ← neg_add, ← Int.cast_add]
    rw [add_comm (∑ i ∈ U ∩ T, (market G A w Y).g i), sum_union_inter]
  have zero (U) (hu : U ∈ L) (hz : ∑ i ∈ U, signed Y l i = 0) : F U ≤ 0 := by
    obtain ⟨sub,cl⟩ := (mem _).mp hu
    exact Int.cast_nonpos.mpr (zero_gain best ind sub cl hz)
  obtain ⟨P, size, hit⟩ := positiveTransversal V H L F (signed Y l) ring empty sm
    (by simp [F, Market.gain]) zero
  refine ⟨P, size, ?_⟩
  intro U sub cl disj
  by_contra! pos
  obtain ⟨i, hi⟩ := hit U ((mem U).mpr ⟨sub, cl⟩) (Int.cast_pos.mpr pos)
  exact disjoint_left.mp disj (mem_inter.mp hi).1 (mem_inter.mp hi).2

theorem flipRules :
    open Matrix in
    ∀ {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H] [Fintype H]
      (g : ℕ) (G : Graph V) (A : Finset V) (w : V → ℤ) (l : V → H) (Y : Finset V),
      Fintype.card H ≤ g → wins G A w l Y →
      (market G A w Y).Rules (12*g+1) (budget w) := by
  intro V H _ _ _ _ g G A w l Y size best
  refine ⟨?_, fun h k ↦ closed.union h k, fun h k ↦ closed.inter h k,
    fun h ↦ closed_of_flip h.1 h.2, fun _ ↦ gain_le .., ?_⟩
  · simp [market, closed]
  · intro D real
    obtain ⟨P, bound, hit⟩ := hit_closed best real.2
    exact ⟨P, by omega, hit⟩

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A strict price gap forces a shortlist to capture the target -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

def goodPrice {V : Type} [Fintype V] (G : Graph V) (A : Finset V)
    (v : V → ℤ) (Y : Finset V) : Prop :=
  ∃ y, Relax.Feasible G A y ∧
    (3 : ℚ) * (alpha G A v : ℚ) < 2 * Relax.profit v y + ((∑ i ∈ Y, v i : ℤ) : ℚ)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Transporting a price gap to the fractional core -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A Y : Finset V} {v : V → ℤ} {x : V → ℚ}

/-- After cancelling the fixed ones the target beats three times the
best core value minus the total core weight. -/
private theorem core_gap (sub : Y ⊆ A) (ind : Independent G Y) (good : goodPrice G A v Y)
    (opt : Relax.Optimal G A v x) (facts : Relax.CoreFacts G A v x) :
    3 * alpha G (Relax.core x) (Relax.mask v (Relax.core x)) <
      (∑ i ∈ Relax.core x, v i) + ∑ i ∈ Y ∩ Relax.core x, v i := by
  obtain ⟨y, feasible, gap⟩ := good
  have best := opt.best y feasible
  rw [coreAlpha facts, Int.cast_add] at gap
  rw [facts.value] at best
  have upper : ((∑ i ∈ Y, v i : ℤ) : ℚ) ≤
      ((∑ i ∈ Relax.ones x, v i : ℤ) : ℚ) + ((∑ i ∈ Y ∩ Relax.core x, v i : ℤ) : ℚ) := by
    rw [← Int.cast_add]
    exact Int.cast_le.mpr (facts.bound Y sub ind)
  rw [← Int.cast_lt (R := ℚ), Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  linarith

theorem goodCapture :
    ∀ {V : Type} [Fintype V] {m : ℕ} (G : Graph V) (A : Finset V)
      (v : V → ℤ) (Y : Finset V), Y ⊆ A → Independent G Y → goodPrice G A v Y →
      ∀ x, Relax.Optimal G A v x → Relax.CoreFacts G A v x →
      ∀ a : Fin m → Cut V, Shortlist G (Relax.core x) (Relax.mask v (Relax.core x)) a →
        ∃ j, (a j).ready ∧ (a j).chosen = Y ∩ (a j).block := by
  intro V _ m G A v Y sub ind good x opt facts a spec
  let T := Relax.core x
  let w := Relax.mask v T
  have gap : 3 * alpha G T w < (∑ i ∈ T, w i) + ∑ i ∈ Y, w i := by
    have sum (S : Finset V) : ∑ i ∈ S, w i = ∑ i ∈ S ∩ T, v i := by
      simp only [w, Relax.mask, ← sum_filter, filter_mem_eq_inter]
    rw [sum T, inter_self, sum Y]
    exact core_gap sub ind good opt facts
  have strict (S : Finset V) (hs : S ⊆ T) (stable : Independent G S) :
      deficit w T Y < 3 * deficit w T S := by
    have bound : (∑ i ∈ S, w i) ≤ alpha G T w := le_alpha hs stable
    unfold deficit
    omega
  have ready : ∃ j, (a j).ready := by
    by_contra none
    obtain ⟨S, hs, stable, zero⟩ := spec.empty none
    have lt := strict S hs stable
    rw [zero, mul_zero] at lt
    exact lt.not_ge (spec.upper Y ind)
  exact spec.covers ready Y ind (fun S hs stable ↦ (strict S hs stable).le)

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Integral witnesses to a strict gap at the halfway point -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} [DecidableEq V]

/-- Three times membership in Y off the flipped set, and one
plus membership on the flipped set. -/
def coeff (Y U : Finset V) (i : V) : ℤ :=
  if i ∈ U then (if i ∈ Y then 2 else 1) else if i ∈ Y then 3 else 0

def priced (P : Finset V) (W : ℤ) (p : V → ℤ) : Prop :=
  (∀ i, i ∉ P → p i = 0) ∧ ∀ i, |p i| ≤ 2*W

variable [Fintype V]

def beats (G : Graph V) (A Y U : Finset V) (v : V → ℤ) : Prop :=
  ∀ S ⊆ A, Independent G S → 3 * (∑ i ∈ S, v i) < ∑ i, coeff Y U i * v i

def alternatives (G : Graph V) (A : Finset V) (w : V → ℤ) (Y : Finset V) (K : ℕ) : Prop :=
  ∃ P ⊆ A, P.card ≤ K ∧
    ((∀ S ⊆ A, Independent G S → S ∩ P = Y ∩ P → (∑ i ∈ S, w i) ≤ ∑ i ∈ Y, w i) ∨
      ∃ U p, closed G A Y U ∧ priced P (budget w) p ∧ beats G A Y U (w+p))

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # An integral comparison gives a strict fractional price gap -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V]

private theorem extend_sum (S : Finset V) (v : V → ℤ) :
    ∑ i ∈ S, v i = ∑ i, if i ∈ S then v i else 0 := by
  rw [← sum_filter]
  simp

/-- The coefficient vector gives three copies of the old set plus
the signed increment on the closed set. -/
theorem coeff_sum (G : Graph V) (A Y U : Finset V) (v : V → ℤ) :
    ∑ i, coeff Y U i * v i = 3 * (∑ i ∈ Y, v i) + (market G A v Y).gain U := by
  rw [Market.gain, extend_sum Y, extend_sum U, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hu : i ∈ U <;> by_cases hy : i ∈ Y <;>
    simp [coeff, market, signed, hu, hy]
  ring

theorem priceGap :
    open Matrix in
    ∀ {V : Type} [DecidableEq V] [Fintype V] (G : Graph V) (A Y U : Finset V) (v : V → ℤ),
      Y ⊆ A → Independent G Y → closed G A Y U → beats G A Y U v → goodPrice G A v Y := by
  intro V _ _ G A Y U v sub ind cl better
  obtain ⟨feasible, eq⟩ := halfway G A v Y U sub ind cl
  obtain ⟨S, ss, si, optimum⟩ := attained G A v
  refine ⟨mid Y U, feasible, ?_⟩
  have strict := better S ss si
  rw [optimum, coeff_sum G A] at strict
  have cast : (3 : ℚ) * (alpha G A v : ℚ) <
      3 * ((∑ i ∈ Y, v i : ℤ) : ℚ) + ((market G A v Y).gain U : ℚ) := by
    exact_mod_cast strict
  linarith

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Choosing prices by one linear program per membership guess -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Bid

abbrev Col (V : Type) := V ⊕ Unit
abbrev Row (V : Type) (m : ℕ) := V ⊕ V ⊕ Fin m
abbrev Solution (V : Type) (m : ℕ) := FiniteLP.Witness (Row V m) (Col V)

variable {V : Type} [DecidableEq V] {m : ℕ}

def entries (S : Fin m → Finset V) : Row V m → Col V → ℤ
  | .inl i, .inl k => if i = k then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl i), .inl k => if i = k then -1 else 0
  | .inr (.inl _), .inr _ => 0
  | .inr (.inr j), .inl k => if k ∈ S j then 1 else 0
  | .inr (.inr _), .inr _ => -1

def width (P : Finset V) (W : ℤ) (i : V) := if i ∈ P then 2*W else 0

/-- Maximize the guessed linear gain minus three times an upper bound on
ordinary stable-set profit. The final column holds this upper bound. -/
def model (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ)
    (S : Fin m → Finset V) : FiniteLP.Problem (Row V m) (Col V) where
  A := Matrix.of (entries S)
  b := Sum.elim (width P W) (Sum.elim (width P W) (fun j ↦ -(∑ i ∈ S j, w i)))
  c := Sum.elim c (fun _ ↦ -3)

def shift (Z : Solution V m) (i : V) := Z.x (.inl i)

def height (Z : Solution V m) := Z.x (.inr ())

def adjust (w : V → ℤ) (Z : Solution V m) : V → ℤ := (Z.p : ℤ) • w + shift Z

variable [Fintype V]

structure Bound (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ)
    (S : Fin m → Finset V) (Z : Solution V m) : Prop where
  pos : 0 < Z.p
  off : ∀ i, i ∉ P → shift Z i = 0
  above : ∀ j, (∑ i ∈ S j, adjust w Z i) ≤ height Z
  best : ∀ p : V → ℤ, priced P W p → ∀ k : ℤ, (∀ j, (∑ i ∈ S j, (w+p) i) ≤ k) →
    (Z.p : ℤ) * ((∑ i, c i * p i) - 3*k) ≤ (∑ i, c i * shift Z i) - 3*height Z

end Bid

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Feasibility and boundedness of the price program -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset Matrix
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    {w c : V → ℤ} {W : ℤ} {P : Finset V} {S : Fin m → Finset V}

private theorem upperQ (x : Col V → ℚ) (i : V) :
    ((model w W P c S).A.map (Int.castRingHom ℚ) *ᵥ x) (.inl i) = x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, apply_ite]

private theorem lowerQ (x : Col V → ℚ) (i : V) :
    ((model w W P c S).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inl i)) = -x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, apply_ite]

private theorem heightQ (x : Col V → ℚ) (j : Fin m) :
    ((model w W P c S).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inr j)) =
      (∑ i ∈ S j, x (.inl i)) - x (.inr ()) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, apply_ite,
    sub_eq_add_neg]

theorem priceProgram :
    ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
      (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ) (S : Fin m → Finset V),
      0 ≤ W → 0 < m → (model w W P c S).Ok ∧ (model w W P c S).Small 1 := by
  intro V _ _ m w W P c S nn pos
  have widths (i : V) : 0 ≤ (width P W i : ℚ) := by
    unfold width
    split <;> simp [nn]
  let vals := univ.image (fun j ↦ ∑ i ∈ S j, w i)
  have ne : vals.Nonempty := ⟨_, mem_image.mpr ⟨⟨0, pos⟩, mem_univ _, rfl⟩⟩
  let x : Col V → ℚ := Sum.elim 0 (fun _ ↦ vals.max' ne)
  refine ⟨⟨⟨x, ?_⟩, ?_⟩, ?_⟩
  · rintro (i | i | j)
    · rw [upperQ]
      exact widths i
    · rw [lowerQ]
      simpa only [model, x, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero] using widths i
    · rw [heightQ]
      have le : (∑ i ∈ S j, w i) ≤ vals.max' ne :=
        le_max' vals _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      simpa [model, x] using (Int.cast_le (R := ℚ)).mpr le
  · intro d hd
    have zero (i : V) : d (.inl i) = 0 := by
      have up := hd (.inl i)
      have lo := hd (.inr (.inl i))
      rw [upperQ, Pi.zero_apply] at up
      rw [lowerQ, Pi.zero_apply] at lo
      exact le_antisymm up (neg_nonpos.mp lo)
    have last := hd (.inr (.inr ⟨0, pos⟩))
    rw [heightQ, Pi.zero_apply] at last
    simp only [zero, sum_const_zero, zero_sub, neg_nonpos] at last
    simp [model, dotProduct, Fintype.sum_sum_type, zero]
    linarith
  · rintro (i | i | j) (k | k) <;> simp only [model, of_apply, entries] <;>
      first | decide | split <;> decide

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

/-! # Comparing to an integral candidate at the two certificate scales -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset Matrix

theorem probe {I J : Type} [Fintype I] [Fintype J] {L : FiniteLP.Problem I J}
    {Z : FiniteLP.Witness I J} (cert : L.Cert Z) (x : J → ℤ) (ok : L.A *ᵥ x ≤ L.b) :
    (Z.p : ℤ) * (L.c ⬝ᵥ x) ≤ L.c ⬝ᵥ Z.x := by
  have dual : (Z.q : ℤ) * (L.c ⬝ᵥ x) ≤ L.b ⬝ᵥ Z.y := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← cert.dual, mulVec_transpose,
      ← dotProduct_mulVec, dotProduct_comm L.b Z.y]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ok i) (cert.nonneg i)
  have qpos : 0 < (Z.q : ℤ) := by exact_mod_cast cert.denom
  apply le_of_mul_le_mul_left _ qpos
  rw [mul_left_comm, cert.tight]
  exact mul_le_mul_of_nonneg_left dual (Int.natCast_nonneg _)

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

/-! # Decoding the bid certificate into integral prices and a profit bound -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset Matrix
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    {w c : V → ℤ} {W : ℤ} {P : Finset V} {S : Fin m → Finset V}

private theorem upper (x : Col V → ℤ) (i : V) :
    ((model w W P c S).A *ᵥ x) (.inl i) = x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, ite_mul]

private theorem lower (x : Col V → ℤ) (i : V) :
    ((model w W P c S).A *ᵥ x) (.inr (.inl i)) = -x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, ite_mul]

private theorem cap (x : Col V → ℤ) (j : Fin m) :
    ((model w W P c S).A *ᵥ x) (.inr (.inr j)) =
      (∑ i ∈ S j, x (.inl i)) - x (.inr ()) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, ite_mul, sub_eq_add_neg]

private theorem candidate {p : V → ℤ} (price : priced P W p) {k : ℤ}
    (bound : ∀ j, (∑ i ∈ S j, (w+p) i) ≤ k) :
    (model w W P c S).A *ᵥ Sum.elim p (fun _ ↦ k) ≤ (model w W P c S).b := by
  have limits (i) : |p i| ≤ width P W i := by
    by_cases mem : i ∈ P
    · simpa only [width, ite_eq_left mem] using price.2 i
    simp [width, mem, price.1 i mem]
  rintro (i | i | j)
  · rw [upper]
    exact (le_abs_self _).trans (limits i)
  · rw [lower]
    exact (neg_le_abs _).trans (limits i)
  · rw [cap]
    have h := bound j
    simp only [Pi.add_apply, sum_add_distrib] at h
    change (∑ i ∈ S j, p i) - k ≤ -(∑ i ∈ S j, w i)
    omega

theorem priceBound :
    ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
      (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ) (S : Fin m → Finset V)
      (Z : Solution V m), (model w W P c S).Cert Z → Bound w W P c S Z := by
  intro V _ _ m w W P c S Z cert
  refine ⟨cert.pos, ?_, ?_, ?_⟩
  · intro i off
    have up := cert.primal (.inl i)
    have lo := cert.primal (.inr (.inl i))
    rw [upper] at up
    rw [lower] at lo
    simp [model, width, off] at up lo
    exact le_antisymm up lo
  · intro j
    have h := cert.primal (.inr (.inr j))
    rw [cap] at h
    simp only [model, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_neg] at h
    simp only [adjust, shift, height, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum]
    omega
  · intro p price k bound
    have best := probe cert _ (candidate price bound)
    simpa [model, dotProduct, Fintype.sum_sum_type, shift, height, sub_eq_add_neg] using best

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

/-! # Stable sets with prescribed membership on a set of vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

/-- The answer is always feasible. When the pattern is impossible
there are no competing sets and the empty set is an allowed answer. -/
def pinned {V : Type} (G : Graph V) (A : Finset V) (w : V → ℤ) (P T S : Finset V) : Prop :=
  S ⊆ A ∧ Independent G S ∧ ∀ Y ⊆ A, Independent G Y → Y ∩ P = T →
    (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Improving the guessed price objective without knowing the optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Bid

variable {V : Type} [DecidableEq V] {m : ℕ}

/-- There is no need to predict which patterns can be completed.
Repeated entries and fallback independent sets are allowed. -/
structure Covers (G : Graph V) (A : Finset V) (w : V → ℤ) (P : Finset V)
    (S : Fin m → Finset V) : Prop where
  valid : ∀ j, S j ⊆ A ∧ Independent G (S j)
  dominates : ∀ Y ⊆ A, Independent G Y → ∃ j, S j ∩ P = Y ∩ P ∧
    (∑ i ∈ Y, w i) ≤ ∑ i ∈ S j, w i

end Bid

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # An epigraph bound on the representatives controls every independent set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {A P U Y : Finset V}
    {w p c : V → ℤ} {m : ℕ} {S : Fin m → Finset V} {Z : Solution V m}

variable {W : ℤ}

omit [Fintype V] in
theorem along (off : ∀ i, i ∉ P → p i = 0)
    {B D : Finset V} (eq : B ∩ P = D ∩ P) : (∑ i ∈ B, p i) = ∑ i ∈ D, p i := by
  have restrict (C : Finset V) : ∑ i ∈ C ∩ P, p i = ∑ i ∈ C, p i := by
    refine sum_subset inter_subset_left ?_
    intro i hi no
    exact off i fun h ↦ no (mem_inter.mpr ⟨hi,h⟩)
  rw [← restrict B,eq,restrict]

theorem Covers.above (rep : Covers G A w P S) (bound : Bound w W P c S Z)
    (sub : Y ⊆ A) (ind : Independent G Y) : (∑ i ∈ Y, adjust w Z i) ≤ height Z := by
  obtain ⟨j,matchP,low⟩ := rep.dominates Y sub ind
  apply le_trans _ (bound.above j)
  simp only [adjust, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  rw [along bound.off matchP]
  exact add_le_add (mul_le_mul_of_nonneg_left low (Int.natCast_nonneg _)) le_rfl

omit [DecidableEq V] in
theorem rate_eq {d : V → ℤ} (matchP : ∀ i ∈ P, c i = d i)
    (off : ∀ i, i ∉ P → p i = 0) : (∑ i, c i*p i) = ∑ i, d i*p i := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ P
  · rw [matchP i h]
  rw [off i h,mul_zero,mul_zero]

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

end

/-! # One LP call preserves a strict gap at the guessed coordinates

The unknown target and the halfway point witness the objective outside
the guessed set. Their contributions there are constant as prices change.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {A P U Y : Finset V}
    {w p c : V → ℤ} {m : ℕ} {S : Fin m → Finset V} {Z : Solution V m}

omit [DecidableEq V] in
private theorem expand (w c : V → ℤ) (Z : Solution V m) :
    (∑ i, c i * adjust w Z i) = (Z.p:ℤ) * (∑ i, c i*w i) + ∑ i, c i * shift Z i := by
  simp only [adjust, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    mul_sum, mul_left_comm (Z.p : ℤ)]

theorem improve :
    open Matrix in
    ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
      (G : Graph V) (A P Y U : Finset V) (w p c : V → ℤ) (S : Fin m → Finset V),
      Covers G A w P S → priced P (budget w) p → beats G A Y U (w+p) →
      (∀ i ∈ P, c i = coeff Y U i) →
      ∀ Z, Bound w (budget w) P c S Z → beats G A Y U (adjust w Z) := by
  intro V _ _ m G A P Y U w p c S rep box gap agree Z bound
  let k := alpha G A (w+p)
  have h (j) : (∑ i ∈ S j, (w+p) i) ≤ k := le_alpha (rep.valid j).1 (rep.valid j).2
  have opt := bound.best p box k h
  rw [rate_eq agree box.1,rate_eq agree bound.off] at opt
  have strict : 3*k < (∑ i, coeff Y U i * w i) + ∑ i, coeff Y U i * p i := by
    obtain ⟨T,sub,ind,eq⟩ := attained G A (w+p)
    have step := gap T sub ind
    rw [eq] at step
    simpa only [Pi.add_apply,mul_add,sum_add_distrib] using step
  have gain := mul_lt_mul_of_pos_left strict (show 0 < (Z.p : ℤ) by exact_mod_cast bound.pos)
  intro T sub ind
  rw [expand]
  linarith only [rep.above bound sub ind,opt,gain]

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

end

/-! # Enumerating ordinary candidates and adjusted profits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP

structure Proposal (V : Type) where
  set : Finset V
  price : V → ℤ

variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}

def Proposal.encode (L : Numbering V) (a : Proposal V) :=
  Value.pair (L.bits a.set) (L.weights a.price)

def catalogue (L : Numbering V) (a : Fin m → Proposal V) :=
  Value.vec m fun j ↦ (a j).encode L

structure Deal (G : Graph V) (A : Finset V) (w : V → ℤ) (P Y₀ U₀ : Finset V)
    (a : Proposal V) : Prop where
  fixed : pinned G A w P (Y₀ ∩ P) a.set
  respects : Independent G (Y₀ ∩ P) → a.set ∩ P = Y₀ ∩ P
  price : ∀ Y U, Y ∩ P = Y₀ ∩ P → U ∩ P = U₀ ∩ P →
    ∀ p, priced P (budget w) p → beats G A Y U (w+p) → beats G A Y U a.price

def Deck (K : ℕ) (G : Graph V) (A : Finset V) (w : V → ℤ) (a : Fin m → Proposal V) :=
  ∀ P ⊆ A, P.card ≤ K → ∀ Y U : Finset V, Y.card ≤ K → U.card ≤ K →
    ∃ i, Deal G A w P Y U (a i)

def Finds (g : ℕ) {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ)
    (a : Fin m → Proposal (Fin n)) :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (l : Fin n → H) (Y : Finset (Fin n)),
    Fintype.card H ≤ g → wins G A (tilt w) l Y →
      ∃ j, (a j).set = Y ∨ goodPrice G A (a j).price Y

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # The labelled stable-set pricing interface -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

structure Reply (V : Type) where
  ok : Prop
  chosen : Finset V

variable {V : Type} {m n : ℕ}

def Reply.encode (L : Numbering V) (a : Reply V) :=
  Value.pair (.bit (decide a.ok)) (L.bits a.chosen)

def failure (V : Type) : Reply V := ⟨False,∅⟩

def Above (w : V → ℤ) (a b : Reply V) :=
  b.ok → a.ok ∧ (∑ i ∈ b.chosen, w i) ≤ ∑ i ∈ a.chosen, w i

def First (w : V → ℤ) (v : Fin m → Reply V) (a : Reply V) :=
  (a.ok → ∃ j, v j = a) ∧ ∀ j, Above w a (v j)

def answers (L : Numbering V) (v : Fin m → Reply V) :=
  Value.vec m fun j ↦ (v j).encode L

namespace Labelled

variable (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)

def accepts (Y : Finset (Fin n)) := Y ⊆ A ∧ Independent G Y ∧ (∑ i ∈ Y, L.γ i) = L.r

def valid (a : Reply (Fin n)) := a.ok → accepts G A L a.chosen

def succeeds (w : Fin n → ℤ) (a : Reply (Fin n)) (Y : Finset (Fin n)) :=
  a.ok ∧ (∑ i ∈ Y, w i) ≤ ∑ i ∈ a.chosen, w i

def optimal (w : Fin n → ℤ) (a : Reply (Fin n)) :=
  valid G A L a ∧ ∀ Y, accepts G A L Y → succeeds w a Y

def request (w : Fin n → ℤ) := Value.pair (input G A w) L.input

def less (P : Finset (Fin n)) : Labelling.{0} n := { L with r := L.r - ∑ i ∈ P, L.γ i }

def extend (P : Finset (Fin n)) (a : Reply (Fin n)) : Reply (Fin n) :=
  ⟨a.ok,P ∪ a.chosen⟩

def At (g r : ℕ) :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)
      (w : Fin n → ℤ), L.m ≤ g → Pack G A r →
      let x := request G A L w
      Runs q d e (Gain.cost x) x fun out ↦
        ∃ a, optimal G A L w a ∧ out = a.encode (Numbering.fin n)

end Labelled

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Binary signed constraints and their packing promise -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Clause

open GroupSFM GroupSFM.Machine GroupConstrainedIP

/-- The two truth values at a variable. -/
abbrev Literal (V : Type) := V × Bool

structure System (V : Type) where
  allowed : Literal V → Prop
  ban : Literal V → Literal V → Prop
  symm : ∀ {x y}, ban x y → ban y x
  diff : ∀ {x y}, ban x y → x.1 ≠ y.1

variable {V : Type} (C : System V)

def Fits (b : V → Bool) :=
  (∀ i, C.allowed (i,b i)) ∧ ∀ i j, ¬ C.ban (i,b i) (j,b j)

def Balanced (B : Finset V) :=
  ∃ c : V → Bool, ∀ x y : Literal V, x.1 ∈ B → y.1 ∈ B → C.ban x y →
    (c x.1 == x.2) ≠ (c y.1 == y.2)

def Packing (r : ℕ) : Prop :=
  ∀ {m : ℕ} (B : Fin m → Finset V), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i, ¬ Balanced C (B i)) → m ≤ r

abbrev Point (V : Type) := V ⊕ (V × Literal V)

def ref (x y : Literal V) : Point V :=
  if x.2 then .inl x.1 else .inr (x.1,y)

def link : Point V → Point V → Prop
  | .inl i, .inr (j,_) => i = j
  | .inr (j,_), .inl i => i = j
  | _, _ => False

def adjacent (u v : Point V) :=
  link u v ∨ ∃ x y, C.ban x y ∧ u = ref x y ∧ v = ref y x

def graph : Graph (Point V) where
  adj := adjacent C
  sym := by
    rintro u v (h|⟨x,y,ban,rfl,rfl⟩)
    · left
      cases u <;> cases v <;> exact h
    exact .inr ⟨y,x,C.symm ban,rfl,rfl⟩

def literal : Point V → Literal V
  | .inl i => (i,true)
  | .inr (i,_) => (i,false)

variable [Fintype V]

def active : Finset (Point V) := univ.filter fun u ↦ C.allowed (literal u)

def select (b : V → Bool) : Finset (Point V) :=
  univ.filter fun u ↦ b (literal u).1 = (literal u).2

def read (S : Finset (Point V)) (i : V) := decide (Sum.inl i ∈ S)

def Complete (S : Finset (Point V)) :=
  ∀ i y, Sum.inl i ∈ S ∨ Sum.inr (i,y) ∈ S

end Clause

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Bounded signed inequalities and outward half bounds -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

variable {V : Type} {H : Type}

def act [Neg H] (s : Bool) (x : H) := if s then x else -x

def atLit [Neg H] (x : V → H) (i : Literal V) := act i.2 (x i.1)

structure System (V : Type) where
  k : ℕ
  upper : Literal V → ℤ
  bound : Literal V → Literal V → ℤ
  box : ∀ i, upper i ≤ k
  symm : ∀ i j, bound i j = bound j i

variable (C : System V)

def edge (i j : Literal V) := i.1 ≠ j.1 ∧ C.bound i j < 2 * (C.k : ℤ)

def signs : Clause.System V :=
  ⟨fun _ ↦ True,edge C,fun {i j} h ↦ ⟨h.1.symm,(C.symm i j) ▸ h.2⟩,fun h ↦ h.1⟩

def holds (x : V → ℤ) :=
  (∀ i, atLit x i ≤ C.upper i) ∧
  ∀ i j, edge C i j → atLit x i + atLit x j ≤ C.bound i j

/-- All original pair bounds are integral. Auxiliary unary bounds are doubled. -/
def region (d : Clause.Literal V → ℤ) (x : V → ℚ) :=
  (∀ i, atLit x i ≤ (C.upper i : ℚ)) ∧
  (∀ i j, edge C i j → atLit x i + atLit x j ≤ (C.bound i j : ℚ)) ∧
  ∀ i, 2 * atLit x i ≤ (d i : ℚ)

def limits (x : V → ℤ) (T : Finset (Literal V)) (i : Literal V) :=
  if i ∈ T then 2 * atLit x i + 1 else 2 * (C.k : ℤ)

def profit [Fintype V] (w : V → ℤ) (x : V → ℚ) :=
  ∑ i, (w i : ℚ) * x i

def best [Fintype V] (d : Literal V → ℤ) (w : V → ℤ) (z : V → ℚ) :=
  region C d z ∧ ∀ y, region C d y → profit w y ≤ profit w z

def lifted (x : V → ℤ) (i : V) : ℚ := x i

def grid (x : V → ℤ) (i : V) : ℚ := (x i : ℚ) / 2

def tag [Fintype V] [AddCommGroup H] (l : V → H) (x : V → ℤ) : H :=
  ∑ i, x i • l i

def wins [Fintype V] [AddCommGroup H] (w : V → ℤ) (l : V → H) (x : V → ℤ) :=
  holds C x ∧ ∀ y, holds C y → tag l y = tag l x → w ⬝ᵥ y ≤ w ⬝ᵥ x

end Box

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Encoding full signed bits by rewards for complementary choices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Clause

variable {V : Type} [Fintype V] {H : Type} [AddCommGroup H]

def extra (w : V → ℤ) := budget w + 1

def reward (w : V → ℤ) : Point V → ℤ
  | .inl i => w i + (Fintype.card (Literal V) : ℤ) * extra w
  | .inr _ => extra w

def label (l : V → H) : Point V → H
  | .inl i => l i
  | .inr _ => 0

def value (w : V → H) (b : V → Bool) := ∑ i, if b i then w i else 0

end Clause

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Assignments and complete independent selections -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {S : Finset (Point V)}

private theorem chosen (b : V → Bool) (x : Point V) :
    x ∈ select b ↔ b (literal x).1 = (literal x).2 := by simp [select]

theorem read_select (b : V → Bool) : read (select b) = b := by
  funext i
  simp [read, chosen, literal]

def Exclusive (S : Finset (Point V)) : Prop :=
  ∀ i, Sum.inl i ∈ S → ∀ y, Sum.inr (i,y) ∉ S

omit [Fintype V] in
theorem exclusive {C : System V} (ind : Independent (graph C) S) : Exclusive S :=
  fun _ hi _ hy ↦ ind hi hy (.inl rfl)

theorem exclusive_select (b : V → Bool) : Exclusive (select b) := by
  intro i hi y
  simp only [chosen, literal] at hi ⊢
  simp [hi]

theorem complete_select (b : V → Bool) : Complete (select b) := by
  intro i y
  cases h : b i <;> simp [chosen, literal, h]

theorem Exclusive.recover (single : Exclusive S) (full : Complete S) : S = select (read S) := by
  ext u
  rcases u with i | ⟨i,y⟩
  · rw [chosen]
    change Sum.inl i ∈ S ↔ read S i = true
    simp [read]
  rw [chosen]
  change Sum.inr (i,y) ∈ S ↔ read S i = false
  simp only [read, decide_eq_false_iff_not]
  exact ⟨fun hy hi ↦ single i hi y hy, fun hi ↦ (full i y).resolve_left hi⟩

omit [Fintype V] in
private theorem lit_ref (x y : Literal V) : literal (ref x y) = x := by
  rcases x with ⟨i, b⟩
  cases b <;> rfl

private theorem mem_ref (b : V → Bool) (x y : Literal V) :
    ref x y ∈ select b ↔ b x.1 = x.2 := by
  simp [select, lit_ref]

theorem equivalence :
    open Matrix in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {V : Type} [Fintype V] (C : System V) (b : V → Bool),
      Fits C b ↔ select b ⊆ active C ∧ Independent (graph C) (select b) := by
  intro V _ C b
  constructor
  · rintro ⟨ok, valid⟩
    constructor
    · intro u hu
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have eq := (mem_filter.mp hu).2
      simpa only [eq, Prod.mk.eta] using ok (literal u).1
    intro u hu v hv edge
    rcases edge with link | ⟨x,y,ban,rfl,rfl⟩
    · rcases u with i | ⟨i,x⟩ <;> rcases v with j | ⟨j,y⟩
      · exact link
      · change i = j at link
        subst j
        exact exclusive_select b i hu y hv
      · change j = i at link
        subst i
        exact exclusive_select b j hv x hu
      exact link
    apply valid x.1 y.1
    rwa [(mem_ref b x y).mp hu, (mem_ref b y x).mp hv, Prod.mk.eta, Prod.mk.eta]
  rintro ⟨allowed, ind⟩
  have mem (i j : V) : ref (i,b i) (j,b j) ∈ select b := (mem_ref _ _ _).mpr rfl
  constructor
  · intro i
    have ok := (mem_filter.mp (allowed (mem i i))).2
    rwa [lit_ref] at ok
  intro i j bad
  exact ind (mem i j) (mem j i) (.inr ⟨_, _, bad, rfl, rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # One reward per covered pair of complementary choices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset
open scoped Classical

variable {V H : Type} [Fintype V] [AddCommGroup H] {S : Finset (Point V)}

private theorem split_sum (S : Finset (Point V)) (f : Point V → H) :
    (∑ x ∈ S, f x) = ∑ x, if x ∈ S then f x else 0 := by simp

theorem label_sum (l : V → H) (S : Finset (Point V)) :
    (∑ x ∈ S, label l x) = value l (read S) := by
  rw [split_sum, Fintype.sum_sum_type]
  simp [label, value, read]

def covered (S : Finset (Point V)) : Finset (V × Literal V) :=
  univ.filter fun e ↦ Sum.inl e.1 ∈ S ∨ Sum.inr e ∈ S

theorem covered_all : covered S = univ ↔ Complete S := by
  constructor
  · intro h i y
    exact (mem_filter.mp (show (i,y) ∈ covered S by rw [h]; exact mem_univ _)).2
  intro full
  exact eq_univ_of_forall fun e ↦ mem_filter.mpr ⟨mem_univ _, full e.1 e.2⟩

theorem reward_sum (w : V → ℤ) (single : Exclusive S) :
    (∑ x ∈ S, reward w x) = value w (read S) + ((covered S).card : ℤ) * extra w := by
  have count : ((covered S).card : ℤ) * extra w = ∑ _e ∈ covered S, extra w := by simp
  rw [count, covered, sum_filter, Fintype.sum_prod_type, value, ← sum_add_distrib]
  rw [split_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : Sum.inl i ∈ S
  · simp [reward, read, hi, single i hi]
  simp [reward, read, hi]

theorem value_diff (w : V → ℤ) (b c : V → Bool) : value w b - value w c ≤ budget w := by
  rw [value, value, ← sum_sub_distrib, budget]
  refine sum_le_sum fun i _ ↦ ?_
  cases b i <;> cases c i <;> simp [le_abs_self, neg_le_abs, abs_nonneg]

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

end

/-! # Recovering complete assignments from the bonus objective -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset
open scoped Classical

theorem bonus :
    open Matrix in
    ∀ {V H : Type} [Fintype V] [AddCommGroup H] (C : System V) (w : V → ℤ) (l : V → H)
      (S : Finset (Point V)), Independent (graph C) S →
      (∑ x ∈ S, label l x) = value l (read S) ∧
      (Complete S → S = select (read S)) ∧
      (∀ b, (∑ x ∈ select b, reward w x) ≤ (∑ x ∈ S, reward w x) →
        Complete S ∧ value w b ≤ value w (read S)) := by
  intro V H _ _ C w l S ind
  have single := exclusive ind
  refine ⟨label_sum _ _, single.recover, ?_⟩
  intro b le
  rw [reward_sum w (exclusive_select b), read_select, covered_all.mpr (complete_select b),
    reward_sum w single] at le
  have full : Complete S := by
    by_contra miss
    have strict : (covered S).card < (univ : Finset (V × Literal V)).card :=
      card_lt_card ⟨subset_univ _, fun sub ↦
        miss (covered_all.mp (Subset.antisymm (subset_univ _) sub))⟩
    have count : ((covered S).card : ℤ) + 1 ≤ ((univ : Finset (V × Literal V)).card : ℤ) :=
      by omega
    have nn : 0 ≤ budget w := sum_nonneg fun _ _ ↦ abs_nonneg _
    have step := mul_le_mul_of_nonneg_right count (show 0 ≤ extra w by unfold extra; omega)
    rw [add_mul, one_mul] at step
    have bd := value_diff w (read S) b
    unfold extra at step le
    omega
  rw [covered_all.mpr full] at le
  exact ⟨full, by omega⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # Feasible directions and uniqueness on the half-grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

variable {V : Type}

def tangent (C : System V) (d : Literal V → ℤ) (z v : V → ℚ) :=
  (∀ i, atLit z i = (C.upper i : ℚ) → atLit v i ≤ 0) ∧
  (∀ i j, edge C i j → atLit z i + atLit z j = (C.bound i j : ℚ) →
    atLit v i + atLit v j ≤ 0) ∧
  ∀ i, 2 * atLit z i = (d i : ℚ) → atLit v i ≤ 0

end Box

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Data for the reduction of signed binary constraints to labelled stable sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Clause

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {V : Type}

def System.relation (C : System V) : Graph (Literal V) :=
  ⟨C.ban,fun _ _ h ↦ C.symm h⟩

def allowed (C : System V) [Fintype V] : Finset (Literal V) :=
  univ.filter C.allowed

def points (n : ℕ) :=
  let L := Numbering.fin n
  L.sum (L.prod L.node)

variable {n : ℕ}

def input (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) :=
  let R := (Numbering.fin n).node
  Value.pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (R.bits (allowed C)) (R.graph C.relation)) (.pair (.integerVector w) L.input))

def labels (L : Labelling.{0} n) : Labelling.{0} (points n).n where
  m := L.m
  G := L.G
  add := L.add
  e := L.e
  γ i := label L.γ ((points n).e i)
  r := L.r

def prices (w : Fin n → ℤ) (i : Fin (points n).n) :=
  reward w ((points n).e i)

def feasible (C : System (Fin n)) (L : Labelling.{0} n) (b : Fin n → Bool) :=
  Fits C b ∧ value L.γ b = L.r

def answer (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n)
    (a : Reply (Fin n)) :=
  let b := fun i ↦ decide (i ∈ a.chosen)
  (a.ok → feasible C L b) ∧
    ∀ d, feasible C L d → a.ok ∧ value w d ≤ value w b

end Clause

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Oriented half steps and their active pair constraints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

/-- At a changed position, the indicated sign sees the outward step as positive. -/
structure Step (V : Type) where
  D : Finset V
  dir : V → Bool

variable {V : Type} {H : Type} (s : Step V)

def Step.pos (i : V) : Literal V := (i,s.dir i)
def Step.neg (i : V) : Literal V := (i,!s.dir i)

def Step.offset (S : Finset V) (i : V) : ℤ :=
  if i ∈ S then act (s.dir i) 1 else 0

def Step.orient [Neg H] (w : V → H) (i : V) := act (s.dir i) (w i)

def Step.close (x t : V → ℤ) :=
  ∀ i, t i = 2 * x i + (if i ∈ s.D then act (s.dir i) 1 else 0)

def tight (C : System V) (z : V → ℚ) (i j : Literal V) :=
  edge C i j ∧ atLit z i + atLit z j = (C.bound i j : ℚ)

def Step.rules (C : System V) (z : V → ℚ) : Motion.Rules V where
  changed := s.D
  arrow i j := i ∈ s.D ∧ j ∈ s.D ∧ tight C z (s.pos i) (s.neg j)
  conflict i j := i ∈ s.D ∧ j ∈ s.D ∧ tight C z (s.pos i) (s.pos j)
  symm := by
    rintro i j ⟨hi,hj,h,e⟩
    exact ⟨hj,hi,(signs C).symm h,by rw [add_comm,C.symm]; exact e⟩
  ends := by
    rintro i j (⟨hi,hj,_⟩|⟨hi,hj,_⟩) <;> exact ⟨hi,hj⟩

def Step.still (v : V → ℚ) (i : V) := if i ∈ s.D then 0 else v i
def Step.moving (v : V → ℚ) (i : V) := if i ∈ s.D then s.orient v i else 0

def Step.pins (T : Finset V) := T.image s.pos

def allLimits (x : V → ℤ) (i : Literal V) := 2 * atLit x i + 1

end Box

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Rounding candidates with signed pair bounds -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

variable {V : Type} (C : System V) (t : V → ℤ)

def floor (i : V) := t i / 2

def option (i : Literal V) : ℤ := floor t i.1 + if i.2 then 1 else 0

def low (i : Literal V) := act i.2 (option t (i.1,!i.2))

def high (i : Literal V) := act i.2 (option t i)

def accepts (i : Literal V) :=
  let x := option t i
  (i.2 = true → t i.1 % 2 = 1) ∧
  (∀ s, act s x ≤ C.upper (i.1,s)) ∧
  ∀ s j, edge C (i.1,s) j → act s x + low t j ≤ C.bound (i.1,s) j

def bad (i j : Literal V) := edge C i j ∧ C.bound i j < high t i + high t j

def rounding : Clause.System V where
  allowed := accepts C t
  ban := bad C t
  symm := by
    intro i j h
    exact ⟨(signs C).symm h.1, by rw [C.symm j i,add_comm]; exact h.2⟩
  diff := fun h ↦ h.1.1

def choose (b : V → Bool) (i : V) := option t (i,b i)

end Box

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Rounding arbitrary doubled coordinates

For a given signed endpoint the selected bit realizes either the high
or the low contribution. A low contribution is handled by the partner's
unary test. Only two high contributions require the binary prohibition.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)

variable {V : Type}

private theorem at_low (t : V → ℤ) (b : V → Bool) (i : Literal V)
    (h : b i.1 ≠ i.2) : atLit (choose t b) i = low t i := by
  have eq : b i.1 = !i.2 := by
    cases a : b i.1 <;> cases c : i.2 <;> simp_all
  simp only [atLit, choose, low, eq]

private theorem low_le (t : V → ℤ) (b : V → Bool) (i : Literal V) :
    low t i ≤ atLit (choose t b) i := by
  rcases i with ⟨v,s⟩
  cases s <;> cases h : b v <;> simp [low, atLit, choose, option, act, h]

private theorem pair_bound {C : System V} {t : V → ℤ} {b : V → Bool}
    (fits : Clause.Fits (rounding C t) b) (i j : Literal V) (e : edge C i j) :
    atLit (choose t b) i + atLit (choose t b) j ≤ C.bound i j := by
  by_cases hj : b j.1 = j.2
  · by_cases hi : b i.1 = i.2
    · have ok : ¬ bad C t i j := by
        simpa only [hi, hj, Prod.mk.eta] using
          (show ¬ bad C t (i.1,b i.1) (j.1,b j.1) from fits.2 i.1 j.1)
      have bound : high t i + high t j ≤ C.bound i j :=
        le_of_not_gt fun lt ↦ ok ⟨e,lt⟩
      simpa only [atLit, choose, hi, hj, Prod.mk.eta, high] using bound
    rw [at_low t b i hi, add_comm, C.symm i j]
    exact (fits.1 j.1).2.2 j.2 i ((signs C).symm e)
  rw [at_low t b j hj]
  exact (fits.1 i.1).2.2 i.2 j e

theorem roundingExact :
    open Finset Matrix in
    open scoped Classical in
    ∀ {V : Type} (C : System V) (t : V → ℤ) (b : V → Bool),
      Clause.Fits (rounding C t) b ↔
        holds C (choose t b) ∧ ∀ i, b i = true → t i % 2 = 1 := by
  intro V C t b
  constructor
  · intro fits
    exact ⟨⟨fun i ↦ (fits.1 i.1).2.1 i.2, pair_bound fits⟩,fun i ↦ (fits.1 i).1⟩
  rintro ⟨⟨unary,pair⟩,parity⟩
  constructor
  · intro i
    refine ⟨parity i,fun s ↦ unary (i,s),?_⟩
    intro s j e
    exact le_trans (add_le_add_right (low_le t b j) _) (pair (i,s) j e)
  intro i j badPair
  exact (not_lt_of_ge (pair (i,b i) (j,b j) badPair.1)) badPair.2

theorem retainPacking :
    open Finset Matrix in
    open scoped Classical in
    ∀ {V : Type} (C : System V) (t : V → ℤ) (r : ℕ),
      Clause.Packing (signs C) r → Clause.Packing (rounding C t) r := by
  intro V C t r pack m B dis fails
  apply pack B dis
  rintro i ⟨color,ok⟩
  exact fails i ⟨color,fun x y hx hy ban ↦ ok x y hx hy ban.1⟩

theorem near :
    open Finset Matrix in
    open scoped Classical in
    ∀ {V : Type} (x t : V → ℤ), (∀ i, |t i - 2 * x i| ≤ 1) →
      ∃ b, choose t b = x ∧ ∀ i, b i = true → t i % 2 = 1 := by
  intro V x t h
  refine ⟨fun i ↦ if floor t i < x i then true else false,?_,?_⟩
  · funext i
    have a := abs_le.mp (h i)
    by_cases hl : floor t i < x i
    · simp [choose, option, hl]
      unfold floor at *
      omega
    simp [choose, option, hl]
    unfold floor at *
    omega
  intro i hi
  have a := abs_le.mp (h i)
  by_cases hl : floor t i < x i
  · unfold floor at hl
    omega
  simp [hl] at hi

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Group pricing for bounded signed pair systems -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Box

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ}

def data (C : System (Fin n)) : Value :=
  let R := (Numbering.fin n).node
  .pair (.idx C.k) (.pair (R.weights C.upper) (R.loads C.bound))

def input (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (data C) (.pair (.integerVector w) L.input))

structure Result (n : ℕ) where
  ok : Prop
  x : Fin n → ℤ

def Result.encode (a : Result n) := Value.pair (.bit (decide a.ok)) (.integerVector a.x)

def feasible (C : System (Fin n)) (L : Labelling.{0} n) (x : Fin n → ℤ) :=
  holds C x ∧ tag L.γ x = L.r

def valid (C : System (Fin n)) (L : Labelling.{0} n) (a : Result n) :=
  a.ok → feasible C L a.x

def succeeds (w : Fin n → ℤ) (a : Result n) (x : Fin n → ℤ) := a.ok ∧ w ⬝ᵥ x ≤ w ⬝ᵥ a.x

def correct (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) (a : Result n) :=
  valid C L a ∧ ∀ x, feasible C L x → succeeds w a x

end Box

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Translating the group target and combining rounding branches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Box

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open Clause (Literal)

variable {n m : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n)

def shift (t : Fin n → ℤ) : Labelling.{0} n :=
  { L with r := L.r - tag L.γ (floor t) }

def recover (t : Fin n → ℤ) (a : Reply (Fin n)) : Result n :=
  ⟨a.ok,choose t (fun i ↦ decide (i ∈ a.chosen))⟩

def close (t x : Fin n → ℤ) := ∀ i, |t i - 2 * x i| ≤ 1

def localBest (t : Fin n → ℤ) (a : Result n) :=
  valid C L a ∧ ∀ x, feasible C L x → close t x → succeeds w a x

def above (x y : Result n) := y.ok → succeeds w x y.x

def results (v : Fin m → Result n) := Value.vec m fun i ↦ (v i).encode

def first (v : Fin m → Result n) (a : Result n) :=
  (a.ok → ∃ j, v j = a) ∧ ∀ j, above w a (v j)

end Box

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Attainment and bounds for the remaining gain -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b : ℕ} {W : ℤ}

theorem Rules.left_witness (h : M.Rules b W) (P : Finset V) :
    ∃ U, M.C U ∧ Disjoint U P ∧ M.gain U = M.left P := by
  have mem : M.left P ∈ insert 0 ((univ.filter fun U ↦ M.C U ∧ Disjoint U P).image M.gain) :=
    max'_mem _ _
  rcases mem_insert.mp mem with eq | rest
  · exact ⟨∅, h.empty, by simp, by simp [gain, eq]⟩
  obtain ⟨U, hu, eq⟩ := mem_image.mp rest
  exact ⟨U, (mem_filter.mp hu).2.1, (mem_filter.mp hu).2.2, eq⟩

theorem le_left {U P : Finset V} (hc : M.C U) (sep : Disjoint U P) : M.gain U ≤ M.left P := by
  unfold left
  exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hc, sep⟩, rfl⟩))

theorem left_nonneg (M : Market V) (P : Finset V) : 0 ≤ M.left P := by
  unfold left
  exact le_max' _ _ (mem_insert_self _ _)

theorem Rules.left_le (h : M.Rules b W) (P : Finset V) : M.left P ≤ W := by
  obtain ⟨U, hu, _, eq⟩ := h.left_witness P
  exact eq.ge.trans (h.bound hu)

end GroupOptimization.DeltaModularIP.Shared.Stable.Market

/-! # Diminishing drops along a chain of pin sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b : ℕ} {W : ℤ}

theorem Rules.supermodular (h : M.Rules b W) (P Q : Finset V) :
    M.left P + M.left Q ≤ M.left (P ∩ Q) + M.left (P ∪ Q) := by
  obtain ⟨U, hu, du, eu⟩ := h.left_witness P
  obtain ⟨T, ht, dt, et⟩ := h.left_witness Q
  have cup : Disjoint (U ∪ T) (P ∩ Q) :=
    disjoint_union_left.mpr ⟨du.mono_right inter_subset_left, dt.mono_right inter_subset_right⟩
  have cap : Disjoint (U ∩ T) (P ∪ Q) :=
    disjoint_union_right.mpr ⟨du.mono_left inter_subset_left, dt.mono_left inter_subset_right⟩
  refine le_trans ?_ (add_le_add (le_left (h.cup hu ht) cup) (le_left (h.cap hu ht) cap))
  rw [← eu, ← et, gain, gain, gain, gain, sum_union_inter]

theorem Rules.drop_mono (h : M.Rules b W) {P Q : Finset V} (sub : Q ⊆ P)
    {i : V} (fresh : i ∉ P) :
    M.left P - M.left (insert i P) ≤ M.left Q - M.left (insert i Q) := by
  have cap : P ∩ insert i Q = Q := by
    ext x
    simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hx, he⟩ ↦ he.resolve_left (fun e ↦ fresh (e ▸ hx)),
      fun hx ↦ ⟨sub hx, .inr hx⟩⟩
  have cup : P ∪ insert i Q = insert i P := by
    rw [union_comm, insert_union, union_eq_right.mpr sub]
  have bound := h.supermodular P (insert i Q)
  rw [cap, cup] at bound
  omega

/-- The last pin pays its full marginal drop when removed. If retained,
its drop in the smaller instance is at least as large. -/
theorem Rules.chain (h : M.Rules b W) (P : Finset V) :
    ∃ d : V → ℤ, (∀ i ∈ P, d i ≤ W) ∧
      (∀ U : Finset V, M.left (P \ U) ≤ M.left P + ∑ i ∈ U ∩ P, d i) ∧
      M.left ∅ = M.left P + ∑ i ∈ P, d i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i P fresh ih =>
    obtain ⟨d, upper, bound, total⟩ := ih
    let e := fun x ↦ if x = i then M.left P - M.left (insert i P) else d x
    have same {S : Finset V} (sub : S ⊆ P) : ∑ x ∈ S, e x = ∑ x ∈ S, d x :=
      sum_congr rfl fun x hx ↦ ite_eq_right (show x ≠ i from fun eq ↦ fresh (eq ▸ sub hx))
    have amount : e i = M.left P - M.left (insert i P) := ite_eq_left rfl
    refine ⟨e, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | old
      · rw [amount]
        exact (sub_le_self _ (M.left_nonneg _)).trans (h.left_le _)
      rw [show e x = d x from ite_eq_right (show x ≠ i from fun eq ↦ fresh (eq ▸ old))]
      exact upper x old
    · intro U
      have prev := bound U
      by_cases mem : i ∈ U
      · have eq : U ∩ insert i P = insert i (U ∩ P) := by
          ext x
          by_cases ex : x = i <;> simp [ex, mem]
        rw [insert_sdiff_of_mem _ mem, eq, sum_insert (by simp [fresh]), amount,
          same inter_subset_right]
        omega
      have eq : U ∩ insert i P = U ∩ P := by
        ext x
        by_cases ex : x = i <;> simp [ex, mem]
      rw [insert_sdiff_of_notMem _ mem, eq, same inter_subset_right]
      have drop := h.drop_mono (show P \ U ⊆ P from sdiff_subset) fresh
      omega
    · rw [sum_insert fresh, amount, same Subset.rfl]
      omega

end GroupOptimization.DeltaModularIP.Shared.Stable.Market

/-! # Every pin of a smallest minimizer has a positive drop -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Market
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {K : ℕ}

theorem Market.Minimal.erase_lt {P : Finset V} (minim : M.Minimal K P) {i : V} (mem : i ∈ P) :
    M.left P < M.left (P.erase i) := by
  have less := card_lt_card (erase_ssubset mem)
  by_contra! le
  have best : M.Best K (P.erase i) :=
    ⟨less.le.trans minim.1.1, fun Q hq ↦ le.trans (minim.1.2 Q hq)⟩
  exact less.not_ge (minim.2 _ best)

theorem marginalDrops :
    open Matrix in
    ∀ {V : Type} [DecidableEq V] [Fintype V] (M : Market V) {b K : ℕ} {W : ℤ}, M.Rules b W →
      ∀ P, M.Minimal K P → ∃ d : V → ℤ,
        (∀ i ∈ P, 0 < d i ∧ d i ≤ W) ∧
        (∀ U, M.C U → M.gain U ≤ M.left P + ∑ i ∈ U ∩ P, d i) ∧
        ∃ U, M.C U ∧ P ⊆ U ∧ M.gain U = M.left P + ∑ i ∈ P, d i := by
  intro V _ _ M b K W rules P minim
  obtain ⟨d, upper, bound, total⟩ := rules.chain P
  have pos (i) (mem : i ∈ P) : 0 < d i := by
    have strict := minim.erase_lt mem
    have one := bound {i}
    rw [sdiff_singleton_eq_erase, inter_eq_left.mpr (singleton_subset_iff.mpr mem),
      sum_singleton] at one
    omega
  have gain (U : Finset V) (hc : M.C U) : M.gain U ≤ M.left P + ∑ i ∈ U ∩ P, d i := by
    have sep : Disjoint U (P \ U) := disjoint_left.mpr fun _ hu hm ↦ (mem_sdiff.mp hm).2 hu
    exact (le_left hc sep).trans (bound U)
  refine ⟨d, fun i hi ↦ ⟨pos i hi, upper i hi⟩, gain, ?_⟩
  obtain ⟨U, hc, _, eq⟩ := rules.left_witness ∅
  refine ⟨U, hc, ?_, eq.trans total⟩
  intro i hi
  by_contra miss
  have loss : 0 < ∑ j ∈ P \ (U ∩ P), d j := by
    exact sum_pos (fun j hj ↦ pos j (mem_sdiff.mp hj).1) ⟨i, by simp [hi, miss]⟩
  rw [sum_sdiff_eq_sub inter_subset_right] at loss
  have limit := gain U hc
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # How far a small group of pins can reduce the maximum gain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b K r : ℕ}
    {W : ℤ} {P D U : Finset V}

theorem minimal_exists (M : Market V) (K : ℕ) : ∃ P, M.Minimal K P := by
  let A := univ.filter fun S : Finset V ↦ S.card ≤ K
  have ne : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨P,hp,low⟩ := exists_min_image A M.left ne
  have first : M.Best K P :=
    ⟨(mem_filter.mp hp).2,fun Q h ↦ low Q (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  obtain ⟨Q,hq,small⟩ := exists_min_image (univ.filter (M.Best K)) Finset.card
    ⟨P, mem_filter.mpr ⟨mem_univ _,first⟩⟩
  exact ⟨Q,(mem_filter.mp hq).2,fun R h ↦ small R (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem pinned_pos (h : M.Rules b W) (none : ¬ M.pins K) (few : P.card ≤ K) :
    0 < M.left P := by
  by_contra! le
  exact none ⟨P,few,fun _ f sep ↦ (le_left (h.real f) sep).trans le⟩

/-- Replace all pins hit by the feasible change with its transversal.
Intersecting an arbitrary avoiding set with the change yields no gain. -/
theorem replace (h : M.Rules b W) (P : Finset V) (good : M.F D) :
    ∃ Q : Finset V, Q.card ≤ (P \ D).card + b ∧
      M.left Q + M.gain D ≤ M.left (P \ D) := by
  obtain ⟨H,few,hit⟩ := h.hit good
  let Q := (P \ D) ∪ H
  refine ⟨Q, (card_union_le _ _).trans (Nat.add_le_add_left few _),?_⟩
  obtain ⟨U,hU,sep,eq⟩ := h.left_witness Q
  obtain ⟨left,right⟩ := disjoint_union_right.mp sep
  have meet := hit _ inter_subset_right (h.cap hU (h.real good)) (right.mono_left inter_subset_left)
  have dis : Disjoint D (P \ D) := disjoint_left.mpr fun _ hd hp ↦ (mem_sdiff.mp hp).2 hd
  have upper := le_left (h.cup hU (h.real good)) (disjoint_union_left.mpr ⟨left,dis⟩)
  have eqn : M.gain (U ∪ D) + M.gain (U ∩ D) = M.gain U + M.gain D :=
    sum_union_inter
  rw [← eq,← eqn]
  exact (add_le_of_nonpos_right meet).trans upper

end GroupOptimization.DeltaModularIP.Shared.Stable.Market

end

/-! # Charging a large amount to gain a constant fraction outside the pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b K r : ℕ}
    {W : ℤ} {P D U : Finset V}

omit [DecidableEq V] [Fintype V] in
theorem respond (nogap : ¬ M.gap W K) (few : P.card ≤ K)
    {p : V → ℤ} (off : ∀ i, i ∉ P → p i = 0) (bound : ∀ i, |p i| ≤ 2 * W)
    (hc : M.C U) : ∃ D, M.F D ∧ M.net p U ≤ 3 * M.net p D := by
  by_contra! miss
  exact nogap ⟨P,p,U,few,off,bound,hc,miss⟩

omit [Fintype V] in
theorem charge (D P : Finset V) (c : V → ℤ) :
    (∑ i ∈ D, if i ∈ P then c i else 0) = ∑ i ∈ D ∩ P, c i := by
  rw [← sum_filter]
  congr 1

theorem reduce (h : M.Rules b W) (none : ¬ M.pins K) (nogap : ¬ M.gap W K)
    (few : P.card ≤ K) :
    ∃ Q : Finset V, Q.card ≤ P.card + b ∧ 3*M.left Q ≤ 2*M.left P := by
  obtain ⟨U,hU,sep,eq⟩ := h.left_witness P
  have pos := pinned_pos h none few
  have cap := h.left_le P
  have wp : 0 < W := pos.trans_le cap
  let p := fun i ↦ if i ∈ P then 2*W else 0
  have bound (i) : |p i| ≤ 2*W := by unfold p; split <;> rw [abs_le] <;> constructor <;> omega
  obtain ⟨D,f,le⟩ := respond nogap few (p := p) (fun i hi ↦ ite_eq_right hi) bound hU
  have simpnet (S) : M.net p S = M.gain S - ((S ∩ P).card : ℤ)*(2*W) := by
    unfold net p
    rw [charge S P (fun _ ↦ 2*W),sum_const,nsmul_eq_mul]
  rw [simpnet,simpnet,eq,disjoint_iff_inter_eq_empty.mp sep] at le
  simp only [card_empty,Nat.cast_zero,zero_mul,sub_zero] at le
  have dis : Disjoint D P := by
    by_contra bad
    have hi : (1:ℤ) ≤ (D ∩ P).card := by
      exact_mod_cast card_pos.mpr (not_disjoint_iff_nonempty_inter.mp bad)
    have lo := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*W by omega)
    linarith [h.bound (h.real f)]
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,Nat.cast_zero,zero_mul,sub_zero] at le
  obtain ⟨Q,small,low⟩ := replace h P f
  rw [sdiff_eq_self_of_disjoint dis.symm] at small low
  exact ⟨Q,small,by omega⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Market

end

/-! # Replacing a third of the pins while bounding the remaining gain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b K r : ℕ}
    {W : ℤ} {P D U : Finset V}

private def cutPrice (P : Finset V) (d : V → ℤ) (m : ℤ) (i : V) :=
  if i ∈ P then d i - m else 0

omit [Fintype V] in
private theorem eval (S P : Finset V) (d : V → ℤ) (m : ℤ) :
    M.net (cutPrice P d m) S = M.gain S - (∑ i ∈ S ∩ P, d i) + (↑(S ∩ P).card : ℤ)*m := by
  unfold net cutPrice
  rw [charge S P (fun i ↦ d i - m),sum_sub_distrib,sum_const,nsmul_eq_mul]
  omega

private theorem drop_cap (h : M.Rules b W) {d : V → ℤ}
    (pos : ∀ i ∈ P, 0 < d i ∧ d i ≤ W)
    (bound : ∀ U, M.C U → M.gain U ≤ M.left P + ∑ i ∈ U ∩ P, d i) :
    M.left (P \ D) ≤ M.left P + ∑ i ∈ D ∩ P, d i := by
  obtain ⟨S,hS,sep,eq⟩ := h.left_witness (P \ D)
  have sub : S ∩ P ⊆ D ∩ P := by
    intro i hi
    obtain ⟨left,right⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨Classical.byContradiction fun no ↦
      disjoint_left.mp sep left (mem_sdiff.mpr ⟨right,no⟩),right⟩
  rw [← eq]
  refine (bound S hS).trans (add_le_add le_rfl ?_)
  exact sum_le_sum_of_subset_of_nonneg sub fun i hi _ ↦ (pos i (mem_inter.mp hi).2).1.le

/-- The competing feasible change must meet many old pins. -/
theorem share (h : M.Rules b W) (none : ¬ M.pins K) (nogap : ¬ M.gap W K)
    (min : M.Minimal K P) :
    ∃ D, M.F D ∧ P.card ≤ 3 * (D ∩ P).card + 2 ∧
      M.left (P \ D) - M.gain D ≤ (K + 1 : ℤ) * M.left P := by
  obtain ⟨d,pos,bound,U,hU,sub,eq⟩ := marginalDrops M h P min
  have cap := h.left_le P
  have win := pinned_pos h none min.1.1
  let p := cutPrice P d (M.left P)
  have low (i) : |p i| ≤ 2*W := by
    unfold p cutPrice
    rw [abs_le]
    split
    · next hi => have := pos i hi; omega
    omega
  obtain ⟨D,f,le⟩ := respond nogap min.1.1 (p := p) (fun i hi ↦ ite_eq_right hi) low hU
  unfold p at le
  rw [eval,eval,inter_eq_right.mpr sub,eq] at le
  have upper := bound D (h.real f)
  refine ⟨D,f,?_,?_⟩
  · have prod : ((P.card : ℤ) + 1) * M.left P ≤ (3 * (↑(D ∩ P).card : ℤ) + 3) * M.left P := by
      linarith only [le,upper]
    have := le_of_mul_le_mul_right prod win
    omega
  have size : ((D ∩ P).card : ℤ) ≤ K := by
    exact_mod_cast (card_le_card inter_subset_right).trans min.1.1
  have nonneg := mul_nonneg (Int.natCast_nonneg P.card) win.le
  have extra := mul_le_mul_of_nonneg_right size win.le
  have lowcap := drop_cap (D := D) h pos bound
  linarith only [lowcap,extra,win,nonneg,le]

end GroupOptimization.DeltaModularIP.Shared.Stable.Market

end

/-! # Deleting vertices while preserving the maximum weight

After each deletion test, every optimum on the surviving vertices
contains all the survivors that have already been tested.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Recovery

open Finset

variable {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ)

def test (B : Finset (Fin n)) (i : Fin n) :=
  if alpha G (B.erase i) w = alpha G A w then B.erase i else B

def selection : ℕ → Finset (Fin n)
  | 0 => A
  | j+1 =>
    let B := selection j
    if h : j < n then test G A w B ⟨j,h⟩ else B

theorem selection_succ (i : Fin n) :
    selection G A w (i.val+1) = test G A w (selection G A w i.val) i := by
  rw [selection, dite_eq_left i.isLt]

theorem step (j : ℕ) :
    selection G A w (j+1) ⊆ selection G A w j ∧
    (alpha G (selection G A w j) w = alpha G A w →
      alpha G (selection G A w (j+1)) w = alpha G A w) := by
  rw [selection]
  by_cases hj : j < n
  · rw [dite_eq_left hj, test]
    split
    · next h => exact ⟨erase_subset _ _,fun _ ↦ h⟩
    exact ⟨Subset.rfl,id⟩
  rw [dite_eq_right hj]
  exact ⟨Subset.rfl,id⟩

theorem invariant (j : ℕ) :
    selection G A w j ⊆ A ∧ alpha G (selection G A w j) w = alpha G A w := by
  induction j with
  | zero => exact ⟨Subset.rfl,rfl⟩
  | succ j ih => exact ⟨(step G A w j).1.trans ih.1,(step G A w j).2 ih.2⟩

theorem selected : Optimum G A w (selection G A w n) := by
  have mono : Antitone (selection G A w) := antitone_nat_of_succ_le fun j ↦ (step G A w j).1
  obtain ⟨S,sub,ind,eq⟩ := attained G (selection G A w n) w
  obtain ⟨inside,same⟩ := invariant G A w n
  have value := eq.trans same
  have all : selection G A w n ⊆ S := by
    intro i hi
    by_contra miss
    have ss : S ⊆ (selection G A w i.val).erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun he ↦ miss (he ▸ hj),mono i.isLt.le (sub hj)⟩
    have yes : alpha G ((selection G A w i.val).erase i) w = alpha G A w := by
      obtain ⟨T,st,it,wt⟩ := attained G ((selection G A w i.val).erase i) w
      have bound := le_alpha (w := w)
        (st.trans ((erase_subset _ _).trans (invariant G A w i.val).1)) it
      exact le_antisymm (wt.symm.trans_le bound) (value.symm.trans_le (le_alpha ss ind))
    have kept := mono (show i.val + 1 ≤ n from i.isLt) hi
    rw [selection_succ, test, ite_eq_left yes] at kept
    exact notMem_erase _ _ kept
  rw [Subset.antisymm all sub]
  exact ⟨sub.trans inside,ind,value⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Recovery

end

/-! # Calling a stable set value program on an encoded subproblem -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open GroupSFM.Machine TrimodularIP.Margin

theorem callValue {r : ℕ} (code : ValueAt r) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  obtain ⟨q,d,e,run⟩ := code
  exact arg.seq (Binary.of_runs (q := q) (d := d) (e := e) fun i ↦ run _ _ _ (pack i))

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Geometric decay of the remaining profit

The quadratic P(r) = r² + 4r + 10 satisfies 3P(r) - 2P(r+1) = r².
Starting at P(0) = 10 gives an explicit scale at which repeated
losses by a factor of two thirds dominate the linear pin budget.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Market

private theorem quadratic (r : ℕ) :
    (2 : ℤ)^r * ((r : ℤ)^2 + 4*r + 10) ≤ 10 * 3^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ (3 : ℤ)]
    have nn : 0 ≤ (2 : ℤ)^r * (r : ℤ)^2 := by positivity
    linarith

theorem scales (b : ℕ) (hb : 1 ≤ b) :
    ∃ r : ℕ, 5 ≤ r ∧ (2 : ℤ)^r * (4*(b : ℤ)*r+1) < 3^r := by
  let r := 40*b
  refine ⟨r,by unfold r; omega,?_⟩
  have gap : 10 * (4*(b : ℤ)*r+1) < (r : ℤ)^2 + 4*r + 10 := by
    unfold r
    push_cast
    linarith [show 1 ≤ (b : ℤ) by exact_mod_cast hb]
  have strict := (mul_lt_mul_of_pos_left gap (show 0 < (2 : ℤ)^r by positivity)).trans_le
    (quadratic r)
  linarith

theorem grow {b r : ℕ} {v : ℕ → ℤ}
    (step : ∀ j : ℕ, j+b ≤ 4*b*r → 3*v (j+b) ≤ 2*v j) (pos : 0 < v (4*b*r))
    (big : (2 : ℤ)^r * (4*(b : ℤ)*r+1) < 3^r) :
    (4*(b : ℤ)*r+1)*v (4*b*r) < v (3*b*r) := by
  have endpt : 3*b*r + r*b = 4*b*r := by ring
  have decay (i : ℕ) (hi : i ≤ r) :
      3^i * v (3*b*r + i*b) ≤ 2^i * v (3*b*r) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have idx : 3*b*r + (i+1)*b = 3*b*r + i*b + b := by ring
      have bound : 3*b*r + i*b + b ≤ 4*b*r := by
        rw [← idx, ← endpt]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
      have one := mul_le_mul_of_nonneg_left (step _ bound)
        (show 0 ≤ (3 : ℤ)^i by positivity)
      have prev := ih (Nat.le_of_succ_le hi)
      rw [idx, pow_succ, pow_succ (2 : ℤ)]
      linarith
  have le := decay r le_rfl
  rw [endpt] at le
  have strict := (mul_lt_mul_of_pos_right big pos).trans_le le
  rw [mul_assoc] at strict
  exact lt_of_mul_lt_mul_left strict (by positivity)

end GroupOptimization.DeltaModularIP.Shared.Stable.Market

/-! # Either a bounded pin set suffices or short prices open a gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open Market

theorem pinOrGap :
    open Matrix in
    ∀ b : ℕ, 1 ≤ b → ∃ K : ℕ,
      ∀ {V : Type} [DecidableEq V] [Fintype V] (M : Market V) (W : ℤ), M.Rules b W →
        M.pins K ∨ M.gap W K := by
  intro b hb
  obtain ⟨r,hr,big⟩ := scales b hb
  let K := 4*b*r
  refine ⟨K,?_⟩
  intro V _ _ M W h
  by_contra! both
  obtain ⟨none,nogap⟩ := both
  choose P opt using fun j ↦ minimal_exists M j
  let v := fun j ↦ M.left (P j)
  have step (j : ℕ) (le : j+b ≤ K) : 3*v (j+b) ≤ 2*v j := by
    have size := (opt j).1.1
    obtain ⟨Q,small,low⟩ := reduce h none nogap (P := P j) (by omega)
    have l := (opt (j+b)).1.2 Q (by omega)
    unfold v
    omega
  have strict := grow (b := b) (r := r) (v := v) step (pinned_pos h none (opt K).1.1) big
  obtain ⟨D,f,hits,limit⟩ := share h none nogap (opt K)
  obtain ⟨Q,few,low⟩ := replace h (P K) f
  have size : Q.card ≤ 3*b*r := by
    have split : (P K \ D).card + (D ∩ P K).card = (P K).card := by
      rw [inter_comm, card_sdiff_add_card_inter]
    have bound := (opt K).1.1
    have eq : 3*b*r = 3*(b*r) := Nat.mul_assoc ..
    have eq' : K = 4*(b*r) := Nat.mul_assoc ..
    have br : b*5 ≤ b*r := Nat.mul_le_mul_left b hr
    omega
  apply strict.not_ge
  calc
    v (3*b*r) ≤ M.left Q := (opt _).1.2 Q size
    _ ≤ M.left (P K \ D) - M.gain D := le_sub_iff_add_le.mpr low
    _ ≤ (↑K + 1) * v K := limit
    _ = _ := by simp [K]

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Comparing replies by validity and then by weight -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    {x y : ∀ i, Reply (Fin (n i))}

theorem failCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (n i))) :
    Binary src (fun i ↦ (failure (Fin (n i))).encode (Numbering.fin (n i))) := by
  refine Binary.map seed size fun E len ↦ ?_
  refine ((Run.no E).both len.empty).congr fun i ↦ ?_
  simp [Reply.encode, failure, bits_mask]
  exact @decide_eq_false (failure (Fin (n i))).ok (Classical.propDecidable _) (fun h ↦ h)

theorem aboveCode {E : Env Ω} (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (left : SP E (fun i ↦ (x i).encode (Numbering.fin (n i))))
    (right : SP E (fun i ↦ (y i).encode (Numbering.fin (n i)))) :
    SP E (fun i ↦ .bit (decide (Above (w i) (x i) (y i)))) := by
  have le := (profitCode weights right.snd).leQ (profitCode weights left.snd)
  exact (right.fst.imp (left.fst.conj le)).iff fun _ ↦ by simp only [Above, Int.cast_le]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Selecting a maximum-weight valid reply from an array -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private theorem winner {V : Type} {m : ℕ} (w : V → ℤ) (v : Fin m → Reply V)
    (live : ∃ j, (v j).ok) : ∃ j, ∀ k, Above w (v j) (v k) := by
  have ne : (univ.filter fun j ↦ (v j).ok).Nonempty := by
    obtain ⟨j, valid⟩ := live
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, valid⟩⟩
  obtain ⟨j, hj, best⟩ := exists_max_image _ (fun k ↦ ∑ i ∈ (v k).chosen, w i) ne
  exact ⟨j, fun k ok ↦ ⟨(mem_filter.mp hj).2, best k (mem_filter.mpr ⟨mem_univ _, ok⟩)⟩⟩

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    {v : ∀ i, Fin (m i) → Reply (Fin (n i))}

private theorem winnerCode {E : Env Ω}
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (data : SP E (fun i ↦ answers (Numbering.fin (n i)) (v i)))
    (live : ∀ i, ∃ j, (v i j).ok) :
    SP E (fun i ↦ (v i (pick (winner (w i) (v i) (live i)))).encode (Numbering.fin (n i))) := by
  have idx := data.len.selectIndex (R := fun i j ↦ ∀ k, Above (w i) (v i j) (v i k))
    (fun i ↦ winner (w i) (v i) (live i)) ?_
  · exact data.get idx
  intro _ l j
  have entry := (data.pull l).get (i := fun i ↦ i.2) j
  refine (data.len.pull l).all (R := fun i k ↦ Above (w i.1) (v i.1 i.2) (v i.1 k))
    fun _ r k ↦ ?_
  exact aboveCode (weights.pull (r.trans l)) (entry.pull r)
    ((data.pull (r.trans l)).get (i := fun i ↦ i.2) k)

theorem firstCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (data : Binary src (fun i ↦ answers (Numbering.fin (n i)) (v i))) :
    ∃ a : ∀ i, Reply (Fin (n i)), (∀ i, First (w i) (v i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  let live := fun i ↦ ∃ j, (v i j).ok
  let a := fun i ↦ if h : live i then v i (pick (winner (w i) (v i) h)) else failure (Fin (n i))
  refine ⟨a, ?_, ?_⟩
  · intro i
    unfold a
    split
    · next h => exact ⟨fun _ ↦ ⟨_, rfl⟩, pick_spec (winner (w i) (v i) h)⟩
    · next h => exact ⟨fun bad ↦ bad.elim, fun j ok ↦ (h ⟨j, ok⟩).elim⟩
  have test : Binary src (fun i ↦ .bit (decide (live i))) := by
    refine Binary.map seed data fun _ h ↦ ?_
    exact h.len.any (R := fun i j ↦ (v i j).ok)
      fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).fst
  refine Binary.split (C := live) test ?_ ?_
  · let π := Subtype.val (p := live)
    refine Binary.map (seed.pull π) ((weights.pair data).pull π) fun _ h ↦ ?_
    exact (winnerCode h.fst h.snd (fun i ↦ i.property)).congr fun i ↦ by
      unfold a
      rw [dite_eq_left i.property]
  · let π := Subtype.val (p := fun i ↦ ¬ live i)
    have size : Binary src (fun i ↦ .idx (n i)) := Binary.map seed weights fun _ h ↦ h.len
    exact (failCode (seed.pull π) (size.pull π)).congr fun i ↦ by
      unfold a
      rw [dite_eq_right i.property]

theorem pairCode {x y : ∀ i, Reply (Fin (n i))}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (left : Binary src (fun i ↦ (x i).encode (Numbering.fin (n i))))
    (right : Binary src (fun i ↦ (y i).encode (Numbering.fin (n i)))) :
    ∃ a : ∀ i, Reply (Fin (n i)),
      (∀ i, ((a i).ok → a i = x i ∨ a i = y i) ∧
        Above (w i) (a i) (x i) ∧ Above (w i) (a i) (y i)) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  let pair := fun i (j : Fin 2) ↦ if j.val = 0 then x i else y i
  have data : Binary src (fun i ↦ answers (Numbering.fin (n i)) (pair i)) := by
    refine Binary.map seed (left.pair right) fun E h ↦ ?_
    refine (Run.const E 2).vec fun F l j ↦ ?_
    exact ((j.eq (Run.zero F)).ite (h.fst.pull l) (h.snd.pull l)).congr fun i ↦ by
      unfold pair
      split <;> rfl
  obtain ⟨a, spec, code⟩ := firstCode seed weights data
  refine ⟨a, fun i ↦ ⟨?_, (spec i).2 0, (spec i).2 1⟩, code⟩
  intro valid
  obtain ⟨j, eq⟩ := (spec i).1 valid
  rw [← eq]
  unfold pair
  split <;> simp

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Partial guarantees for labelled stable-set searches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

open GroupSFM

namespace Labelled

variable {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)
    (w : Fin n → ℤ)

/-- Any successful reply is feasible. The predicate specifies the
targets against which the reply must also be competitive. -/
def Answer (P : Finset (Fin n) → Prop) (b : Reply (Fin n)) :=
  valid G A L b ∧ ∀ Y, accepts G A L Y → P Y → succeeds w b Y

def sound (a : Cut (Fin n)) :=
  a.ready → a.block ⊆ A ∧ Odd G a.block ∧ a.chosen ⊆ a.block

def agrees (a : Cut (Fin n)) (Y : Finset (Fin n)) :=
  a.ready ∧ Y ∩ a.block = a.chosen

def matchesPrice (p : Proposal (Fin n)) (Y : Finset (Fin n)) :=
  p.set = Y ∨ goodPrice G A p.price Y

end Labelled

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # One proposal for a fixed set of pins and two guesses -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

def DealCode (K r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {P Y U : ∀ i, Finset (Fin (n i))},
    Binary src (fun i ↦ input (G i) (A i) (w i)) →
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)) →
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (Y i)) →
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (U i)) →
    (∀ i, Pack (G i) (A i) r) → (∀ i, P i ⊆ A i) → (∀ i, (P i).card ≤ K) →
    ∃ a : ∀ i, Proposal (Fin (n i)),
      (∀ i, Deal (G i) (A i) (w i) (P i) (Y i) (U i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i)))

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Enumerating triples of bounded vertex sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

open Graphic.Grid

/-- The first coordinate is restricted to active vertices. It can
still realize any requested pin set by enumerating that very set. -/
private theorem packed_deck {K n : ℕ} {G : Graph (Fin n)} {A : Finset (Fin n)}
    {w : Fin n → ℤ} {a : Fin ((n+1)^K * ((n+1)^K * (n+1)^K)) → Proposal (Fin n)}
    (valid : ∀ j, Deal G A w (A ∩ smallSet (Numbering.fin n) K (row j))
      (smallSet (Numbering.fin n) K (row (col j)))
      (smallSet (Numbering.fin n) K (col (col j))) (a j)) :
    Deck K G A w a := by
  intro P inside size Y U sy su
  obtain ⟨p,hp⟩ := smallSet_covers (Numbering.fin n) K P size
  obtain ⟨y,hy⟩ := smallSet_covers (Numbering.fin n) K Y sy
  obtain ⟨u,hu⟩ := smallSet_covers (Numbering.fin n) K U su
  refine ⟨pack p (pack y u), ?_⟩
  have h := valid (pack p (pack y u))
  simp only [row_pack, col_pack, hp, hy, hu, inter_eq_right.mpr inside] at h
  exact h

theorem deckCode {K r : ℕ} (one : DealCode K r) {Ω : Type} {src : Ω → Value}
    {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i))) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Proposal (Fin (n i)),
      (∀ i, Deck K (G i) (A i) (w i) (a i)) ∧
      Binary src (fun i ↦ catalogue (Numbering.fin (n i)) (a i)) := by
  let k := fun i ↦ (n i + 1)^K
  let m := fun i ↦ k i * (k i * k i)
  have count : Binary src (fun i ↦ .idx (m i)) := by
    refine Binary.map arg.fst arg.snd.snd.fst fun E bits ↦ ?_
    have size := smallCount K bits.len
    exact size.mul (size.mul size)
  let L := fun i : Steps m ↦ Numbering.fin (n i.1)
  let guess := fun i : Steps m ↦ smallSet (L i) K
  let P := fun i : Steps m ↦ A i.1 ∩ guess i (row i.2)
  let Y := fun i : Steps m ↦ guess i (row (col i.2))
  let U := fun i : Steps m ↦ guess i (col (col i.2))
  have step := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have request := step.fst.seq (arg.pull Sigma.fst)
  have data : Binary (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ Value.pair ((L i).bits (P i)) (.pair ((L i).bits (Y i)) ((L i).bits (U i)))) := by
    refine Binary.map request.fst (request.snd.snd.fst.pair step.snd) fun E h ↦ ?_
    have size : SP E (fun i ↦ .idx (k i.1)) := smallCount K h.fst.len
    have pair := size.mul size
    have p := size.gridRow pair h.snd
    have rest := pair.unpackVertex size h.snd
    have y := size.gridRow size rest
    have u := size.unpackVertex size rest
    have read (j : ∀ i : Steps m, Fin (k i.1)) (key : SP E (fun i ↦ .idx (j i).val)) :
        SP E (fun i ↦ (L i).bits (guess i (j i))) :=
      smallCode K (L := L) (a := j) h.fst.len key
    exact (interCode h.fst (read _ p)).both ((read _ y).both (read _ u))
  obtain ⟨a, valid, code⟩ := one (P := P) (Y := Y) (U := U) request
    data.fst data.snd.fst data.snd.snd (fun i ↦ pack i.1) (fun _ ↦ inter_subset_left)
    (fun i ↦ (card_le_card inter_subset_right).trans (smallSet_card (L i) K (row i.2)))
  refine ⟨m, fun i j ↦ a ⟨i,j⟩, ?_, Binary.tab count code⟩
  exact fun i ↦ packed_deck (fun j ↦ valid ⟨i,j⟩)

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Capturing a perturbed optimum suffices for the original objective -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {G : Graph (Fin n)} {A Y : Finset (Fin n)} {L : Labelling.{0} n}

/-- A feasible competitor witnesses nonemptiness of the finite search domain.
Maximizing the perturbed profit there cannot decrease original profit. -/
private theorem best_tilt (w : Fin n → ℤ) (hy : accepts G A L Y) :
    ∃ S, accepts G A L S ∧ wins G A (tilt w) L.γ S ∧
      (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i := by
  let B := A.powerset.filter (accepts G A L)
  have mem (T) : T ∈ B ↔ accepts G A L T := by
    unfold B
    rw [mem_filter, mem_powerset]
    exact ⟨And.right, fun h ↦ ⟨h.1,h⟩⟩
  have ne : B.Nonempty := ⟨Y, (mem _).mpr hy⟩
  obtain ⟨S, hs, opt⟩ := exists_max_image B (fun T ↦ ∑ i ∈ T, tilt w i) ne
  have ok := (mem S).mp hs
  refine ⟨S, ok, ⟨ok.1, ok.2.1, ?_⟩, ?_⟩
  · intro T sub ind eq
    exact opt T ((mem T).mpr ⟨sub, ind, eq.trans ok.2.2⟩)
  · exact le_of_not_gt fun gt ↦ (opt Y ((mem _).mpr hy)).not_gt ((perturbWeights w S Y).2 gt)

theorem finish :
    open Matrix in
    ∀ {n m g : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)
      (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)) (b : Reply (Fin n)),
      L.m ≤ g → Finds g G A w a →
      Answer G A L w (fun Y ↦ ∃ j, matchesPrice G A (a j) Y) b → optimal G A L w b := by
  intro n m g G A L w a b size finds reply
  refine ⟨reply.1, ?_⟩
  intro Y hy
  obtain ⟨S, ok, best, le⟩ := best_tilt w hy
  have card : Fintype.card L.G ≤ g := by
    rw [Fintype.card_congr L.e.symm, Fintype.card_fin]
    exact size
  have win := reply.2 S ok (finds L.γ S card best)
  exact ⟨win.1, le.trans win.2⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

/-! # Selecting replies while combining their coverage guarantees -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private theorem succeeds_of_above {n : ℕ} {w : Fin n → ℤ} {x y : Reply (Fin n)}
    {Y : Finset (Fin n)} (above : Above w x y) (h : succeeds w y Y) : succeeds w x Y := by
  obtain ⟨ok, le⟩ := above h.1
  exact ⟨ok, h.2.trans le⟩

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)} {w : ∀ i, Fin (n i) → ℤ}

/-- A successful winner must occur in the table. For each target it
suffices that one table entry promises a competitive reply. -/
theorem answerTable (P : ∀ i, Fin (m i) → Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (count : Binary src (fun i ↦ .idx (m i)))
    (body : ∃ b : ∀ i : Steps m, Reply (Fin (n i.1)),
      (∀ i, Answer (G i.1) (A i.1) (L i.1) (w i.1) (P i.1 i.2) (b i)) ∧
      Binary (fun i : Steps m ↦ Value.pair (src i.1) (.idx i.2.val))
        (fun i ↦ (b i).encode (Numbering.fin (n i.1)))) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (fun Y ↦ ∃ j, P i j Y) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨b, entry, code⟩ := body
  let v := fun i (j : Fin (m i)) ↦ b ⟨i,j⟩
  have data : Binary src (fun i ↦ answers (Numbering.fin (n i)) (v i)) :=
    Binary.tab count code
  obtain ⟨a, spec, out⟩ := firstCode arg.fst.fst arg.fst.snd.snd.snd data
  refine ⟨a, fun i ↦ ⟨?_, ?_⟩, out⟩
  · intro live
    obtain ⟨j, eq⟩ := (spec i).1 live
    rw [← eq] at live ⊢
    exact (entry ⟨i,j⟩).1 live
  · rintro Y ok ⟨j, hit⟩
    exact succeeds_of_above ((spec i).2 j) ((entry ⟨i,j⟩).2 Y ok hit)

theorem answerPair (P Q : ∀ i, Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (left : ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (P i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))))
    (right : ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (Q i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i)))) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (fun Y ↦ P i Y ∨ Q i Y) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨x, hx, cx⟩ := left
  obtain ⟨y, hy, cy⟩ := right
  obtain ⟨a, spec, out⟩ := pairCode arg.fst.fst arg.fst.snd.snd.snd cx cy
  refine ⟨a, fun i ↦ ⟨?_, ?_⟩, out⟩
  · intro live
    rcases (spec i).1 live with eq | eq
    · rw [eq] at live ⊢
      exact (hx i).1 live
    · rw [eq] at live ⊢
      exact (hy i).1 live
  · rintro Y ok (hit | hit)
    · exact succeeds_of_above (spec i).2.1 ((hx i).2 Y ok hit)
    · exact succeeds_of_above (spec i).2.2 ((hy i).2 Y ok hit)

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled
