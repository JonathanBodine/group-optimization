import GroupOptimization.CongruencySubmodular.TransversalWithTables
import GroupOptimization.DeltaModularIP.Shared.Gain.PanelRead
import GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction
import GroupOptimization.EP.GainGraph

/-!
# A binary lift carrying the entire trace

Atomize the positive vector conformally. A zero trace stays zero in
each summand. Otherwise a balanced ternary trace has a positive and
a zero position. Any summand meeting the positive position has value
one there and zero at the zero position, hence has the entire trace.
The remaining positive vector is private.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

namespace Arm

variable {G : Type} [AddCommGroup G] {A : Arm G} {u : Fin A.n → ℤ}

private theorem lift_atom (hu : A.Positive u) {v : Fin A.n → ℤ} (atom : Atom A.E v)
    (box : ∀ a, min 0 (u a) ≤ v a ∧ v a ≤ max 0 (u a)) : A.Lift v := by
  refine ⟨atom.ker, ?_, ?_⟩
  · intro a ha
    have lo := (le_min le_rfl (hu.pos a ha)).trans (box a).1
    have hi := (abs_le.mp (atom.unit a)).2
    omega
  · intro a ha
    have h := box a
    rw [hu.pins a ha] at h
    omega

/-- The private group also contains labels of nonbinary positive vectors
with zero trace, by decomposing them into binary private lifts. -/
theorem Positive.private_label (hu : A.Positive u) (zero : u ∘ A.σ = 0) :
    A.label u ∈ A.privateGroup := by
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization _ A.tu u hu.ker
  have eq : ∑ j, f j = u := by
    funext a
    rw [Finset.sum_apply]
    exact total a
  rw [← eq, map_sum]
  apply A.privateGroup.sum_mem
  intro j _
  refine AddSubgroup.subset_closure ⟨f j, lift_atom hu (atoms j) (box j), ?_, rfl⟩
  funext i
  change f j (A.σ i) = 0
  have h := box j (A.σ i)
  rw [show u (A.σ i) = 0 from congrFun zero i] at h
  omega

private theorem trace_of_hit {t s : Transfer} (root : Root t)
    (bal : s 0 + s 1 + s 2 = 0)
    (fit : ∀ j, min 0 (t j) ≤ s j ∧ s j ≤ max 0 (t j))
    {p r : Fin 3} (hp : t p = 1) (hr : t r = 0) (hit : s p ≠ 0) : s = t := by
  have one := fit p
  have zero := fit r
  rw [hp] at one
  rw [hr] at zero
  apply neg_injective
  apply root.opposite_of_entries hp hr
  · simp only [Pi.neg_apply]
    omega
  · rw [Pi.neg_apply]
    omega
  · rw [Pi.neg_apply]
    omega

theorem Positive.extract_trace (hu : A.Positive u) (small : Tiny (u ∘ A.σ)) :
    ∃ v, A.Lift v ∧ v ∘ A.σ = u ∘ A.σ ∧ A.Positive (u - v) := by
  by_cases zero : u ∘ A.σ = 0
  · refine ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, zero.symm, ?_⟩
    rwa [sub_zero]
  have root : Root (u ∘ A.σ) := ⟨small, A.balance u hu.ker, zero⟩
  obtain ⟨p, r, hp, hr⟩ := root.positions
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization _ A.tu u hu.ker
  have sum : ∑ j, f j (A.σ p) = 1 := (total _).trans hp
  obtain ⟨j, _, hit⟩ := exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
  have lift := lift_atom hu (atoms j) (box j)
  refine ⟨f j, lift, trace_of_hit root (A.balance _ lift.ker) (fun i ↦ box j (A.σ i))
    hp hr hit, ?_⟩
  refine ⟨by rw [mulVec_sub, hu.ker, lift.ker, sub_zero], ?_, ?_⟩
  · intro a ha
    have le := (box j a).2
    rw [max_eq_right (hu.pos a ha)] at le
    exact sub_nonneg.mpr le
  · intro a ha
    rw [Pi.sub_apply, hu.pins a ha, lift.pins a ha, sub_zero]

end Arm

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Composing labels and values on a quiet arm

Replace a positive lift of tiny trace by the binary lift carrying that
trace. The remainder contributes a private label and zero value. For
opposite traces the entire sum is already private.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Gain

theorem armComposition :
    open Finset in
    ∀ {G : Type} [AddCommGroup G] (A : Arm G), A.Quiet →
      ∀ u, A.Positive u → Tiny (u ∘ A.σ) →
      ∃ v, A.Lift v ∧ v ∘ A.σ = u ∘ A.σ ∧ A.label u - A.label v ∈ A.privateGroup ∧
        A.value v = A.value u := by
  intro G _ A quiet u hu tiny
  obtain ⟨v, lift, eq, rem⟩ := hu.extract_trace tiny
  have zero : (u - v) ∘ A.σ = 0 := by
    change u ∘ A.σ - v ∘ A.σ = 0
    rw [eq, sub_self]
  refine ⟨v, lift, eq, ?_, ?_⟩
  · rw [← map_sub]
    exact rem.private_label zero
  · have h := quiet _ rem zero
    rw [map_sub, sub_eq_zero] at h
    exact h.symm

namespace Arm

variable {G : Type} [AddCommGroup G] {A : Arm G} {t s : Transfer} {g h : G} {v w : ℤ}

theorem Lift.positive {u : Fin A.n → ℤ} (hu : A.Lift u) : A.Positive u := by
  refine ⟨hu.ker, fun a ha ↦ ?_, hu.pins⟩
  rcases hu.bits a ha with e | e <;> simp [e]

/-- The sum stays positive even when the supports overlap. -/
theorem Positive.add {u z : Fin A.n → ℤ} (hu : A.Positive u) (hz : A.Positive z) :
    A.Positive (u + z) := by
  refine ⟨by rw [mulVec_add, hu.ker, hz.ker, add_zero], ?_, ?_⟩
  · exact fun a ha ↦ add_nonneg (hu.pos a ha) (hz.pos a ha)
  · intro a ha
    rw [Pi.add_apply, hu.pins a ha, hz.pins a ha, add_zero]

/-- At a tiny sum of traces, the values add exactly and the labels add
modulo the private subgroup. -/
theorem Attains.add_tiny (left : A.Attains t g v) (right : A.Attains s h w)
    (quiet : A.Quiet) (tiny : Tiny (t + s)) :
    ∃ k, A.Attains (t + s) k (v + w) ∧ g + h - k ∈ A.privateGroup := by
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := left
  obtain ⟨y, hy, rfl, rfl, rfl⟩ := right
  obtain ⟨z, lift, eq, label, value⟩ := armComposition A quiet _ (hx.positive.add hy.positive) tiny
  rw [map_add] at label value
  exact ⟨_, ⟨z, lift, eq, rfl, value⟩, label⟩

/-- The sum of opposite tags is private on labels and zero on values. -/
theorem Attains.opposite (left : A.Attains t g v) (right : A.Attains (-t) h w)
    (quiet : A.Quiet) : g + h ∈ A.privateGroup ∧ v + w = 0 := by
  obtain ⟨x, hx, tx, rfl, rfl⟩ := left
  obtain ⟨y, hy, ty, rfl, rfl⟩ := right
  have zero : (x + y) ∘ A.σ = 0 := by
    change x ∘ A.σ + y ∘ A.σ = 0
    rw [tx, ty, add_neg_cancel]
  have pos := hx.positive.add hy.positive
  rw [← map_add, ← map_add]
  exact ⟨pos.private_label zero, quiet _ pos zero⟩

end Arm

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Forced values on a quiet arm

Opposite lifts have opposite values, as their sum is positive with
zero trace. Nonnegative multiples of either lift then provide a
cancelling trace for every signed coefficient.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable {t s : Transfer}

private theorem scale (hu : A.Positive u) (i : ℤ) (hi : 0 ≤ i) :
    A.Positive (i • u) := by
  refine ⟨by rw [mulVec_smul, hu.ker, smul_zero], ?_, ?_⟩
  · intro a ha
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hi (hu.pos a ha)
  · intro a ha
    rw [Pi.smul_apply, hu.pins _ ha, smul_zero]

theorem axis_value (quiet : A.Quiet) (pos : A.Can t) (neg : A.Can (-t)) :
    ∃ v : ℤ, (t = 0 → v = 0) ∧ ∀ i : ℤ,
      ∃ x, A.Positive x ∧ x ∘ A.σ = i • t ∧ A.value x = i * v := by
  obtain ⟨x, hx, tx⟩ := pos
  obtain ⟨y, hy, ty⟩ := neg
  have cancel : A.value x + A.value y = 0 := by
    rw [← map_add]
    apply quiet _ (hx.positive.add hy.positive)
    change x ∘ A.σ + y ∘ A.σ = 0
    rw [tx, ty, add_neg_cancel]
  refine ⟨A.value x, fun z ↦ quiet x hx.positive (tx.trans z), ?_⟩
  intro i
  rcases le_total 0 i with hi | hi
  · refine ⟨i • x, scale hx.positive i hi, ?_, ?_⟩
    · rw [← tx]
      rfl
    rw [map_zsmul, smul_eq_mul]
  refine ⟨(-i) • y, scale hy.positive _ (neg_nonneg.mpr hi), ?_, ?_⟩
  · change (-i) • (y ∘ A.σ) = _
    rw [ty, neg_smul, smul_neg, neg_neg]
  rw [map_zsmul, smul_eq_mul, show A.value y = -A.value x by omega, neg_mul_neg]

theorem forced (quiet : A.Quiet) (tp : A.Can t) (tn : A.Can (-t))
    (sp : A.Can s) (sn : A.Can (-s)) :
    ∃ v w : ℤ, (s = 0 → w = 0) ∧ ∀ i j : ℤ,
      ∀ x, A.Positive x → x ∘ A.σ = i • t + j • s → A.value x = i*v + j*w := by
  obtain ⟨v, _, left⟩ := axis_value quiet tp tn
  obtain ⟨w, wz, right⟩ := axis_value quiet sp sn
  refine ⟨v, w, wz, ?_⟩
  intro i j x hx tx
  obtain ⟨y, hy, ty, vy⟩ := left (-i)
  obtain ⟨z, hz, tz, vz⟩ := right (-j)
  have zero : (x + (y + z)) ∘ A.σ = 0 := by
    change x ∘ A.σ + (y ∘ A.σ + z ∘ A.σ) = 0
    rw [tx, ty, tz, neg_smul, neg_smul, ← neg_add, add_neg_cancel]
  have val := quiet _ (hx.add (hy.add hz)) zero
  rw [map_add, map_add, vy, vz, neg_mul, neg_mul] at val
  omega

end GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

/-!
# Independent selection of conformal moves between two binary lifts

Exact additivity of absolute mass puts each partial sum between zero
and the full displacement. The motion and its complement thus keep
binary coordinates binary and preserve every pin.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}

/-- Any subset of a conformal family can be applied at the initial
lift, and its negative can be applied at the final lift. -/
theorem moves (hu : A.Lift u) (hv : A.Lift v) :
    ∃ (m : ℕ) (f : Fin m → Fin A.n → ℤ), (∀ i, Atom A.E (f i)) ∧
      (∀ a, ∑ i, f i a = v a - u a) ∧
      (∀ a, ∑ i, |f i a| = |v a - u a|) ∧
      (∀ i a, min 0 (v a - u a) ≤ f i a ∧ f i a ≤ max 0 (v a - u a)) ∧
      ∀ S : Finset (Fin m), A.Lift (u + ∑ i ∈ S, f i) ∧ A.Lift (v - ∑ i ∈ S, f i) := by
  have ker : A.E *ᵥ (v - u) = 0 := by rw [mulVec_sub, hu.ker, hv.ker, sub_zero]
  obtain ⟨m, f, atoms, total, mass, box⟩ := atomization A.E A.tu (v - u) ker
  refine ⟨m, f, atoms, total, mass, box, ?_⟩
  intro S
  have fit (a) : min 0 (v a - u a) ≤ (∑ i ∈ S, f i) a ∧
      (∑ i ∈ S, f i) a ≤ max 0 (v a - u a) := by
    have signed := (sum_add_sum_compl S (fun i ↦ f i a)).trans (total a)
    have size := (sum_add_sum_compl S (fun i ↦ |f i a|)).trans (mass a)
    have bound := (add_le_add (abs_sum_le_sum_abs (fun i ↦ f i a) S)
      (abs_sum_le_sum_abs (fun i ↦ f i a) Sᶜ)).trans_eq size
    simp only [Finset.sum_apply, Pi.sub_apply, abs_eq_max_neg] at signed bound ⊢
    omega
  have bits (a) (ha : a ∈ A.F) :
      ((u + ∑ i ∈ S, f i) a = 0 ∨ (u + ∑ i ∈ S, f i) a = 1) ∧
      ((v - ∑ i ∈ S, f i) a = 0 ∨ (v - ∑ i ∈ S, f i) a = 1) := by
    have := fit a
    have := hu.bits a ha
    have := hv.bits a ha
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have pin (a) (ha : a ∈ A.J) : (∑ i ∈ S, f i) a = 0 := by
    have h := fit a
    simp only [hu.pins a ha, hv.pins a ha, sub_zero, min_self, max_self] at h
    exact le_antisymm h.2 h.1
  have zero : A.E *ᵥ (∑ i ∈ S, f i) = 0 := by
    rw [mulVec_sum, sum_eq_zero fun i _ ↦ (atoms i).ker]
  exact ⟨⟨by rw [mulVec_add, hu.ker, zero, add_zero], fun a ha ↦ (bits a ha).1,
      fun a ha ↦ by rw [Pi.add_apply, hu.pins a ha, pin a ha, add_zero]⟩,
    ⟨by rw [mulVec_sub, hv.ker, zero, sub_zero], fun a ha ↦ (bits a ha).2,
      fun a ha ↦ by rw [Pi.sub_apply, hv.pins a ha, pin a ha, sub_zero]⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

/-!
# Counting pure steps in a diagonal motion

At the positive position of a basis root a step contributes at most
one. If it contributes one, balance and nonnegativity at the second
basis position force the trace to be precisely the first root.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable {t s : Transfer} {m n : ℕ} {f : Fin n → Fin A.n → ℤ}

theorem root_of_hit (root : Root t) {a b : Fin 3} (ta : t a = 1) (tb : t b = 0)
    (tiny : Tiny s) (bal : s 0 + s 1 + s 2 = 0) (hit : s a = 1) (pos : 0 ≤ s b) :
    s = t := by
  have zero : s b = 0 := by
    have := (abs_le.mp (tiny 0)).1
    have := (abs_le.mp (tiny 1)).1
    have := (abs_le.mp (tiny 2)).1
    fin_cases a <;> fin_cases b <;> simp at ta tb hit pos ⊢ <;> omega
  apply neg_injective
  apply root.opposite_of_entries ta tb
  · simp only [Pi.neg_apply]
    omega
  · simp [hit]
  · simp [zero]

def hits (A : Arm G) (f : Fin n → Fin A.n → ℤ) (t : Transfer) :=
  univ.filter fun i ↦ f i ∘ A.σ = t

private theorem many (root : Root t) {a b : Fin 3} (ta : t a = 1) (tb : t b = 0)
    (atom : ∀ i, Atom A.E (f i)) (sum : ∑ i, f i (A.σ a) = (m : ℤ))
    (pos : ∀ i, 0 ≤ f i (A.σ b)) : m ≤ (hits A f t).card := by
  have le (i) : f i (A.σ a) ≤ if f i ∘ A.σ = t then 1 else 0 := by
    have hi := (abs_le.mp ((atom i).unit (A.σ a))).2
    split
    · exact hi
    rename_i miss
    have ne : f i (A.σ a) ≠ 1 := fun h ↦ miss
      (root_of_hit (s := f i ∘ A.σ) root ta tb (fun j ↦ (atom i).unit (A.σ j))
        (A.balance _ (atom i).ker) h (pos i))
    omega
  have count := sum_le_sum (s := univ) fun i _ ↦ le i
  rw [sum] at count
  simpa [← sum_filter, hits] using count

theorem counts (basis : RootBasis t s) (atom : ∀ i, Atom A.E (f i))
    (total : ∀ a, ∑ i, f i a = v a - u a)
    (box : ∀ i a, min 0 (v a - u a) ≤ f i a ∧ f i a ≤ max 0 (v a - u a))
    (trace : v ∘ A.σ - u ∘ A.σ = (m : ℤ) • (t + s)) :
    m ≤ (hits A f t).card ∧ (s = 0 ∨ m ≤ (hits A f s).card) := by
  obtain ⟨rt, rs, a, b, _, ta, tb, sa, sb⟩ := basis
  have da : v (A.σ a) - u (A.σ a) = (m : ℤ) := by
    simpa [ta, sa] using congrFun trace a
  have db : v (A.σ b) - u (A.σ b) = (m : ℤ) * s b := by
    simpa [tb] using congrFun trace b
  have nonneg (i j) (h : 0 ≤ v (A.σ j) - u (A.σ j)) : 0 ≤ f i (A.σ j) :=
    (le_min le_rfl h).trans (box i _).1
  constructor
  · refine many rt ta tb atom ((total _).trans da) (fun i ↦ nonneg i b ?_)
    rw [db]
    rcases sb with rfl | one
    · simp
    rw [one, mul_one]
    exact Nat.cast_nonneg _
  by_cases z : s = 0
  · exact Or.inl z
  rw [sb.resolve_left z, mul_one] at db
  exact Or.inr (many (rs.resolve_left z) (sb.resolve_left z) sa atom ((total _).trans db)
    (fun i ↦ nonneg i a (da.symm ▸ Nat.cast_nonneg m)))

end GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

/-!
# Homogeneous pools of moves

A pigeonhole argument provides one label per active direction. The
two directions use disjoint move indices, so the counts can vary
independently after the labels have been fixed.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable [Fintype G] {t s : Transfer} {m n q : ℕ} {f : Fin n → Fin A.n → ℤ}

theorem pool (many : t = 0 ∨ m ≤ (hits A f t).card)
    (size : Fintype.card G * q ≤ m) :
    ∃ a : G, (t = 0 → a = 0) ∧ ∀ i ≤ q, ∃ S ⊆ hits A f t,
      (∑ r ∈ S, f r) ∘ A.σ = (i : ℤ) • t ∧ A.label (∑ r ∈ S, f r) = (i : ℤ) • a := by
  classical
  by_cases z : t = 0
  · refine ⟨0, fun _ ↦ rfl, fun i _ ↦ ⟨∅, empty_subset _, ?_, ?_⟩⟩ <;> simp [z]
  obtain ⟨a, _, ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := hits A f t) (t := univ) (f := fun r ↦ A.label (f r)) (n := q)
    (fun _ _ ↦ mem_univ _) univ_nonempty
    (by rw [card_univ]; exact size.trans (many.resolve_left z))
  refine ⟨a, fun ht ↦ (z ht).elim, ?_⟩
  intro i hi
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq (hi.trans ha)
  have inHits : S ⊆ hits A f t := sub.trans (filter_subset _ _)
  refine ⟨S, inHits, ?_, ?_⟩
  · funext j
    have pure (r) (hr : r ∈ S) : f r (A.σ j) = t j :=
      congrFun (mem_filter.mp (inHits hr)).2 j
    rw [Function.comp_apply, Finset.sum_apply, sum_congr rfl pure, sum_const,
      card, Pi.smul_apply, Nat.cast_smul_eq_nsmul]
  · have same (r) (hr : r ∈ S) : A.label (f r) = a := (mem_filter.mp (sub hr)).2
    rw [map_sum, sum_congr rfl same, sum_const, card, Nat.cast_smul_eq_nsmul]

theorem rectangle (basis : RootBasis t s) (hu : A.Lift u) (hv : A.Lift v)
    (trace : v ∘ A.σ - u ∘ A.σ = (m : ℤ) • (t + s)) (size : Fintype.card G * q ≤ m) :
    ∃ a b : G, (s = 0 → b = 0) ∧ ∀ i ≤ q, ∀ j ≤ q,
      ∃ z, A.Lift (u + z) ∧ A.Lift (v - z) ∧
        z ∘ A.σ = (i : ℤ) • t + (j : ℤ) • s ∧ A.label z = (i : ℤ) • a + (j : ℤ) • b := by
  obtain ⟨l, f, atoms, total, _, box, move⟩ := moves (A := A) hu hv
  obtain ⟨ct, cs⟩ := counts (A := A) basis atoms total box trace
  obtain ⟨a, _, left⟩ := pool (A := A) (f := f) (t := t) (Or.inr ct) size
  obtain ⟨b, bz, right⟩ := pool (A := A) cs size
  refine ⟨a, b, bz, ?_⟩
  intro i hi j hj
  obtain ⟨S, hs, ts, ls⟩ := left i hi
  obtain ⟨T, ht, tt, lt⟩ := right j hj
  have disj : Disjoint S T := by
    obtain ⟨p, _, _, one, _, zero, _⟩ := basis.2.2
    refine disjoint_left.mpr fun r hr hr' ↦ ?_
    have eq := congrFun (((mem_filter.mp (hs hr)).2).symm.trans (mem_filter.mp (ht hr')).2) p
    omega
  refine ⟨_, (move (S ∪ T)).1, (move (S ∪ T)).2, ?_, ?_⟩
  · rw [sum_union disj, ← ts, ← tt]
    rfl
  · rw [sum_union disj, map_add, ls, lt]

end GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

/-!
# Linear labels from a shifted starting point

Use a common displacement K annihilating the label group. First take
K steps backwards on each axis from zero. Starting there, the two
pools in a new motion supply K+i and K+j forward steps, with labels
independent of the requested coefficients.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable [Fintype G] {t s : Transfer} {m K J : ℕ}

theorem start (basis : RootBasis t s) (neg : A.Can (-(m : ℤ) • (t + s)))
    (size : Fintype.card G * K ≤ m) (kill : ∀ a : G, (K : ℤ) • a = 0) :
    ∃ x, A.Lift x ∧ x ∘ A.σ = -(K : ℤ) • (t + s) ∧ A.label x = 0 := by
  obtain ⟨u, hu, tu⟩ := neg
  have zero : A.Lift 0 := ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩
  have trace : (0 : Fin A.n → ℤ) ∘ A.σ - u ∘ A.σ = (m : ℤ) • (t + s) := by
    rw [tu, neg_smul]
    change 0 - _ = _
    rw [zero_sub, neg_neg]
  obtain ⟨a, b, _, pool⟩ := rectangle (A := A) basis hu zero trace size
  obtain ⟨z, _, lift, tz, lz⟩ := pool K le_rfl K le_rfl
  refine ⟨0 - z, lift, ?_, ?_⟩
  · rw [zero_sub, neg_smul, smul_add, ← tz]
    rfl
  · rw [map_sub, map_zero, lz, kill, kill, add_zero, sub_zero]

theorem signed_labels (basis : RootBasis t s) (high : A.High m (t + s))
    (size : Fintype.card G * (K + J) ≤ m) (enough : J ≤ K)
    (kill : ∀ a : G, (K : ℤ) • a = 0) :
    ∃ a b : G, (s = 0 → b = 0) ∧ ∀ i j : ℤ, |i| ≤ J → |j| ≤ J →
      ∃ x, A.Lift x ∧ x ∘ A.σ = i • t + j • s ∧ A.label x = i • a + j • b := by
  obtain ⟨x, hx, tx, lx⟩ := start basis high.2
    ((Nat.mul_le_mul_left _ (Nat.le_add_right K J)).trans size) kill
  obtain ⟨y, hy, ty⟩ := high.1
  have trace : y ∘ A.σ - x ∘ A.σ = ((m + K : ℕ) : ℤ) • (t + s) := by
    rw [tx, ty, neg_smul, sub_neg_eq_add, Nat.cast_add, add_smul]
  obtain ⟨a, b, bz, pool⟩ := rectangle (A := A) basis hx hy trace
    (size.trans (Nat.le_add_right m K))
  refine ⟨a, b, bz, ?_⟩
  intro i j hi hj
  have shift (r : ℤ) (hr : |r| ≤ J) :
      (K + r : ℤ).toNat ≤ K + J ∧ ((K + r : ℤ).toNat : ℤ) = K + r := by
    have := abs_le.mp hr
    omega
  obtain ⟨z, lift, _, tz, lz⟩ := pool _ (shift i hi).1 _ (shift j hj).1
  rw [(shift i hi).2, (shift j hj).2, add_smul, add_smul] at tz lz
  refine ⟨x + z, lift, ?_, ?_⟩
  · change x ∘ A.σ + z ∘ A.σ = _
    rw [tx, tz, neg_smul, smul_add]
    abel
  · rw [map_add, lx, lz, kill, kill, zero_add, zero_add, zero_add]

end GroupOptimization.DeltaModularIP.Shared.Packing.HighMotion

/-!
# Linear labels and values for high motions

Use the budget J+1 so the signed square always includes unit traces.
The initial shift is a multiple of the group order, and the diagonal
length is fixed before the group and the arm are specified.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

/-- A large symmetric interval of available diagonal motions makes
all bounded basis coefficients realizable with linear labels. -/
theorem highLabels :
    open Finset Matrix Gain in
    ∀ (g J : ℕ), 0 < g → ∃ m : ℕ, 2*J ≤ m ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
        ∀ (A : Arm G) (t s : Transfer), A.Quiet → RootBasis t s → A.High m (t+s) →
        ∃ (a b : G) (v w : ℤ), (s = 0 → b = 0 ∧ w = 0) ∧
          ∀ i j : ℤ, |i| ≤ J → |j| ≤ J →
            A.Attains (i • t + j • s) (i • a + j • b) (i*v + j*w) := by
  intro g J hg
  let m := g * ((J+1)*g + (J+1))
  have enough : J+1 ≤ (J+1)*g := Nat.le_mul_of_pos_right _ hg
  have bound : (J+1)*g + (J+1) ≤ m := Nat.le_mul_of_pos_left _ hg
  refine ⟨m, by omega, ?_⟩
  intro G _ _ card A t s quiet basis high
  let K := (J+1) * Fintype.card G
  have size : Fintype.card G * (K + (J+1)) ≤ m :=
    Nat.mul_le_mul card (Nat.add_le_add_right (Nat.mul_le_mul_left _ card) _)
  have kill (a : G) : (K : ℤ) • a = 0 := by
    unfold K
    rw [Nat.cast_smul_eq_nsmul, mul_smul, card_nsmul_eq_zero, smul_zero]
  obtain ⟨a, b, bz, labels⟩ := HighMotion.signed_labels basis high size
    (Nat.le_mul_of_pos_right _ Fintype.card_pos) kill
  have can (i j : ℤ) (hi : |i| ≤ ((J + 1 : ℕ) : ℤ)) (hj : |j| ≤ ((J + 1 : ℕ) : ℤ)) :
      A.Can (i • t + j • s) := by
    obtain ⟨x, lift, trace, _⟩ := labels i j hi hj
    exact ⟨x, lift, trace⟩
  have zero : |(0 : ℤ)| ≤ ((J + 1 : ℕ) : ℤ) := by rw [abs_zero]; exact Nat.cast_nonneg _
  have one : |(1 : ℤ)| ≤ ((J + 1 : ℕ) : ℤ) := by simp
  have neg : |(-1 : ℤ)| ≤ ((J + 1 : ℕ) : ℤ) := by simp
  have tp : A.Can t := by simpa using can 1 0 one zero
  have tn : A.Can (-t) := by simpa using can (-1) 0 neg zero
  have sp : A.Can s := by simpa using can 0 1 zero one
  have sn : A.Can (-s) := by simpa using can 0 (-1) zero neg
  obtain ⟨v, w, wz, val⟩ := HighMotion.forced quiet tp tn sp sn
  refine ⟨a, b, v, w, fun z ↦ ⟨bz z, wz z⟩, ?_⟩
  intro i j hi hj
  obtain ⟨x, lift, trace, label⟩ := labels i j (by omega) (by omega)
  exact ⟨x, lift, trace, label, val i j x lift.positive trace⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Selecting a prescribed number of root moves

The displacement from a tiny trace to m copies of a root differs
from that multiple by at most one in each entry. Applying the opposite
root count with no excluded positions leaves at least m − 2 moves
of the required type. Selecting any subset preserves both lifts.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain

theorem Root.neg {t : Transfer} (ht : Root t) : Root (-t) := by
  refine ⟨fun i ↦ ?_, ?_, neg_ne_zero.mpr ht.2.2⟩
  · simpa using ht.1 i
  simp only [Pi.neg_apply, ← neg_add, ht.2.1, neg_zero]

namespace MixedLabels

variable {G : Type} [AddCommGroup G] {A : Arm G} {m i : ℕ}
  {t s : Transfer} {x u : Fin A.n → ℤ}

theorem select_moves (ht : Root t) (hs : Tiny s) (hi : i + 2 ≤ m)
    (hx : A.Lift x) (tx : x ∘ A.σ = s) (hu : A.Lift u) (tu : u ∘ A.σ = (m : ℤ) • t) :
    ∃ z, A.Lift (x + z) ∧ A.Lift (u - z) ∧ z ∘ A.σ = (i : ℤ) • t := by
  obtain ⟨l, f, atoms, total, mass, _, move⟩ := HighMotion.moves (A := A) hx hu
  have close (j) : |((∑ r, f r (A.σ j) : ℤ) : ℝ) + (m : ℝ) * ((-t) j : ℝ)| ≤ 1 := by
    have ux : u (A.σ j) = (m : ℤ) * t j := congrFun tu j
    have xx : x (A.σ j) = s j := congrFun tx j
    rw [total, ux, xx, Pi.neg_apply]
    push_cast
    rw [show (m : ℝ) * t j - s j + m * -(t j : ℝ) = -(s j : ℝ) by ring, abs_neg]
    exact_mod_cast hs j
  have count := rootCount f A.σ ∅ (-t) 1 m ht.neg zero_le_one
    (fun r j ↦ (atoms r).unit (A.σ j)) (fun r ↦ A.balance _ (atoms r).ker)
    (fun a ↦ by rw [total, mass]) close (by simp)
  let C := opposite f A.σ ∅ (-t)
  have enough : m ≤ 2 + C.card := by
    simp only [card_empty, Nat.cast_zero, zero_add, mul_one] at count
    exact_mod_cast count
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (show i ≤ C.card by omega)
  refine ⟨_, (move S).1, (move S).2, ?_⟩
  have pure (r) (hr : r ∈ S) : f r ∘ A.σ = t := by
    simpa using (mem_filter.mp (sub hr)).2.1
  funext j
  change (∑ r ∈ S, f r) (A.σ j) = ((i : ℤ) • t) j
  have entry (r) (hr : r ∈ S) : f r (A.σ j) = t j := congrFun (pure r hr) j
  rw [Finset.sum_apply, sum_congr rfl entry, sum_const, size,
    Pi.smul_apply, Nat.cast_smul_eq_nsmul]

end MixedLabels
end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Mixed labels on a quiet arm

Select a displacement from a tiny lift towards the high endpoint.
Replacing that displacement at the endpoint by the prescribed lift of
the same trace gives a positive vector. Add the same opposite lift to
both endpoint vectors to compare their values and private label classes.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Gain

namespace MixedLabels

variable {G : Type} [AddCommGroup G] {A : Arm G} {m : ℕ}
  {t s : Transfer} {a b : G} {v w : ℤ}

/-- Replacing a displacement by a positive lift with the same trace
does not change its value or its label modulo the private subgroup. -/
private theorem compare (quiet : A.Quiet) {u z y r : Fin A.n → ℤ}
    (hu : A.Lift u) (rest : A.Lift (u - z)) (hy : A.Lift y) (hr : A.Lift r)
    (cancel : u ∘ A.σ + r ∘ A.σ = 0) (eq : z ∘ A.σ = y ∘ A.σ) :
    A.value z = A.value y ∧ A.label z - A.label y ∈ A.privateGroup := by
  have pos := hu.positive.add hr.positive
  have alt := (rest.positive.add hy.positive).add hr.positive
  have zero : (u + r) ∘ A.σ = 0 := cancel
  have other : (u - z + y + r) ∘ A.σ = 0 := by
    change u ∘ A.σ - z ∘ A.σ + y ∘ A.σ + r ∘ A.σ = 0
    rw [eq, sub_add_cancel, cancel]
  constructor
  · have first := quiet _ pos zero
    have second := quiet _ alt other
    simp only [map_add, map_sub] at first second
    omega
  · have diff := A.privateGroup.sub_mem (pos.private_label zero) (alt.private_label other)
    rw [← map_sub, show u + r - (u - z + y + r) = z - y by abel, map_sub] at diff
    exact diff

theorem natural (quiet : A.Quiet) (ht : Root t) (high : A.High m t) (hs : Tiny s)
    {i : ℕ} (hi : i + 2 ≤ m) (left : A.Attains s a v) (right : A.Attains ((i : ℤ) • t) b w) :
    ∃ c, A.Attains (s + (i : ℤ) • t) c (v + w) ∧ c - (a + b) ∈ A.privateGroup := by
  obtain ⟨x, hx, tx, rfl, rfl⟩ := left
  obtain ⟨y, hy, ty, rfl, rfl⟩ := right
  obtain ⟨⟨u, hu, tu⟩, ⟨r, hr, tr⟩⟩ := high
  obtain ⟨z, lift, rest, tz⟩ := select_moves ht hs hi hx tx hu tu
  have cancel : u ∘ A.σ + r ∘ A.σ = 0 := by rw [tu, tr, neg_smul, add_neg_cancel]
  obtain ⟨value, label⟩ := compare quiet hu rest hy hr cancel (tz.trans ty.symm)
  refine ⟨A.label (x + z), ⟨x + z, lift, ?_, rfl, by rw [map_add, value]⟩, ?_⟩
  · change x ∘ A.σ + z ∘ A.σ = _
    rw [tx, tz]
  rw [map_add, add_sub_add_left_eq_sub]
  exact label

end MixedLabels

theorem mixedLabels :
    ∀ {G : Type} [AddCommGroup G] (A : Arm G), A.Quiet →
      ∀ (m : ℕ) (t s : Transfer), Root t → A.High m t → Tiny s →
      ∀ (i : ℤ), |i| + 2 ≤ (m : ℤ) → ∀ (a b : G) (v w : ℤ),
        A.Attains s a v → A.Attains (i • t) b w →
        ∃ c, A.Attains (s + i • t) c (v+w) ∧ c - (a+b) ∈ A.privateGroup := by
  intro G _ A quiet m t s ht high hs i hi a b v w left right
  by_cases pos : 0 ≤ i
  · rw [abs_of_nonneg pos] at hi
    lift i to ℕ using pos
    exact MixedLabels.natural quiet ht high hs (by omega) left right
  rw [abs_of_neg (lt_of_not_ge pos)] at hi
  have rev : A.High m (-t) := by
    constructor
    · rw [smul_neg, ← neg_smul]
      exact high.2
    rw [neg_smul, smul_neg, neg_neg]
    exact high.1
  have eq : i • t = ((-i).toNat : ℤ) • (-t) := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -i), neg_smul, smul_neg, neg_neg]
  rw [eq] at right ⊢
  exact MixedLabels.natural quiet ht.neg rev hs (by omega) left right

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Choosing axes for the high directions

Use the zero position of a root to identify its line. A second zero
position gives a second line, and changing signs makes each direction
read one at the other line's zero position.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Motions

open Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {m r J : ℕ}

structure Frame (A : Arm G) (m : ℕ) where
  t : Transfer
  s : Transfer
  a : Fin 3
  b : Fin 3
  rt : Root t
  rs : s = 0 ∨ Root s
  ht : A.High m t
  hs : A.High m s
  ne : a ≠ b
  ta : t a = 1
  tb : t b = 0
  sa : s a = 0
  sb : s = 0 ∨ s b = 1
  restrict : s = 0 → ∀ x, Root x → A.High m x → x b = 0

theorem zero_attains (A : Arm G) : A.Attains 0 0 0 :=
  ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, rfl, map_zero _, map_zero _⟩

private theorem high_zero : A.High m 0 := by
  obtain ⟨u, hu, tu, _⟩ := zero_attains A
  constructor <;> rw [smul_zero] <;> exact ⟨u, hu, tu⟩

private theorem vanish {x : Transfer} (bal : x 0 + x 1 + x 2 = 0)
    {a b : Fin 3} (ne : a ≠ b) (ha : x a = 0) (hb : x b = 0) : x = 0 := by
  have all : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    fin_cases a <;> fin_cases b <;> simp at ne ha hb <;> omega
  funext j
  fin_cases j <;> simp [all.1, all.2.1, all.2.2]

private theorem orient {t : Transfer} (root : Root t) (high : A.High m t)
    {a b : Fin 3} (ne : a ≠ b) (zero : t b = 0) :
    ∃ x, Root x ∧ A.High m x ∧ x a = 1 ∧ x b = 0 := by
  have nz : t a ≠ 0 := fun h ↦ root.2.2 (vanish root.2.1 ne h zero)
  by_cases one : t a = 1
  · exact ⟨t, root, high, one, zero⟩
  refine ⟨-t, root.neg, ⟨?_, ?_⟩, ?_, by simp [zero]⟩
  · rw [smul_neg, ← neg_smul]
    exact high.2
  · rw [neg_smul, smul_neg, neg_neg]
    exact high.1
  rw [Pi.neg_apply]
  have := abs_le.mp (root.1 a)
  omega

theorem frame {t : Transfer} (root : Root t) (high : A.High m t) :
    Nonempty (Frame A m) := by
  obtain ⟨p, b, tp, tb⟩ := root.positions
  by_cases single : ∀ x, Root x → A.High m x → x b = 0
  · have ne : p ≠ b := by rintro rfl; omega
    exact ⟨⟨t, 0, p, b, root, Or.inl rfl, high, high_zero, ne, tp, tb, rfl,
      Or.inl rfl, fun _ ↦ single⟩⟩
  push Not at single
  obtain ⟨s, rs, hs, nz⟩ := single
  obtain ⟨_, a, _, sa⟩ := rs.positions
  have ne : a ≠ b := fun e ↦ nz (e ▸ sa)
  obtain ⟨x, rx, hx, xa, xb⟩ := orient root high ne tb
  obtain ⟨y, ry, hy, yb, ya⟩ := orient rs hs ne.symm sa
  exact ⟨⟨x, y, a, b, rx, Or.inr ry, hx, hy, ne, xa, xb, ya, Or.inr yb,
    fun z ↦ (ry.2.2 z).elim⟩⟩

namespace Frame

variable (D : Frame A m)

theorem basis : RootBasis D.t D.s :=
  ⟨D.rt, D.rs, D.a, D.b, D.ne, D.ta, D.tb, D.sa, D.sb⟩

def space : AddSubgroup Transfer where
  carrier := {x | x 0 + x 1 + x 2 = 0 ∧ (D.s = 0 → x D.b = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, sx⟩ ⟨hy, sy⟩
    exact ⟨by simp only [Pi.add_apply]; omega, fun z ↦ by simp [sx z, sy z]⟩
  neg_mem' := by
    rintro x ⟨hx, sx⟩
    exact ⟨by simp only [Pi.neg_apply]; omega, fun z ↦ by simp [sx z]⟩

theorem capture (x : Transfer) (root : Root x) (high : A.High m x) : x ∈ D.space :=
  ⟨root.2.1, fun z ↦ D.restrict z x root high⟩

theorem expand {x : Transfer} (hx : x ∈ D.space) :
    x D.a • D.t + x D.b • D.s = x := by
  have ht := D.capture D.t D.rt D.ht
  have hs : D.s ∈ D.space := by
    rcases D.rs with z | root
    · rw [z]
      exact D.space.zero_mem
    exact D.capture D.s root D.hs
  have diff := D.space.sub_mem (D.space.add_mem
    (D.space.zsmul_mem ht (x D.a)) (D.space.zsmul_mem hs (x D.b))) hx
  apply sub_eq_zero.mp
  apply vanish diff.1 D.ne
  · simp [D.ta, D.sa]
  rcases D.sb with z | one
  · simp [hx.2 z, D.tb]
  simp [D.tb, one]

end Frame

end GroupOptimization.DeltaModularIP.Shared.Packing.Motions

/-!
# Midpoint lifts and the price homomorphism

The two signed midpoints supply a reversible diagonal motion. On its
box, basis labels and values extend by evaluation at the two chosen
positions. The same formula works when the second axis is zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Motions

open Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {m r J : ℕ}

private theorem midpoint {x y z : Transfer} (hx : A.Can x) (hy : A.Can y)
    (sum : x + y = (2 : ℤ) • z) : A.Can z := by
  obtain ⟨u, hu, tx⟩ := hx
  obtain ⟨v, hv, ty⟩ := hy
  rw [← tx, ← ty] at sum
  obtain ⟨w, _, lift, _, _, trace, _⟩ :=
    Gain.ArmRounding.midpoint armRounding A.σ A.tu A.full hu hv sum
  exact ⟨w, lift, trace⟩

theorem diagonal {t s : Transfer} (ht : A.High (2*r) t) (hs : A.High (2*r) s) :
    A.High r (t+s) := by
  constructor
  · apply midpoint ht.1 hs.1
    rw [Nat.cast_mul, Nat.cast_ofNat, ← smul_add, mul_smul]
  apply midpoint ht.2 hs.2
  rw [Nat.cast_mul, Nat.cast_ofNat, ← smul_add, neg_smul, mul_smul, neg_smul, smul_neg]

namespace Frame

variable (D : Frame A m) (a b : G) (v w : ℤ)

def price : Transfer →+ Tag G where
  toFun x := (x D.a • a + x D.b • b, x D.a * v + x D.b * w)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Pi.add_apply, add_smul, add_mul, Prod.fst_add, Prod.snd_add] <;> abel

theorem linear
    (att : ∀ i j : ℤ, |i| ≤ ((2*J+2 : ℕ) : ℤ) → |j| ≤ ((2*J+2 : ℕ) : ℤ) →
      A.Attains (i • D.t + j • D.s) (i • a + j • b) (i*v + j*w))
    (x : Transfer) (hx : x ∈ D.space) (box : Box (2*J+2) x) :
    A.Attains x (D.price a b v w x).1 (D.price a b v w x).2 := by
  have h := att _ _ (box D.a) (box D.b)
  rw [D.expand hx] at h
  exact h

end Frame

end GroupOptimization.DeltaModularIP.Shared.Packing.Motions

/-!
# Mixing small transfers with priced motions

When the small transfer is in the space, compare its actual tag with
the quoted tag by adding the opposite motion. In the single-line case,
the mixed-label lemma also allows small transfers off the line.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Motions

open Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {m r J : ℕ}

private theorem inside (quiet : A.Quiet) (H : AddSubgroup Transfer) (p : Transfer →+ Tag G)
    (linear : ∀ x ∈ H, Box (2*J+2) x → A.Attains x (p x).1 (p x).2)
    {s x : Transfer} {a : G} {v : ℤ} (hs : s ∈ H) (tiny : Tiny s) (low : A.Attains s a v)
    (hx : x ∈ H) (box : Box J x) :
    ∃ c, A.Attains (s+x) c (v + (p x).2) ∧ c - (a + (p x).1) ∈ A.privateGroup := by
  have neg : Box (2*J+2) (-s) := by
    intro i
    rw [Pi.neg_apply, abs_neg]
    exact (tiny i).trans (by omega)
  have sum : Box (2*J+2) (s + x) := by
    intro i
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (tiny i) (box i)).trans (by omega))
  obtain ⟨label, val⟩ := low.opposite (linear _ (H.neg_mem hs) neg) quiet
  rw [map_neg, Prod.fst_neg, ← sub_eq_add_neg] at label
  rw [map_neg, Prod.snd_neg] at val
  have att := linear _ (H.add_mem hs hx) sum
  rw [map_add, Prod.fst_add, Prod.snd_add] at att
  refine ⟨(p s).1 + (p x).1, ?_, ?_⟩
  · rw [show v = (p s).2 by omega]
    exact att
  rw [add_sub_add_right_eq_sub, ← neg_sub]
  exact A.privateGroup.neg_mem label

theorem Frame.make (D : Frame A m) (quiet : A.Quiet) (large : J + 2 ≤ m)
    (p : Transfer →+ Tag G)
    (linear : ∀ x ∈ D.space, Box (2*J+2) x → A.Attains x (p x).1 (p x).2) :
    Nonempty (Motion A m J) := by
  refine ⟨⟨D.space, p, D.capture, linear, ?_⟩⟩
  intro s a v tiny low x hx box
  by_cases z : D.s = 0
  · have expand : x D.a • D.t = x := by simpa [z] using D.expand hx
    have size : |x D.a| + 2 ≤ (m : ℤ) := by
      have := box D.a
      omega
    have big : Box (2*J+2) x := fun i ↦ (box i).trans (by omega)
    have lift : A.Attains (x D.a • D.t) (p x).1 (p x).2 := by
      rw [expand]
      exact linear x hx big
    simpa only [expand] using mixedLabels A quiet m D.t s D.rt D.ht tiny (x D.a)
      size _ _ _ _ low lift
  have hs : s ∈ D.space := by
    obtain ⟨u, hu, rfl, _⟩ := low
    exact ⟨A.balance u hu.ker, fun e ↦ (z e).elim⟩
  exact inside quiet D.space p linear hs tiny low hx box

end GroupOptimization.DeltaModularIP.Shared.Packing.Motions

/-!
# Uniform high motions

With no reversible high root, use the zero subgroup. Otherwise choose
one or two axes, halve the prescribed length by midpoint rounding,
and read off the linear tags supplied on the resulting diagonal.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

namespace Motions

variable {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}

theorem trivial (none : ¬ ∃ t, Root t ∧ A.High m t) :
    Nonempty (Motion A m J) := by
  refine ⟨⟨⊥, 0, fun t rt ht ↦ (none ⟨t, rt, ht⟩).elim, ?_, ?_⟩⟩
  · intro x hx _
    rw [show x = 0 from hx]
    exact zero_attains A
  intro s a v _ low x hx _
  rw [show x = 0 from hx]
  refine ⟨a, ?_, ?_⟩
  · simpa using low
  simp

end Motions

theorem motions :
    ∀ g J : ℕ, 0 < g → ∃ m : ℕ, 0 < m ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
        ∀ A : Arm G, A.Quiet → Nonempty (Motion A m J) := by
  intro g J hg
  obtain ⟨r, bound, labels⟩ := highLabels g (2*J+2) hg
  refine ⟨2*r, by omega, ?_⟩
  intro G _ _ card A quiet
  by_cases active : ∃ t, Root t ∧ A.High (2*r) t
  · obtain ⟨t, rt, ht⟩ := active
    obtain ⟨D⟩ := Motions.frame rt ht
    obtain ⟨a, b, v, w, _, att⟩ := labels card A D.t D.s quiet D.basis
      (Motions.diagonal D.ht D.hs)
    exact D.make quiet (by omega) (D.price a b v w) (D.linear a b v w att)
  exact Motions.trivial active

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Allowed scalar values and paid unit transfers

A paid coordinate can have only one nonzero allowed ternary sign.
Index only these coordinates, so a type replacement always supplies
an allowed sign. Free coordinates need no index at all.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

variable {a c r : ℕ}

/-- The allowable values at an individual matrix column contain zero
and are closed under addition. -/
structure Rules (a : ℕ) where
  ok : Fin a → ℤ → Prop
  zero : ∀ j, ok j 0
  add : ∀ j x y, ok j x → ok j y → ok j (x + y)

namespace Rules

variable {U : Rules a}

def Cost (U : Rules a) (j : Fin a) (x : ℤ) : Prop :=
  |x| ≤ 1 ∧ U.ok j x ∧ ¬ U.ok j (-x)

theorem Cost.ne {j : Fin a} {x : ℤ} (h : U.Cost j x) : x ≠ 0 := by
  rintro rfl
  exact h.2.2 (by rw [neg_zero]; exact h.2.1)

theorem Cost.unique {j : Fin a} {x y : ℤ} (h : U.Cost j x)
    (hy : |y| ≤ 1) (ok : U.ok j y) (ne : y ≠ 0) : y = x := by
  have he : y ≠ -x := fun e ↦ h.2.2 (e ▸ ok)
  have := abs_le.mp h.1
  have := abs_le.mp hy
  have := h.ne
  omega

abbrev Token (U : Rules a) := {j : Fin a // ∃ z, U.Cost j z}

def sign (U : Rules a) (t : U.Token) : ℤ := t.property.choose

theorem cost (U : Rules a) (t : U.Token) : U.Cost t.val (U.sign t) := t.property.choose_spec

/-- A permitted ternary value whose cost, if any, is charged inside S. -/
def Fits (e : Fin c ≃ U.Token) (S : Finset (Fin c)) (j : Fin a) (z : ℤ) : Prop :=
  |z| ≤ 1 ∧ U.ok j z ∧ (¬ U.ok j (-z) → ∃ t ∈ S, (e t).val = j)

/-- The packing family indexed by sets of paid columns. -/
def Admits (A : Matrix (Fin r) (Fin a) ℤ) (e : Fin c ≃ U.Token) (S : Finset (Fin c)) : Prop :=
  ∃ z : Fin a → ℤ, A *ᵥ z = 0 ∧ (∀ j, Fits e S j (z j)) ∧ ∃ j, ¬ U.ok j (-z j)

theorem fits_zero (e : Fin c ≃ U.Token) (S : Finset (Fin c)) (j : Fin a) : Fits e S j 0 :=
  ⟨by simp, U.zero j, fun hn ↦ (hn (by rw [neg_zero]; exact U.zero j)).elim⟩

theorem fits_single {e : Fin c ≃ U.Token} {S : Finset (Fin c)} {j : Fin a} {z : ℤ}
    (h : Fits e S j z) (l : Fin a) : Fits e S l ((Pi.single j z : Fin a → ℤ) l) := by
  by_cases hj : l = j
  · subst l
    simpa using h
  rw [Pi.single_eq_of_ne hj]
  exact fits_zero e S l

end Rules

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

end

/-!
# Scalar coordinates of a matrix bag

Shortness makes every nonempty slot a singleton. Disjointness and
coverage then associate one slot to each column. Transport the
allowed transfers through the padded singleton trace.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

open Assembly Rules

variable {I : Type} {a n r c K : ℕ} {P : (Fin n → ℝ) → Prop}
    {D : Ports I a n} {A : Matrix (Fin r) (Fin a) ℤ}

def pad : ℤ →+ Transfer where
  toFun x := ![x, -x, 0]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]

theorem tiny_pad {x : ℤ} (hx : |x| ≤ 1) : Tiny (pad x) := by
  change Tiny ![x, -x, 0]
  intro i
  fin_cases i <;> simp [hx]

structure Slots (D : Ports I a n) where
  owner : Fin a → I
  read : ∀ z j, D.read z (owner j) = pad (z j)
  all : ∀ i, (∀ z, D.read z i = 0) ∨ ∃ j, owner j = i
  rules : Rules a
  ok : ∀ j x, rules.ok j x ↔ D.allow (owner j) (pad x)

theorem slots (v : D.Valid (.matrix r A) K P) : Nonempty (Slots D) := by
  have short : ∀ i, (D.slot i).short := v.shape.2.2
  have split (i) : D.slot i = .empty ∨ ∃ j, D.slot i = .single j := by
    have h := short i
    cases hi : D.slot i with
    | empty => exact Or.inl rfl
    | single j => exact Or.inr ⟨j, rfl⟩
    | triple f => simp [hi, Slot.short] at h
  choose owner mem using v.cover
  have single (j) : D.slot (owner j) = .single j := by
    have hj := mem j
    rcases split (owner j) with h | ⟨l, h⟩
    · simp [h, Slot.uses] at hj
    · have : j = l := by simpa [h, Slot.uses] using hj
      rw [h, this]
  let U : Rules a :=
    { ok := fun j x ↦ D.allow (owner j) (pad x)
      zero := fun j ↦ by rw [map_zero]; exact v.zero _
      add := fun j x y hx hy ↦ by rw [map_add]; exact v.add _ _ _ hx hy }
  refine ⟨⟨owner, ?_, ?_, U, fun _ _ ↦ Iff.rfl⟩⟩
  · intro z j
    rw [Ports.read, single]
    rfl
  intro i
  rcases split i with h | ⟨j, h⟩
  · exact Or.inl fun z ↦ by rw [Ports.read, h]; rfl
  refine Or.inr ⟨j, ?_⟩
  by_contra ne
  exact Set.disjoint_left.mp (v.apart _ _ ne) (mem j) (by simp [h, Slot.uses])

theorem matrix_kernel (x : Fin a → ℤ) : Kernel (.matrix r A) x ↔ A *ᵥ x = 0 := by
  have eq : A.map (Int.castRingHom ℤ) = A := by ext; simp
  rw [Kernel, eq]

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

end

/-!
# Extracting a ternary word after combining transfers

When many terms use the same coordinate their sum may no longer be
ternary. The sign of any nonzero sum occurs among the terms. A paid
term cannot cancel, so use Paper II's conformal extraction at that
coordinate to keep a paid term in the resulting word.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

namespace Rules

variable {a c r : ℕ} {U : Rules a} {e : Fin c ≃ U.Token}
    {A : Matrix (Fin r) (Fin a) ℤ} {S R : Finset (Fin c)}

open GroupConstrainedIP.Traces

private theorem piece_term (u : Fin a → ℤ) (bound : ∀ i, |u i| ≤ 1)
    {z : ℤ} (piece : Piece ((∑ i, u i : ℤ) : ℝ) z) :
    z = 0 ∨ ∃ i, z = u i := by
  rcases piece with h | ⟨rfl, hp⟩ | ⟨rfl, hn⟩
  · exact Or.inl h
  · right
    by_contra! h
    have he : ∑ i, u i ≤ 0 := sum_nonpos fun i _ ↦ by
      have := abs_le.mp (bound i)
      have := h i
      omega
    exact hp.not_ge (by exact_mod_cast he)
  · right
    by_contra! h
    have he : 0 ≤ ∑ i, u i := sum_nonneg fun i _ ↦ by
      have := abs_le.mp (bound i)
      have := h i
      omega
    exact hn.not_ge (by exact_mod_cast he)

private theorem uncancelled {j : Fin a} (u : Fin a → ℤ) (ok : ∀ i, U.ok j (u i))
    {i : Fin a} (paid : ¬ U.ok j (-u i)) : ∑ t, u t ≠ 0 := by
  intro zero
  have sum (s : Finset (Fin a)) : U.ok j (∑ t ∈ s, u t) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact U.zero _
    | @insert t s ht ih => rw [sum_insert ht]; exact U.add _ _ _ (ok t) ih
  have h := sum (univ.erase i)
  rw [sum_erase_eq_sub (mem_univ i), zero, zero_sub] at h
  exact paid h

theorem collect (tu : A.IsTotallyUnimodular) (w : Fin a → Fin a → ℤ)
    (ker : A *ᵥ (∑ i, w i) = 0) (fits : ∀ i j, Fits e S j (w i j))
    (paid : ∃ i j, ¬ U.ok j (-w i j)) : Admits A e S := by
  obtain ⟨i, j, hj⟩ := paid
  let v := ∑ t, w t
  have nz : v j ≠ 0 := by
    unfold v
    rw [Finset.sum_apply]
    exact uncancelled (fun t ↦ w t j) (fun t ↦ (fits t j).2.1) (i := i) hj
  have cast : Circuits.realMat A *ᵥ (fun t ↦ (v t : ℝ)) = 0 := by
    funext t
    rw [real_M, show A *ᵥ v = 0 from ker]
    simp
  obtain ⟨z, hz, ne, piece⟩ := hit tu cast j (by exact_mod_cast nz)
  have fit (l) : Fits e S l (z l) := by
    have pl := piece l
    unfold v at pl
    rw [Finset.sum_apply] at pl
    rcases piece_term (fun t ↦ w t l) (fun t ↦ (fits t l).1) pl with h | ⟨t, h⟩
    · rw [h]
      exact fits_zero e S l
    · rw [h]
      exact fits t l
  have cost : U.Cost j (w i j) := ⟨(fits i j).1, (fits i j).2.1, hj⟩
  have eq := cost.unique (fit j).1 (fit j).2.1 ne
  exact ⟨z, hz, fit, j, by rwa [eq]⟩

end Rules

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

end

/-!
# Reading a matrix word through its slots

A visible solution pays at some singleton slot, giving a nonempty
charge. Conversely any admissible word has a nonzero slot and
satisfies all local feasibility conditions.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

open Assembly Rules

variable {I : Type} {a n r c K : ℕ} {P : (Fin n → ℝ) → Prop}
    {D : Ports I a n} {A : Matrix (Fin r) (Fin a) ℤ}

namespace Slots

variable (L : Slots D) (e : Fin c ≃ L.rules.Token)

def tag (t : Fin c) := D.tag (L.owner (e t).val) 0

theorem visible (v : D.Valid (.matrix r A) K P) (y : Fin n → ℝ) (hy : P y) :
    ∃ S, Admits A e S ∧ ∀ t ∈ S, y (L.tag e t) ≠ 0 := by
  obtain ⟨x, feasible, tiny, active⟩ := v.visible y hy
  have paid : ∃ j, ¬ L.rules.ok j (-x j) := by
    obtain ⟨i, _, hn⟩ := v.nontrivial x feasible
    rcases L.all i with none | ⟨j, rfl⟩
    · rw [none, neg_zero] at hn
      exact (hn (v.zero i)).elim
    refine ⟨j, ?_⟩
    rw [L.ok, map_neg, ← L.read]
    exact hn
  let S := univ.filter (fun t ↦ x (e t).val ≠ 0)
  refine ⟨S, ⟨x, (matrix_kernel x).mp feasible.1, ?_, paid⟩, ?_⟩
  · intro j
    have bound : |x j| ≤ 1 := by
      have h := tiny (L.owner j)
      rw [L.read] at h
      exact h 0
    have ok : L.rules.ok j (x j) := by
      rw [L.ok, ← L.read]
      exact feasible.2.1 _
    refine ⟨bound, ok, fun hn ↦ ?_⟩
    have cost : L.rules.Cost j (x j) := ⟨bound, ok, hn⟩
    let t : L.rules.Token := ⟨j, x j, cost⟩
    refine ⟨e.symm t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [e.apply_symm_apply]
      exact cost.ne
    · rw [e.apply_symm_apply]
  · intro t ht
    have h : D.read x (L.owner (e t).val) 0 ≠ 0 := by
      rw [L.read]
      exact (mem_filter.mp ht).2
    exact abs_ne_zero.mp ((active _ _ h).trans_ne one_ne_zero)

theorem feasible (v : D.Valid (.matrix r A) K P) {S : Finset (Fin c)} {x : Fin a → ℤ}
    (ker : A *ᵥ x = 0) (fits : ∀ j, Fits e S j (x j)) (paid : ∃ j, ¬ L.rules.ok j (-x j)) :
    D.Feasible (.matrix r A) x := by
  refine ⟨(matrix_kernel x).mpr ker, ?_, ?_⟩
  · intro i
    rcases L.all i with none | ⟨j, rfl⟩
    · rw [none]
      exact v.zero i
    rw [L.read, ← L.ok]
    exact (fits j).2.1
  · obtain ⟨j, hn⟩ := paid
    refine ⟨L.owner j, fun hz ↦ hn ?_⟩
    rw [L.ok, map_neg, ← L.read, hz, neg_zero]
    exact v.zero _

end Slots

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

end

/-!
# Correcting the sum over disjoint sets of paid columns

At a coordinate with a paid unit value, every nonzero term must have
that same value, hence must use the same token. Disjointness permits
only one. Elsewhere every term is reversible, so cancel the entire sum.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

namespace Rules

variable {a c r : ℕ} {U : Rules a} {e : Fin c ≃ U.Token}
    {A : Matrix (Fin r) (Fin a) ℤ} {S R : Finset (Fin c)}

theorem correction {m : ℕ} {f : Fin m → Finset (Fin c)}
    (disj : Pairwise (fun i j ↦ Disjoint (f i) (f j)))
    (j : Fin a) (x : Fin m → ℤ) (fit : ∀ i, Fits e (f i) j (x i)) :
    ∃ z, U.ok j z ∧ U.ok j (-z) ∧ |(∑ i, x i) + z| ≤ 1 := by
  by_cases rev : ∀ i, U.ok j (-x i)
  · have sums (s : Finset (Fin m)) : U.ok j (∑ i ∈ s, x i) ∧ U.ok j (-(∑ i ∈ s, x i)) := by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty, neg_zero]; exact ⟨U.zero _, U.zero _⟩
      | @insert i s hi ih =>
        rw [sum_insert hi, neg_add]
        exact ⟨U.add _ _ _ (fit i).2.1 ih.1, U.add _ _ _ (rev i) ih.2⟩
    exact ⟨-(∑ i, x i), (sums univ).2, by rw [neg_neg]; exact (sums univ).1, by simp⟩
  obtain ⟨i, hi⟩ := not_forall.mp rev
  have paid : U.Cost j (x i) := ⟨(fit i).1, (fit i).2.1, hi⟩
  obtain ⟨t, ht, et⟩ := (fit i).2.2 hi
  have other (l) (_ : l ∈ univ) (ne : l ≠ i) : x l = 0 := by
    by_contra hn
    have eq := paid.unique (fit l).1 (fit l).2.1 hn
    obtain ⟨u, hu, eu⟩ := (fit l).2.2 (by rwa [eq])
    have same : u = t := e.injective (Subtype.ext (eu.trans et.symm))
    exact disjoint_left.mp (disj ne) hu (same.symm ▸ ht)
  refine ⟨0, U.zero _, by rw [neg_zero]; exact U.zero _, ?_⟩
  rw [sum_eq_single_of_mem i (mem_univ i) other, add_zero]
  exact (fit i).1

end Rules

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

end

/-!
# Signed column types at a matrix node

Read a signed column on a row basis. Each reading is ternary by total
unimodularity. The basis has at most five rows and determines the
entire column, including the zero column.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

theorem column_types {a r c : ℕ} {A : Matrix (Fin r) (Fin a) ℤ}
    (tu : A.IsTotallyUnimodular) (rank : (overQ A).rank ≤ 5)
    (j : Fin c → Fin a) (s : Fin c → ℤ) (hs : ∀ t, |s t| ≤ 1) :
    ∃ τ : Fin c → Fin 243, ∀ t u, τ t = τ u →
      A *ᵥ Pi.single (j t) (s t) = A *ᵥ Pi.single (j u) (s u) := by
  obtain ⟨k, f, basis⟩ := Cap.exists_presentation_submatrix A
  let U := A.submatrix f id
  have hU : U.IsTotallyUnimodular := tu.submatrix f id
  obtain ⟨C, eq⟩ := Gain.FullRestriction.integral_factor hU basis
  have hk : k ≤ 5 := by
    rw [← basis.dim, Cap.rowSpace, ← rank_eq_finrank_span_row]
    exact rank
  let w (t) := U *ᵥ Pi.single (j t) (s t)
  have bound (t i) : |w t i| ≤ 1 := by
    have entry : |U i (j t)| ≤ 1 := by
      obtain ⟨z, hz⟩ := hU.apply i (j t)
      rw [← hz]
      cases z <;> decide
    unfold w
    rw [mulVec_single]
    change |U i (j t) * s t| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul entry (hs t) (abs_nonneg _) zero_le_one).trans (by decide)
  let code (t : Fin c) (i : Fin k) : Fin 3 :=
    ⟨(w t i + 1).toNat, by have := abs_le.mp (bound t i); omega⟩
  have le : Fintype.card (Fin k → Fin 3) ≤ 243 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) hk
  let e := Fintype.equivFin (Fin k → Fin 3)
  refine ⟨fun t ↦ Fin.castLE le (e (code t)), ?_⟩
  intro t u he
  have same : code t = code u := e.injective (Fin.ext (congrArg (@Fin.val 243) he))
  have equal : w t = w u := by
    funext i
    have ht := abs_le.mp (bound t i)
    have hu := abs_le.mp (bound u i)
    have diff : (w t i + 1).toNat = (w u i + 1).toNat := congrArg Fin.val (congrFun same i)
    omega
  rw [eq, ← mulVec_mulVec, ← mulVec_mulVec]
  exact congrArg (C *ᵥ ·) equal

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

end

/-!
# Replacing paid columns by representatives of the same type

Keep every reversible value in place. For each paid value, move it
to the matching signed column. The resulting terms have the same
matrix images as the originals, even when destinations coincide.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

namespace Rules

variable {a c r : ℕ} {U : Rules a} {e : Fin c ≃ U.Token}
    {A : Matrix (Fin r) (Fin a) ℤ} {S R : Finset (Fin c)}

private theorem move {τ : Fin c → Fin 243}
    (types : ∀ t u, τ t = τ u →
      A *ᵥ Pi.single (e t).val (U.sign (e t)) = A *ᵥ Pi.single (e u).val (U.sign (e u)))
    (sub : S.image τ ⊆ R.image τ) {j : Fin a} {x : ℤ} (fit : Fits e S j x) :
    ∃ w : Fin a → ℤ, A *ᵥ w = A *ᵥ Pi.single j x ∧ (∀ l, Fits e R l (w l)) ∧
      (¬ U.ok j (-x) → ∃ l, ¬ U.ok l (-w l)) := by
  by_cases free : U.ok j (-x)
  · have good : Fits e R j x := ⟨fit.1, fit.2.1, fun h ↦ (h free).elim⟩
    exact ⟨Pi.single j x, rfl, fits_single good, fun h ↦ (h free).elim⟩
  obtain ⟨t, ht, rfl⟩ := fit.2.2 free
  obtain ⟨u, hu, same⟩ := mem_image.mp (sub (mem_image_of_mem τ ht))
  have hx : U.Cost (e t).val x := ⟨fit.1, fit.2.1, free⟩
  have eq := (U.cost (e t)).unique fit.1 fit.2.1 hx.ne
  have h := U.cost (e u)
  have good : Fits e R (e u).val (U.sign (e u)) := ⟨h.1, h.2.1, fun _ ↦ ⟨u, hu, rfl⟩⟩
  refine ⟨Pi.single (e u).val (U.sign (e u)), ?_, fits_single good, fun _ ↦ ⟨(e u).val, ?_⟩⟩
  · rw [eq]
    exact types u t same
  simpa using h.2.2

theorem stable_types (tu : A.IsTotallyUnimodular) (rank : (overQ A).rank ≤ 5)
    (e : Fin c ≃ U.Token) :
    ∃ τ : Fin c → Fin 243, ∀ S, Admits A e S → ∀ R, S.image τ ⊆ R.image τ → Admits A e R := by
  obtain ⟨τ, types⟩ := column_types tu rank (fun t ↦ (e t).val) (fun t ↦ U.sign (e t))
    (fun t ↦ (U.cost (e t)).1)
  refine ⟨τ, ?_⟩
  rintro S ⟨x, ker, fit, j, paid⟩ R sub
  choose w eq good keep using fun i ↦ move types sub (fit i)
  refine collect tu w ?_ good ⟨j, keep j paid⟩
  rw [mulVec_sum]
  simp_rw [eq, mulVec_single]
  rw [← ker]
  funext i
  rw [Finset.sum_apply]
  rfl

end Rules

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

end

/-!
# A bounded type display for a matrix bag

The type is the signed column on the selected row basis. The tag
reads the first component of its singleton trace. Scalar corrections
lift to reversible transfers, so the port limit bounds every disjoint
packing of admissible token sets.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

open Finset Matrix

open Assembly Rules

variable {I : Type} {a n r c K : ℕ} {P : (Fin n → ℝ) → Prop}
    {D : Ports I a n} {A : Matrix (Fin r) (Fin a) ℤ}

theorem Slots.limit (L : Slots D) (e : Fin c ≃ L.rules.Token)
    (v : D.Valid (.matrix r A) K P) : Limit (Admits A e) K := by
  intro m f good disj
  choose x ker fits paid using good
  refine v.limit m x (fun i ↦ L.feasible e v (ker i) (fits i) (paid i)) ?_
  intro i
  rcases L.all i with none | ⟨j, rfl⟩
  · refine ⟨0, ⟨v.zero _, by rw [neg_zero]; exact v.zero _⟩, ?_⟩
    simp [none, Tiny]
  obtain ⟨z, ok, rev, small⟩ := correction disj j (fun i ↦ x i j) (fun i ↦ fits i j)
  refine ⟨pad z, ⟨(L.ok j z).mp ok, ?_⟩, ?_⟩
  · rw [← map_neg]
    exact (L.ok j _).mp rev
  simp_rw [L.read]
  rw [← map_sum, ← map_add]
  exact tiny_pad small

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open MatrixPorts

theorem matrixPorts : MatrixPorts := by
  classical
  intro I _ a n r K D A P v
  obtain ⟨L⟩ := slots v
  let e := (Fintype.equivFin L.rules.Token).symm
  obtain ⟨τ, stable⟩ := Rules.stable_types v.shape.1 v.shape.2.1 e
  exact ⟨_, τ, Rules.Admits A e, L.tag e, L.limit e v, stable, L.visible e v⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Reading short slots

A nonempty slot reads a single coordinate. Each low slot therefore
requires a distinct nonzero coordinate. A tag on a short slot extends
additively along the conformal decomposition of its ternary coordinate.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixTables

open Finset Assembly
open MatrixPorts (pad)
open scoped Classical

variable {I G : Type} [AddCommGroup G] {a : ℕ} {P : Tables I a G}

theorem split (short : ∀ i, (P.slot i).short) (i : I) :
    (∀ z, P.read z i = 0) ∨ ∃ j, j ∈ (P.slot i).uses ∧ ∀ z, P.read z i = pad (z j) := by
  have h := short i
  cases hi : P.slot i with
  | empty => exact Or.inl fun z ↦ by rw [Slots.read, hi]; rfl
  | single j => exact Or.inr ⟨j, by simp [Slot.uses], fun z ↦ by rw [Slots.read, hi]; rfl⟩
  | triple f => simp [hi, Slot.short] at h

theorem read_sum (short : ∀ i, (P.slot i).short) {m : ℕ} (x : Fin m → Fin a → ℤ) (i : I) :
    P.read (∑ j, x j) i = ∑ j, P.read (x j) i := by
  rcases split short i with zero | ⟨j, _, eq⟩
  · simp [zero]
  simp_rw [eq]
  rw [Finset.sum_apply, map_sum]

def low [Fintype I] (P : Tables I a G) (x : Fin a → ℤ) :=
  univ.filter (fun i ↦ P.read x i ∉ (P.entry i).high)

theorem low_card [Fintype I] (short : ∀ i, (P.slot i).short) (x : Fin a → ℤ) :
    (low P x).card ≤ (univ.filter (fun j ↦ x j ≠ 0)).card := by
  choose owner mem using P.cover
  refine (card_le_card (t := (univ.filter (fun j ↦ x j ≠ 0)).image owner) ?_).trans card_image_le
  intro i hi
  have nz : P.read x i ≠ 0 := fun eq ↦ (mem_filter.mp hi).2 (eq.symm ▸ (P.entry i).high.zero_mem)
  rcases split short i with zero | ⟨j, hj, read⟩
  · exact (nz (zero x)).elim
  refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, fun e ↦ nz ?_⟩, ?_⟩
  · rw [read, e, map_zero]
  by_contra ne
  exact Set.disjoint_left.mp (P.apart _ _ ne) (mem j) hj

/-- The zero transfer contributes nothing. On a nonzero singleton,
multiply the tag by the signed fraction of the coordinate retained. -/
theorem charge (short : ∀ i, (P.slot i).short) {i : I} {z : Fin a → ℤ} {b : Tag G}
    (ok : (P.entry i).allow (P.read z i) b) :
    ∃ e : (Fin a → ℤ) →+ Tag G, e z = b ∧ ∀ x : Fin a → ℤ,
      (∀ j, min 0 (z j) ≤ x j ∧ x j ≤ max 0 (z j)) →
      (P.read x i = 0 ∧ e x = 0) ∨ (P.read x i = P.read z i ∧ e x = b) := by
  rcases split short i with zero | ⟨j, _, read⟩
  · rw [zero] at ok
    exact ⟨0, ((P.entry i).trivial _ ok).symm, fun x _ ↦ .inl ⟨zero x, rfl⟩⟩
  let e : (Fin a → ℤ) →+ Tag G :=
    { toFun := fun x ↦ (x j * z j) • b
      map_zero' := by simp
      map_add' := by intros; simp [add_mul, add_smul] }
  have bound : |z j| ≤ 1 := by
    have h := (P.entry i).small _ _ ok
    rw [read] at h
    exact h 0
  have ez : e z = b := by
    change (z j * z j) • b = b
    have := abs_le.mp bound
    rcases (show z j = 0 ∨ z j = 1 ∨ z j = -1 by omega) with he | he | he
    · rw [read, he, map_zero] at ok
      simp [(P.entry i).trivial _ ok]
    · simp [he]
    simp [he]
  refine ⟨e, ez, fun x box ↦ ?_⟩
  have := abs_le.mp bound
  have := box j
  rcases (show x j = 0 ∨ x j = z j by omega) with h | h
  · exact .inl ⟨by rw [read, h, map_zero], by simp [e, h]⟩
  exact .inr ⟨by rw [read, read, h], by simpa [e, h] using ez⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixTables

end

/-! # Small supports in a matrix display

A conformal circuit through an active coordinate of an atom has to
be the whole atom. On a row basis of the matrix, the adapted basis
lemma then covers all but one coordinate of the atom.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixTables

open Finset Matrix Gain Circuits TrimodularIP.Sites TrimodularIP.Representatives
open TrimodularIP.Toolkit (null_iff)

variable {a r : ℕ} {A : Matrix (Fin r) (Fin a) ℤ} {x : Fin a → ℤ}

private theorem circuit (tu : A.IsTotallyUnimodular) (atom : Atom A x) :
    Circuit (null A) x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp atom.nz
  obtain ⟨q, hq, hc, _⟩ := conformalAt (UnitSpace.of_null tu).stable
    (null_iff.mpr atom.ker) (i := i) (by simpa using hi)
  have aq := atom_of_circuit tu hq
  have eq : q = x := by
    refine (atom.indiv q aq.ker ?_).resolve_left aq.nz
    intro j
    have := conformal_circuit_bounds tu hq hc j
    have := abs_le.mp (atom.unit j)
    omega
  exact eq ▸ hq

theorem size (tu : A.IsTotallyUnimodular) (rank : (overQ A).rank ≤ 5)
    (atom : Atom A x) : (univ.filter (fun j ↦ x j ≠ 0)).card ≤ 6 := by
  obtain ⟨k, f, basis⟩ := Cap.exists_presentation_submatrix A
  let U := A.submatrix f id
  have hk : k ≤ 5 := by
    rw [← basis.dim, Cap.rowSpace, ← rank_eq_finrank_span_row]
    exact rank
  have he : null U = null A := by
    refine Submodule.ext fun y ↦ ?_
    change realMatrix U *ᵥ y = 0 ↔ realMatrix A *ᵥ y = 0
    exact ⟨real_kernel_mono basis.2.ge, real_kernel_mono basis.2.le⟩
  have hc : Circuit (null U) x := by rw [he]; exact circuit tu atom
  obtain ⟨K, j, _, _, cover⟩ := GroupConstrainedIP.RowBound.adapted_support
    (CircuitGain.full basis.1) (CircuitGain.kernel_circuit hc)
  have sub : univ.filter (fun i ↦ x i ≠ 0) ⊆ insert j (univ.image K) := by
    intro i hi
    by_cases eq : i = j
    · simp [eq]
    obtain ⟨l, rfl⟩ := cover i (mem_filter.mp hi).2 eq
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  have le : (univ.image K).card ≤ k := by simpa using (card_image_le (f := K) (s := univ))
  omega

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixTables

/-! # Selecting a marked atom

The extended slot charges add over the conformal atoms. At least one
atom therefore carries nonzero value. Its low transfers form a subset
of the original low transfers and use at most six positions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MatrixTables

open Finset Matrix Assembly Gain

variable {I G : Type} [Fintype I] [AddCommGroup G] {a r : ℕ}
    {P : Tables I a G} {A : Matrix (Fin r) (Fin a) ℤ}

theorem select (shape : P.Shape (.matrix r A)) {z : Fin a → ℤ} {τ : I → Tag G}
    (ker : Kernel (.matrix r A) z) (ok : ∀ i, (P.entry i).allow (P.read z i) (τ i))
    (nz : ∑ i, (τ i).2 ≠ 0) :
    ∃ (x : Fin a → ℤ) (b : I → Tag G), A *ᵥ x = 0 ∧ (∀ i, (P.entry i).allow (P.read x i) (b i)) ∧
      (∑ i, (b i).2) ≠ 0 ∧ low P x ⊆ low P z ∧ (low P x).card ≤ 6 := by
  classical
  have short : ∀ i, (P.slot i).short := shape.2.2
  choose e full part using fun i ↦ charge short (ok i)
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization A shape.1 z ((MatrixPorts.matrix_kernel z).mp ker)
  have eq : ∑ j, f j = z := by
    funext l
    rw [Finset.sum_apply, total]
  have sum : ∑ j, ∑ i, (e i (f j)).2 = ∑ i, (τ i).2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Prod.snd_sum, ← map_sum, eq, full]
  obtain ⟨j, _, ne⟩ := exists_ne_zero_of_sum_ne_zero (sum.trans_ne nz)
  refine ⟨f j, fun i ↦ e i (f j), (atoms j).ker, ?_, ne, ?_,
    (low_card short _).trans (size shape.1 shape.2.1 (atoms j))⟩
  · intro i
    dsimp only
    rcases part i (f j) (box j) with ⟨zero, tag⟩ | ⟨read, tag⟩
    · rw [zero, tag]
      exact (P.entry i).zero
    rw [read, tag]
    exact ok i
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, fun h ↦ (mem_filter.mp hi).2 ?_⟩
  rcases part i (f j) (box j) with ⟨zero, _⟩ | ⟨read, _⟩
  · rw [zero]
    exact (P.entry i).high.zero_mem
  rwa [read]

end GroupOptimization.DeltaModularIP.Shared.Packing.MatrixTables

/-! # Matrix tables

Each marked item can be reduced to a nonzero-value atom with at most
six low slots. Disjointness tests on short families of these atoms
reduce to the table rule by adding their kernel vectors and tags.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Finset Assembly

namespace MatrixTables

variable {I G : Type} [Fintype I] [AddCommGroup G] {a r m q : ℕ}
    {P : Tables I a G} {A : Matrix (Fin r) (Fin a) ℤ}

theorem test (shape : P.Shape (.matrix r A)) (rule : P.Rule (.matrix r A) q)
    (hm : m ≤ q) (x : Fin m → Fin a → ℤ) (b : Fin m → I → Tag G)
    (ker : ∀ j, A *ᵥ x j = 0) (ok : ∀ j i, (P.entry i).allow (P.read (x j) i) (b j i))
    (disj : Pairwise (fun j k ↦ Disjoint (low P (x j)) (low P (x k))))
    (zero : ∑ j, ∑ i, (b j i).1 = 0) : ∑ j, ∑ i, (b j i).2 = 0 := by
  classical
  have total : Kernel (.matrix r A) (∑ j, x j) := by
    rw [MatrixPorts.matrix_kernel, mulVec_sum]
    exact sum_eq_zero fun j _ ↦ ker j
  have req (i) : (P.entry i).Request q (P.read (∑ j, x j) i) (∑ j, b j i) := by
    rw [read_sum shape.2.2]
    refine request hm (fun j ↦ ok j i) ?_
    intro j k ne hj
    by_contra hk
    exact disjoint_left.mp (disj ne) (mem_filter.mpr ⟨mem_univ i, hj⟩)
      (mem_filter.mpr ⟨mem_univ i, hk⟩)
  have label : ∑ i, (∑ j, b j i).1 = 0 := by
    simp_rw [Prod.fst_sum]
    rwa [sum_comm]
  have h := rule _ _ total req label
  simp only [Prod.snd_sum] at h
  rwa [sum_comm]

end MatrixTables

open MatrixTables

theorem matrixTables : MatrixTables := by
  classical
  intro q p _
  refine ⟨q, fun L ↦ ⟨2 * q * 6 * L, ?_⟩⟩
  intro G _ _ card _ I _ a r P A shape rule H _ z τ w ker ok mark nn load
  choose x b null allow nz sub small using fun h ↦
    MatrixTables.select shape (ker h) (ok h) (fun e ↦ mark h (by rw [e]; exact dvd_zero _))
  have bound (i : I) : (∑ h, if i ∈ low P (x h) then w h else 0) ≤ (L : ℝ) := by
    refine (sum_le_sum fun h _ ↦ ?_).trans (load i)
    by_cases hi : i ∈ low P (x h)
    · have lo := (mem_filter.mp (sub h hi)).2
      simp [hi, lo]
    simp only [hi, ↓reduceIte]
    split <;> simp [nn h]
  refine (markedTypes (fun h ↦ ∑ i, (b h i).1) (fun h ↦ ∑ i, (b h i).2)
    (fun h ↦ low P (x h)) 6 w L nz small nn (by positivity) bound ?_).trans ?_
  · intro m hm f disj
    exact test shape rule (hm.trans card) (fun j ↦ x (f j)) (fun j ↦ b (f j))
      (fun j ↦ null (f j)) (fun j ↦ allow (f j)) disj
  exact_mod_cast Nat.mul_le_mul_right L (Nat.mul_le_mul_right 6 (Nat.mul_le_mul_left 2 card))

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # The exceptional sides form a packing of private positive words -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {n h K : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem bad_word (tree : SignedModel T S) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) {r} (bad : H.Bad r) :
    ∃ x, PositiveWord T H.F x ∧ ∀ a, x a ≠ 0 → H.owner a = r := by
  obtain ⟨w, hw, zero, ne⟩ := bad
  have ker := detached tree hw.1 zero
  have hk : realMatrix T *ᵥ realGain (w ∘ Sum.inl) = 0 := by
    rw [real_image, ker]
    ext
    simp [realGain]
  have pos (a) : 0 ≤ realGain (w ∘ Sum.inl) a := by
    change (0 : ℝ) ≤ (w (.inl a) : ℝ)
    exact_mod_cast (hw.2 a : (0:ℤ) ≤ w (.inl a))
  have nz : realGain (w ∘ Sum.inl) ≠ 0 := by
    intro hh
    apply ne
    ext a
    simpa [realGain] using congrFun hh a
  obtain ⟨x, bits, kx, nx, sub⟩ := positive_subword tu full _ pos nz hk
  have use (a) (ha : x a ≠ 0) := hw.1.support a (fun e ↦ ha (sub a (by simp [realGain, e])))
  exact ⟨x, ⟨fun a h ↦ by by_contra e; exact h (use a e).1, bits, kx, nx⟩,
    fun a h ↦ (use a h).2⟩

theorem bad_count (tree : SignedModel T S) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) (lim : PackLimit T H.F K) :
    H.exceptional.card ≤ K := by
  let e := H.exceptional.equivFin.symm
  have mem (i) : H.Bad (e i) := (mem_filter.mp (e i).property).2
  choose f hf owner using fun i ↦ H.bad_word tree tu full (mem i)
  apply lim _ f hf
  intro a
  by_cases h : ∃ i, f i a ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) (fun l _ ne ↦ ?_)]
    · exact ((hf i).2.1 a).elim (fun eq ↦ eq.trans_le zero_le_one) Eq.le
    by_contra nz
    exact ne (e.injective (Subtype.ext ((owner l a nz).symm.trans (owner i a hi))))
  · push Not at h
    simp [h]

theorem discard_count (ρ : Coordinates N k ≃ Fin n) (tree : SignedModel T S)
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (lim : PackLimit T H.F K) : (H.discard ρ).card ≤ 3 * K := by
  calc
    _ ≤ ∑ _r ∈ H.exceptional, 3 := card_biUnion_le.trans (sum_le_sum
      fun _r _ ↦ card_image_le.trans (by simp))
    _ = 3 * H.exceptional.card := by simp [mul_comm]
    _ ≤ 3 * K := Nat.mul_le_mul_left _ (H.bad_count tree tu full lim)

end GroupOptimization.DeltaModularIP.Shared.Packing.Hub

end

/-!
# A visible circuit gives a nonzero reading

If every reading is zero, choose any active coordinate. Its
restriction to the owning side would be a positive solution. By
minimality it would contain the entire support, contrary to visibility.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {H} {w : Coordinates N k → ℤ} {z : Fin (S.cols H.u) → ℤ}
  {h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

theorem Source.detect (src : H.Source w z) (tree : SignedModel T S)
    (hx : PositiveCircuit T H.F (w ∘ Sum.inl))
    (vis : Visible S H.home H.u (used (w ∘ Sum.inl))) :
    ∃ r, (H.slot r).trace z ≠ 0 := by
  by_contra! zero
  obtain ⟨a, ha⟩ := vis.1
  have nz : w (.inl a) ≠ 0 := (mem_filter.mp ha).2
  let r := H.owner a
  let v := H.select r w
  have val : v (.inl a) = w (.inl a) := by simp [v, select, r]
  have off : H.report r v = 0 := (src.reports r).trans (zero r)
  have he : ∃ j, H.owner a = .inr j := by
    cases e : H.owner a with
    | inr j => exact ⟨j, rfl⟩
    | inl i =>
      obtain ⟨rfl, _⟩ := H.own_left.mp e
      have he : r = .inl a := e
      rw [he] at off
      exact (nz (val.symm.trans (congrFun off 0))).elim
  obtain ⟨j, eq⟩ := he
  obtain ⟨i, hi, out⟩ := vis.2 j (H.own_right.mp eq).1
  have part : H.Plus r v := src.restrict r
  have ker := detached tree part.1 off
  have real : realMatrix T *ᵥ realGain (v ∘ Sum.inl) = 0 := by
    rw [real_image, ker]
    ext
    simp [realGain]
  have pos (l) : 0 ≤ realGain (v ∘ Sum.inl) l := Int.cast_nonneg (part.2 l)
  have ne : realGain (v ∘ Sum.inl) ≠ 0 := fun h ↦ nz (by
    simpa [realGain, val] using congrFun h a)
  have sub (l) (hl : (w ∘ Sum.inl) l = 0) : realGain (v ∘ Sum.inl) l = 0 := by
    change w (.inl l) = 0 at hl
    simp [v, realGain, select, hl]
  have diff : H.owner i ≠ r := fun e ↦ out (H.own_right.mp (e.trans eq)).2
  exact (mem_filter.mp hi).2 (hx.2 _ pos ne real sub i (by simp [v, realGain, select, diff]))

theorem Source.offers {n : ℕ} (src : H.Source w z) (ρ : Coordinates N k ≃ Fin n)
    {y : Fin n → ℝ} (hy : ∀ d, y (ρ d) = (w d : ℝ))
    (clean : ∀ j ∈ H.discard ρ, y j = 0) (r) :
    (H.ports ρ).allow r ((H.slot r).trace z) := by
  by_cases h : H.Bad r
  · have he : (H.slot r).trace z = 0 := by
      funext i
      have mem : tag ρ r i ∈ H.discard ρ := mem_biUnion.mpr
        ⟨r, mem_filter.mpr ⟨mem_univ _, h⟩, mem_image_of_mem _ (mem_univ _)⟩
      have le := src.bound ρ hy r i
      rw [clean _ mem, abs_zero] at le
      simpa using le
    rw [he]
    exact H.allow_zero ρ _
  · exact ⟨⟨z,rfl⟩, _, ⟨src.restrict r, fun hb ↦ (h hb).elim⟩, src.reports r⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.Hub

end

/-! # A ternary feasible centre for each surviving visible circuit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {h n e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {ρ : Coordinates N k ≃ Fin n}

private theorem integral {y : Fin n → ℝ} (unit : ∀ i, y i = 0 ∨ |y i| = 1) :
    ∃ v : Fin n → ℤ, y = realGain v := by
  have ex (i) : ∃ a : ℤ, y i = (a : ℝ) := by
    rcases unit i with he|he
    · exact ⟨0, by simpa⟩
    rcases abs_cases (y i) with h|h
    · exact ⟨1, by push_cast; linarith [h.1]⟩
    · exact ⟨-1, by push_cast; linarith [h.1]⟩
  choose v hv using ex
  exact ⟨v, funext hv⟩

theorem visible (tree : SignedModel T S) (extn : TreeExtension T S E ρ H.J)
    (y : Fin n → ℝ) (hy : AtBag S T E ρ H.home H.F H.u y ∧ ∀ j ∈ H.discard ρ, y j = 0) :
    ∃ z, (H.ports ρ).Feasible (S.display H.u) z ∧
      (∀ i, Tiny ((H.ports ρ).read z i)) ∧
      ∀ i j, (H.ports ρ).read z i j ≠ 0 → |y ((H.ports ρ).tag i j)| = 1 := by
  obtain ⟨⟨ker, vis, x, hx, proj⟩, clean⟩ := hy
  have unit := extn.coupled.unit_lift hx ker proj
  obtain ⟨v, hv⟩ := integral unit
  have hk : E *ᵥ v = 0 := by
    rw [hv, real_image] at ker
    ext i
    simpa [realGain] using congrFun ker i
  let w := v ∘ ρ
  have hw (d) : y (ρ d) = (w d : ℝ) := by rw [hv]; rfl
  have eq : x = w ∘ Sum.inl := by
    ext i
    have hi : y (ρ (.inl i)) = (x i : ℝ) := congrFun proj i
    exact_mod_cast (hi.symm.trans (hw (.inl i)))
  rw [active_eq proj, eq] at vis
  rw [eq] at hx
  obtain ⟨joint, pins⟩ := (extn.int v).mp hk
  obtain ⟨z, hz, lab, trace⟩ := joint H.u (mem_univ _)
  have src : H.Source w z :=
    ⟨joint, pins, hx.1.1, fun a ↦ by
      change 0 ≤ (w ∘ Sum.inl) a
      rcases hx.1.2.1 a with e|e <;> rw [e]; decide, hz, lab, trace⟩
  refine ⟨z, ⟨hz, src.offers ρ hw clean, src.detect tree hx vis⟩, ?_, ?_⟩
  · intro r i
    have le : |y (tag ρ r i)| ≤ 1 := by
      rcases unit (tag ρ r i) with h|h <;> simp [h]
    have hi : |(((H.ports ρ).read z r i : ℤ) : ℝ)| ≤ 1 :=
      (src.bound ρ hw r i).trans le
    exact_mod_cast hi
  · intro r i nz
    apply (unit _).resolve_left
    intro h
    have le := src.bound ρ hw r i
    change y (tag ρ r i) = 0 at h
    rw [h, abs_zero] at le
    exact nz (by change (H.slot r).trace z i = 0; simpa using le)

end GroupOptimization.DeltaModularIP.Shared.Packing.Hub

end

/-! # Constructing local transfer data from a signed tree -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain GroupConstrainedIP

theorem portConstruction : PortConstruction := by
  intro N h b k n e K S T E ρ J home F _ tu full lim tree extn own u
  let H : Hub S := ⟨u, home, F, J, tree.valid, own, extn.auxiliary⟩
  refine ⟨H.discard ρ, H.ports ρ, H.discard_count ρ tree tu full lim, ?_⟩
  exact {
    shape := H.shape _ rfl
    distinct := H.distinct
    apart := H.apart
    cover := H.cover
    zero := H.allow_zero ρ
    add := H.allow_add ρ
    realizes := fun _ _ h ↦ h.1
    visible := H.visible tree extn
    nontrivial := Hub.nontrivial (H := H) extn
    limit := Hub.limit (H := H) tree extn lim
  }

theorem portReduction :
    open Matrix Assembly StarRefinement Signed in
    PortConstruction → GraphPorts → OrderPorts → MatrixPorts → BagDisplays := by
  intro make graph order matrix N h b k n e K S T E ρ J home F tu full lim tree extn own u
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · apply void_display
    rintro y ⟨_, _, x, hx, _⟩
    exact hx.1.2.2.2 (Subsingleton.elim _ _)
  obtain ⟨Z,D,size,valid⟩ := make S T E ρ J home F hn tu full lim tree extn own u
  refine ⟨Z, size, ?_⟩
  generalize S.display u = d at valid
  cases d with
  | graphic v G => exact Or.inl (graph D G _ valid)
  | cographic v G => exact Or.inr (Or.inr (order D G _ valid))
  | matrix r A => exact Or.inr (Or.inl (matrix D A _ valid))

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Local menus on at most three membership bits

Use the relational form of Paper I, Theorem 6.1. Each observed vertex
has its own singleton chain and unused chains are empty.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.LocalTransversal

open Finset GroupOptimization.Positive
open scoped Classical

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V]

/-- The local tables and their reference tuple, shared by both signs. -/
structure Data (G I V : Type) [AddCommGroup G] [Fintype I] [DecidableEq V] where
  L : Finset (Finset V)
  ring : RingFamily L
  empty : ∅ ∈ L
  scope : I → Finset V
  size : ∀ i, (scope i).card ≤ 3
  A : I → Finset V → Finset (G × ℤ)
  ne : ∀ i, ∀ X ∈ L, (A i X).Nonempty
  depends : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, X ∩ scope i = Y ∩ scope i → A i X = A i Y
  uncross : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, ∀ a ∈ A i X, ∀ b ∈ A i Y,
    ∃ c ∈ A i (X ∩ Y), ∃ d ∈ A i (X ∪ Y), c + d = a + b
  ref : I → G × ℤ
  mem : ∀ i, ref i ∈ A i ∅
  fixed : ∀ i, ∀ a ∈ A i ∅, a.2 = (ref i).2
  zero : ∀ X ∈ L, ∀ a : I → G × ℤ, (∀ i, a i ∈ A i X) →
    (∑ i, (a i).1) = ∑ i, (ref i).1 → (∑ i, (a i).2) = 0

def slot (S : Finset V) (j : Fin 3) : Finset V :=
  if h : j.val < Fintype.card S then {((Fintype.equivFin S).symm ⟨j.val, h⟩).val} else ∅

theorem ordered_slot (L : Finset (Finset V)) (S : Finset V) (j : Fin 3) :
    Local.Ordered L (slot S j) := by
  intro X Y _ _
  unfold slot
  split
  · rename_i h
    let v := ((Fintype.equivFin S).symm ⟨j.val, h⟩).val
    by_cases hx : v ∈ X
    · right
      intro x hx'
      obtain ⟨_, rfl⟩ := mem_inter.mp hx' |>.imp_right mem_singleton.mp
      exact mem_inter.mpr ⟨hx, mem_singleton_self _⟩
    left
    intro x hx'
    obtain ⟨hy, rfl⟩ := mem_inter.mp hx' |>.imp_right mem_singleton.mp
    exact (hx hy).elim
  simp

theorem slot_read {S X Y : Finset V} (size : S.card ≤ 3)
    (same : ∀ j, X ∩ slot S j = Y ∩ slot S j) : X ∩ S = Y ∩ S := by
  ext x
  by_cases hx : x ∈ S
  · let i := Fintype.equivFin S ⟨x, hx⟩
    let j := Fin.castLE (show Fintype.card S ≤ 3 by simpa using size) i
    have eq : slot S j = {x} := by
      rw [slot, dite_eq_left (show j.val < Fintype.card S from i.isLt)]
      change {((Fintype.equivFin S).symm i).val} = {x}
      simp [i]
    have h := congrArg (fun U ↦ x ∈ U) (same j)
    simpa [eq, hx] using h
  simp [hx]

end GroupOptimization.DeltaModularIP.Shared.Packing.LocalTransversal

end

/-! # Signed maximum rewards

At a fixed sign, maximize each table separately. Uncrossing a pair of
maximizers proves supermodularity in each term. Consequently the total
slack bounds every individual slack.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.LocalTransversal

open Finset GroupOptimization.Positive
open scoped Classical

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V]

def score (r : ℝ) (a : G × ℤ) := r * (a.2 : ℝ)

theorem score_eq (r : ℝ) {a b c d : G × ℤ} (eq : c + d = a + b) :
    score r c + score r d = score r a + score r b := by
  have he : c.2 + d.2 = a.2 + b.2 := congrArg Prod.snd eq
  unfold score
  rw [← mul_add, ← mul_add, ← Int.cast_add, ← Int.cast_add, he]

namespace Data

variable (D : Data G I V) (r : ℝ)

/-- Select by the set of choices, breaking ties at the empty pattern
in favor of the specified reference. -/
def best (i : I) (X : Finset V) : G × ℤ :=
  if D.A i X = D.A i ∅ then D.ref i
  else if h : (D.A i X).Nonempty then ((D.A i X).exists_max_image (score r) h).choose
  else D.ref i

def reward (i : I) (X : Finset V) : ℝ := score r (D.best r i X)

def total (X : Finset V) : ℝ := ∑ i, D.reward r i X

theorem best_spec (i : I) {X} (hx : X ∈ D.L) :
    D.best r i X ∈ D.A i X ∧ ∀ a ∈ D.A i X, score r a ≤ D.reward r i X := by
  unfold reward best
  by_cases eq : D.A i X = D.A i ∅
  · rw [ite_eq_left eq, eq]
    exact ⟨D.mem i, fun a ha ↦ by simp [score, D.fixed i a ha]⟩
  rw [ite_eq_right eq, dite_eq_left (D.ne i X hx)]
  exact ((D.A i X).exists_max_image (score r) (D.ne i X hx)).choose_spec

theorem best_empty (i : I) : D.best r i ∅ = D.ref i := by simp [best]

theorem total_empty : D.total r ∅ = 0 := by
  have zero := D.zero ∅ D.empty D.ref D.mem rfl
  simp only [total, reward, best_empty, score, ← mul_sum, ← Int.cast_sum, zero, Int.cast_zero,
    mul_zero]

theorem super (i : I) : RewardSupermodular D.L (D.reward r i) := by
  intro X Y hx hy
  obtain ⟨c, hc, d, hd, eq⟩ := D.uncross i X hx Y hy _ (D.best_spec r i hx).1
    _ (D.best_spec r i hy).1
  exact (score_eq r eq).symm.trans_le (add_le_add
    ((D.best_spec r i (D.ring.closed.inter hx hy)).2 c hc)
    ((D.best_spec r i (D.ring.closed.union hx hy)).2 d hd))

theorem total_super : RewardSupermodular D.L (D.total r) := by
  intro X Y hx hy
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ D.super r i hx hy

theorem slack_le (i : I) {X Y} (hx : X ∈ D.L) (hy : Y ∈ D.L) :
    Local.slack (D.reward r i) X Y ≤ Local.slack (D.total r) X Y := by
  have pos (j) (_ : j ∈ univ) : 0 ≤ Local.slack (D.reward r j) X Y := by
    unfold Local.slack
    linarith [D.super r j hx hy]
  have le := single_le_sum pos (mem_univ i)
  simpa only [total, Local.slack, sum_sub_distrib, sum_add_distrib] using le

end Data

end GroupOptimization.DeltaModularIP.Shared.Packing.LocalTransversal

end

/-! # Encoding each feasible label and value as an offer

The penalty is the loss from the signed local maximum. Uncrossing
preserves the sum of the two selected scores, so the penalty increase
equals the local slack. The base label cancels the reference total.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.LocalTransversal

open Finset GroupOptimization.Positive
open scoped Classical

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V]

namespace Data

variable (D : Data G I V) (r : ℝ)

def menu : Local.Menu V G I 3 where
  chain i j := slot (D.scope i) j
  base _ := -(∑ i, (D.ref i).1)
  offer i X b p := ∃ a ∈ D.A i X, a.1 = b ∧ p = D.reward r i X - score r a
  defaultLabel i X := (D.best r i X).1

theorem menu_valid : (D.menu r).Valid D.L univ (D.total r) := by
  constructor
  · intro X Y _ _
    rfl
  · exact fun i _ j ↦ ordered_slot _ _ _
  · intro i _ X Y hx hy same
    have eq := D.depends i X hx Y hy (slot_read (D.size i) same)
    have best_eq : D.best r i X = D.best r i Y := by unfold best; simp only [eq]
    simp only [menu, reward, eq, best_eq, and_self]
  · rintro i _ X b p hx ⟨a, ha, _, rfl⟩
    exact sub_nonneg.mpr ((D.best_spec r i hx).2 a ha)
  · intro i _ X hx
    exact ⟨_, (D.best_spec r i hx).1, rfl, (sub_self _).symm⟩
  · rintro i _ X Y b c p q hx hy ⟨x, hx', rfl, rfl⟩ ⟨y, hy', rfl, rfl⟩
    obtain ⟨u, hu, v, hv, eq⟩ := D.uncross i X hx Y hy x hx' y hy'
    refine ⟨_, _, _, _, ⟨u, hu, rfl, rfl⟩, ⟨v, hv, rfl, rfl⟩, congrArg Prod.fst eq, ?_⟩
    have le := D.slack_le r i hx hy
    unfold Local.slack at le ⊢
    linarith [score_eq r eq]

theorem menu_zero : (D.menu r).total univ ∅ = 0 := by
  simp [Local.Menu.total, Local.Menu.value, menu, best_empty]

theorem menu_safe : (D.menu r).Safe D.L univ (D.total r) {0} := by
  intro X hx b p choices hz
  have sum : (∑ i, b i) = ∑ i, (D.ref i).1 := by
    change -(∑ i, (D.ref i).1) + ∑ i, b i ∈ ({0} : Finset G) at hz
    exact (neg_add_eq_zero.mp (mem_singleton.mp hz)).symm
  have pick (i) : ∃ a ∈ D.A i X, a.1 = b i ∧ p i = D.reward r i X - score r a :=
    choices i (mem_univ _)
  choose a ha label loss using pick
  have zero := D.zero X hx a ha (by simp_rw [label]; exact sum)
  rw [sum_congr rfl (fun i _ ↦ loss i), sum_sub_distrib]
  simp only [total, score, ← mul_sum, ← Int.cast_sum, zero, Int.cast_zero, mul_zero,
    sub_zero, le_refl]

end Data

end GroupOptimization.DeltaModularIP.Shared.Packing.LocalTransversal

end

/-! # Hitting every member admitting a nonzero total value

Apply the abstract menu form of Paper I, Theorem 6.1 once per sign.
Every choice of nonzero total value has positive signed reward for
one sign, and the joint maximum is at least that reward.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset GroupOptimization.Positive

namespace LocalTransversal

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V] [Fintype V] [Fintype G]

private theorem bound_mono {m q : ℕ} (le : m ≤ q) :
    Local.bound m 3 1 ≤ Local.bound q 3 1 := by
  unfold Local.bound Local.threshold Local.depth
  exact Nat.mul_le_mul (by omega) (by omega)

theorem Data.signed (D : Data G I V) {q : ℕ} (le : Fintype.card G ≤ q) (r : ℝ) :
    ∃ P : Finset V, P.card ≤ Local.bound q 3 1 ∧ ∀ X ∈ D.L, ∀ a : I → G × ℤ,
      (∀ i, a i ∈ D.A i X) → 0 < r * ((∑ i, (a i).2 : ℤ) : ℝ) → (X ∩ P).Nonempty := by
  obtain ⟨P, size, hit⟩ := Local.localTransversal V G I 3 {0} D.L univ (D.total r)
    (D.menu r) D.ring.closed D.empty (D.total_super r) (D.total_empty r)
    (D.menu_valid r) (D.menu_zero r) (mem_singleton_self _) (D.menu_safe r)
  rw [card_singleton] at size
  refine ⟨P, size.trans (bound_mono le), ?_⟩
  intro X hx a ha pos
  apply hit X hx
  rw [Int.cast_sum, mul_sum] at pos
  exact pos.trans_le (sum_le_sum fun i _ ↦ (D.best_spec r i hx).2 (a i) (ha i))

end LocalTransversal

theorem localTransversal :
    ∀ q : ℕ, ∃ k : ℕ, ∀ {G I V : Type} [AddCommGroup G] [Fintype G] [Fintype I]
      [Fintype V] [DecidableEq V], Fintype.card G ≤ q →
      ∀ L : Finset (Finset V), RingFamily L → ∅ ∈ L →
      ∀ scope : I → Finset V, (∀ i, (scope i).card ≤ 3) →
      ∀ A : I → Finset V → Finset (G × ℤ),
        (∀ i, ∀ X ∈ L, (A i X).Nonempty) →
        (∀ i, ∀ X ∈ L, ∀ Y ∈ L, X ∩ scope i = Y ∩ scope i → A i X = A i Y) →
        (∀ i, ∀ X ∈ L, ∀ Y ∈ L, ∀ a ∈ A i X, ∀ b ∈ A i Y,
          ∃ c ∈ A i (X ∩ Y), ∃ d ∈ A i (X ∪ Y), c + d = a + b) →
      ∀ a₀ : I → G × ℤ, (∀ i, a₀ i ∈ A i ∅) →
        (∀ i, ∀ a ∈ A i ∅, a.2 = (a₀ i).2) →
        (∀ X ∈ L, ∀ a : I → G × ℤ, (∀ i, a i ∈ A i X) →
          (∑ i, (a i).1) = ∑ i, (a₀ i).1 → (∑ i, (a i).2) = 0) →
        ∃ P : Finset V, P.card ≤ k ∧ ∀ X ∈ L, ∀ a : I → G × ℤ,
          (∀ i, a i ∈ A i X) → (∑ i, (a i).2) ≠ 0 → (X ∩ P).Nonempty := by
  intro q
  refine ⟨2 * Local.bound q 3 1, ?_⟩
  intro G I V _ _ _ _ _ le L ring empty scope size A ne depends uncross a₀ mem fixed zero
  let D : LocalTransversal.Data G I V :=
    ⟨L, ring, empty, scope, size, A, ne, depends, uncross, a₀, mem, fixed, zero⟩
  obtain ⟨P, hp, pos⟩ := D.signed le 1
  obtain ⟨Q, hq, neg⟩ := D.signed le (-1)
  refine ⟨P ∪ Q, ?_, ?_⟩
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hp hq)
  intro X hx a ha nz
  rcases lt_or_gt_of_ne nz with lt|gt
  · obtain ⟨v, hv⟩ := neg X hx a ha (by rw [neg_one_mul, neg_pos]; exact_mod_cast lt)
    obtain ⟨vx, vq⟩ := mem_inter.mp hv
    exact ⟨v, mem_inter.mpr ⟨vx, mem_union_right _ vq⟩⟩
  obtain ⟨v, hv⟩ := pos X hx a ha (by rw [one_mul]; exact_mod_cast gt)
  obtain ⟨vx, vp⟩ := mem_inter.mp hv
  exact ⟨v, mem_inter.mpr ⟨vx, mem_union_left _ vp⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Useful pins at the lower endpoint

Apply the local transversal to the shifted domain. To hit an effective
Z, it suffices to hit a minimal effective W between the lower endpoint
and Z. Every pin found in the canonical difference of W is useful.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

theorem retain (hx : X ∈ D.L) (Z : Finset V) (hz : Z ∈ D.L)
    (xz : X ⊆ Z) (zy : Z ⊆ Y) (eff : D.Effective Z)
    (P : Finset V)
    (hit : ∀ W ∈ D.L, X ⊆ W → W ⊆ Y → D.Effective W → ((W \ X) ∩ P).Nonempty) :
    ∃ v ∈ P.filter (D.Useful X Y), v ∈ Z := by
  let candidates := D.L.filter fun W ↦ X ⊆ W ∧ W ⊆ Z ∧ D.Effective W
  obtain ⟨W, hw, min⟩ := candidates.exists_min_image card
    ⟨Z, mem_filter.mpr ⟨hz, xz, Subset.rfl, eff⟩⟩
  obtain ⟨mw, xw, wz, active⟩ := mem_filter.mp hw
  have minimal (B) (hb : B ∈ D.L) (xb : X ⊆ B) (bw : B ⊂ W) (eb : D.Effective B) :
      False :=
    (card_lt_card bw).not_ge (min B (mem_filter.mpr ⟨hb, xb, bw.1.trans wz, eb⟩))
  obtain ⟨v, hv⟩ := hit W mw xw (wz.trans zy) active
  obtain ⟨vw, vp⟩ := mem_inter.mp hv
  exact ⟨v, mem_filter.mpr ⟨vp, useful hx mw xw (wz.trans zy) active minimal vw⟩,
    wz (mem_sdiff.mp vw).1⟩

theorem bottom (q : ℕ) : ∃ k : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ (D : CutSystem I V G) (X Y : Finset V), X ∈ D.L → X ⊆ Y → D.Safe X Y X →
      ∃ P : Finset V, P.card ≤ k ∧ (∀ v ∈ P, D.Useful X Y v) ∧
        ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → D.Effective Z → ∃ v ∈ P, v ∈ Z := by
  obtain ⟨k, transversal⟩ := localTransversal q
  refine ⟨k, ?_⟩
  intro G V I _ _ _ _ _ size D X Y hx xy safe
  obtain ⟨quiet, a, ha, zero⟩ := safe
  have empty : ∅ ∈ shifted D X Y := mem_shift.mpr ⟨by simpa using hx, empty_subset _⟩
  have adm (i) : a i ∈ D.A i (X ∪ ∅) := by simpa using ha i
  have fixed' (i b) (hb : b ∈ D.A i (X ∪ ∅)) : b.2 = (a i).2 :=
    fixed quiet ha i b (by simpa using hb)
  obtain ⟨P, bound, hit⟩ := transversal size (shifted D X Y) shift_ring empty
    D.scope D.size (fun i U ↦ D.A i (X ∪ U))
    (fun i _ hu ↦ D.offers i _ (mem_shift.mp hu).1)
    (fun i _ hu _ hw ↦ shift_depends i hu hw)
    (fun i _ hu _ hw _ ha _ hb ↦ shift_uncross i hu hw ha hb)
    a adm fixed' (fun _ hu ↦ zero _ (mem_shift.mp hu).1 subset_union_left
      (union_subset xy (mem_shift.mp hu).2))
  refine ⟨P.filter (D.Useful X Y), (card_filter_le _ _).trans bound,
    fun _ hv ↦ (mem_filter.mp hv).2, ?_⟩
  intro Z hz xz zy eff
  apply retain hx Z hz xz zy eff P
  intro W hw xw wy active
  obtain ⟨b, hb, nz⟩ := active
  have repr := union_sdiff_of_subset xw
  exact hit _ (mem_shift.mpr ⟨by rwa [repr], sdiff_subset.trans wy⟩)
    b (fun i ↦ by rw [repr]; exact hb i) nz

end GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

end

/-!
# Useful pins separating every effective cut

Apply the lower endpoint bound in the original and reversed systems.
Each effective cut contains a pin from the first family and omits a
pin from the second.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset IntervalPins

theorem intervalPins : IntervalPins := by
  intro q
  obtain ⟨k, pins⟩ := bottom q
  refine ⟨k+k, ?_⟩
  intro G V I _ _ _ _ _ size D X Y hx hy xy safeX safeY
  obtain ⟨P, psize, goodP, hitP⟩ := pins size D X Y hx xy safeX
  obtain ⟨Q, qsize, goodQ, hitQ⟩ := pins size (reverse D) Yᶜ Xᶜ
    (mem_reverse.mpr (by simpa using hy)) (compl_subset_compl.mpr xy) (reverse_safe safeY)
  refine ⟨P ∪ Q, (card_union_le _ _).trans (Nat.add_le_add psize qsize), ?_, ?_⟩
  · intro v hv
    exact (mem_union.mp hv).elim (goodP v) fun h ↦ reverse_useful (goodQ v h)
  intro Z hz xz zy eff
  obtain ⟨v, vp, vz⟩ := hitP Z hz xz zy eff
  obtain ⟨w, wq, wz⟩ := hitQ Zᶜ (mem_reverse.mpr (by simpa using hz))
    (compl_subset_compl.mpr zy) (compl_subset_compl.mpr xz)
    (show D.Effective (Zᶜ)ᶜ by simpa using eff)
  exact ⟨v, mem_union_left _ vp, w, mem_union_right _ wq, vz, mem_compl.mp wz⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Charging upward cuts to the port packing limit

Use the indicator of a proper upper set as a potential. Each trace
coordinate is a difference of indicators on its occurrence. Thus a
family whose total indicator oscillates by at most one per occurrence
needs no correction in the packing limit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

open scoped Classical

noncomputable def bit {V : Type} (U : Set V) (x : V) : ℤ := if x ∈ U then 1 else 0

theorem bit_diff {V : Type} (U : Set V) (x y : V) : |bit U y - bit U x| ≤ 1 := by
  unfold bit
  split <;> split <;> decide

variable (h : D.Valid (.cographic v G) K P) (base : Fin v)
include h base

private theorem feasible_bit {U : Set (Fin v)} (proper : @UpCut _ (order D G) U) :
    D.Feasible (.cographic v G) (tension G (bit U)) := by
  have mono : Preserves D G (bit U) := by
    intro x y xy
    by_cases hx : x ∈ U
    · simp [bit, hx, proper.1 xy hx]
    simp only [bit, ite_eq_right hx]
    exact ite_nonneg zero_le_one le_rfl
  refine ⟨⟨bit U, fun _ ↦ rfl⟩, fun i ↦ allow_of_mono h base mono i ?_, ?_⟩
  · intro j
    rw [read_tension h base]
    exact bit_diff _ _ _
  · by_contra! zero
    obtain ⟨x, hx⟩ := proper.2.1
    obtain ⟨y, hy⟩ := proper.2.2
    have eq := constant_of_zero h (preserves_tied mono) zero x y
    simp [bit, hx, show y ∉ U from hy] at eq

theorem packed_cuts (m : ℕ) (U : Fin m → Set (Fin v))
    (proper : ∀ r, @UpCut _ (order D G) (U r))
    (osc : ∀ i, ∀ x ∈ occ D G base i, ∀ y ∈ occ D G base i,
      |∑ r, (bit (U r) y - bit (U r) x)| ≤ 1) : m ≤ K := by
  apply h.limit m (fun r ↦ tension G (bit (U r))) (fun r ↦ feasible_bit h base (proper r))
  intro i
  refine ⟨0, ⟨h.zero _, by rw [neg_zero]; exact h.zero _⟩, ?_⟩
  rw [add_zero]
  intro j
  rw [Finset.sum_apply]
  simp only [read_tension h base]
  exact osc i _ (mem_occ _ _ _ _ j) _ (mem_occ _ _ _ _ (j - 1))

theorem cut_bound : @CutLimit _ _ (order D G) (occ D G base) (K + 1) := by
  intro m U proper unique
  refine (packed_cuts h base m U proper ?_).trans (Nat.le_succ _)
  intro i x hx y hy
  have split (r) (ne : bit (U r) y - bit (U r) x ≠ 0) :
      Straddles (occ D G base i) (U r) := by
    by_cases inx : x ∈ U r <;> by_cases iny : y ∈ U r
    · simp [bit, inx, iny] at ne
    · exact ⟨⟨x, hx, inx⟩, y, hy, iny⟩
    · exact ⟨⟨y, hy, iny⟩, x, hx, inx⟩
    · simp [bit, inx, iny] at ne
  by_cases nz : ∃ r, bit (U r) y - bit (U r) x ≠ 0
  · obtain ⟨r, hr⟩ := nz
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · exact bit_diff _ _ _
    intro s _ ne
    exact by_contra fun no ↦ ne (unique i s r (split s no) (split r hr))
  push Not at nz
  simp [nz]

end GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

/-!
# Extreme classes in the comparison preorder

Distinct minimal classes give disjoint lower sets. Although two such
classes can touch the same occurrence, their indicator sum is binary
at each vertex. Passing to complements reverses differences. Duality
gives the same estimate for maximal classes.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

open Finset

variable {V : Type} [Preorder V] {k : ℕ}

private def GlobalLimit (V : Type) [Preorder V] (k : ℕ) : Prop :=
  ∀ m : ℕ, ∀ U : Fin m → Set V, (∀ i, UpCut (U i)) →
    (∀ x y, |∑ r, (bit (U r) y - bit (U r) x)| ≤ 1) → m ≤ k

omit [Preorder V] in
private theorem flip (U : Set V) (x y : V) :
    bit Uᶜ y - bit Uᶜ x = bit U x - bit U y := by
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [bit, hx, hy]

private theorem dual_limit (lim : GlobalLimit V k) : GlobalLimit Vᵒᵈ k := by
  intro m U up osc
  let C (i) : Set V := (U i)ᶜ
  have proper (i) : UpCut (C i) := by
    obtain ⟨x, hx⟩ := (up i).2.1
    exact ⟨fun _ _ le h v ↦ h ((up i).1 le v), (up i).2.2, x, fun h ↦ h hx⟩
  apply lim m C proper
  intro x y
  change |∑ r, (bit (U r)ᶜ (OrderDual.toDual y) - bit (U r)ᶜ (OrderDual.toDual x))| ≤ 1
  simp only [flip]
  exact osc (OrderDual.toDual y) (OrderDual.toDual x)

private theorem minimal_bound (lim : GlobalLimit V k) (A : Finset V)
    (minimal : ∀ x ∈ A, ∀ y, y ≤ x → x ≤ y)
    (anti : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) : A.card ≤ k + 1 := by
  classical
  by_cases small : A.card ≤ 1
  · omega
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let L (i : Fin A.card) : Set V := {x | x ≤ (f i).val}
  have proper (i) : UpCut (L i)ᶜ := by
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    refine ⟨fun _ _ h he lt ↦ he (h.trans lt), ?_, (f i).val, fun h ↦ h le_rfl⟩
    by_contra empty
    have all (x : V) : x ∈ L i := by_contra fun no ↦ empty ⟨x, no⟩
    exact ne ((anti u hu _ (f i).property (all u)).trans
      (anti v hv _ (f i).property (all v)).symm)
  have bound (x : V) : (∑ r, bit (L r) x) = 0 ∨ (∑ r, bit (L r) x) = 1 := by
    by_cases any : ∃ i, x ∈ L i
    · obtain ⟨i, hi⟩ := any
      right
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [bit, hi]
      intro j _ ne
      refine ite_eq_right (fun hj ↦ ne (f.injective (Subtype.ext ?_)))
      exact anti _ (f j).property _ (f i).property
        ((minimal _ (f j).property x hj).trans hi)
    · push Not at any
      left
      simp [bit, any]
  refine (lim A.card (fun i ↦ (L i)ᶜ) proper ?_).trans (Nat.le_succ _)
  intro x y
  simp only [flip, sum_sub_distrib]
  rw [abs_le]
  have hx := bound x
  have hy := bound y
  omega

private theorem extreme_bound [Fintype V] (lim : GlobalLimit V k) : Extremes V (k + 1) := by
  apply extremes_of_antichains (minimal_bound lim)
  intro A maximal anti
  exact minimal_bound (dual_limit lim) A maximal fun x hx y hy le ↦
    (anti y hy x hx le).symm

theorem extremes {I : Type} {a n v K : ℕ} {D : Ports I a n}
    {G : StarRefinement.Graph v a} {P : (Fin n → ℝ) → Prop}
    (h : D.Valid (.cographic v G) K P) (base : Fin v) :
    @Extremes (Fin v) (order D G) (K + 1) := by
  apply @extreme_bound _ (order D G) K _
  exact fun m U proper osc ↦ packed_cuts h base m U proper (fun _ x _ y _ ↦ osc x y)

end GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

/-!
# A graph on two copies of the channels

Each original arc goes from the first copy to the last copy. The
uncharged return arcs join any two channels at a common vertex.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

variable (P : Channels C V A)

/-- Return arcs in the split graph. -/
abbrev Link := {e : C × C // P.vertex e.1 = P.vertex e.2}

def graph (tag : A → H) : GainMultidigraph (C ⊕ C) (A ⊕ P.Link) H where
  tail := Sum.elim (fun a ↦ Sum.inl (P.first a)) (fun e ↦ Sum.inr e.val.1)
  head := Sum.elim (fun a ↦ Sum.inr (P.last a)) (fun e ↦ Sum.inl e.val.2)
  gain := Sum.elim tag (fun _ ↦ 0)

/-- Forget which copy of a channel was used. -/
def forget : C ⊕ C → C := Sum.elim id id

end GroupOptimization.DeltaModularIP.Shared.Packing.Channels

end
