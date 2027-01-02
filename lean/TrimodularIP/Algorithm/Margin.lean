import Mathlib

/-!
# Lemma 3.1 · Grid walk for fixed-margin separation

A query and its returned cut have rational entries. A possible target point
need only be real. We keep the paper's clipping rule, rounding down to the
grid of denominator 64 k^4 after each step, and the strict iteration cutoff.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Margin

open Finset

variable {k : ℕ}

abbrev Query (k : ℕ) := Fin k → ℚ
abbrev Point (k : ℕ) := Fin k → ℝ

def cube (w : Point k) : Prop := ∀ i, 0 ≤ w i ∧ w i ≤ 1

def unitCut (a : Query k) : Prop := ∀ i, |(a i : ℝ)| ≤ 1

def product (a : Query k) (w : Point k) (y : Query k) : ℝ :=
  ∑ i, (a i : ℝ) * (w i - (y i : ℝ))

def distSq (y : Query k) (w : Point k) : ℝ :=
  ∑ i, ((y i : ℝ) - w i)^2

def mesh (k : ℕ) : ℕ := 64 * k^4
def eps (k : ℕ) : ℚ := 1 / (4 * k)
def eta (k : ℕ) : ℚ := 1 / (4 * (k : ℚ)^2)
def clip (x : ℚ) : ℚ := max 0 (min 1 x)
def down (k : ℕ) (x : ℚ) : ℚ := (⌊(mesh k : ℚ) * x⌋ : ℚ) / (mesh k : ℚ)
def step (y a : Query k) : Query k :=
  fun i ↦ down k (clip (y i + eta k * a i))

/-- An explicit bounded integer numerator at the common denominator. -/
def OnGrid (y : Query k) : Prop :=
  ∀ i, ∃ n : ℕ, n ≤ mesh k ∧ y i = (n : ℚ) / mesh k

theorem clip_bounds (x : ℚ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem mesh_pos (hk : 0 < k) : 0 < mesh k := by unfold mesh; positivity

theorem down_bounds (hk : 0 < k) (x : ℚ) :
    down k x ≤ x ∧ x - down k x ≤ 1 / (mesh k : ℚ) := by
  have hm : 0 < (mesh k : ℚ) := by exact_mod_cast mesh_pos hk
  unfold down
  constructor
  · exact (div_le_iff₀ hm).mpr (by simpa [mul_comm] using Int.floor_le ((mesh k : ℚ) * x))
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]
    linarith [Int.lt_floor_add_one ((mesh k : ℚ) * x)]

theorem step_grid (y a : Query k) : OnGrid (step y a) := by
  intro i
  let x := clip (y i + eta k * a i)
  have hx : 0 ≤ x ∧ x ≤ 1 := clip_bounds _
  have h0 : 0 ≤ ⌊(mesh k : ℚ) * x⌋ := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hx.1)
  have h1 : (⌊(mesh k : ℚ) * x⌋ : ℚ) ≤ (mesh k : ℚ) :=
    (Int.floor_le _).trans (mul_le_of_le_one_right (by positivity) hx.2)
  refine ⟨⌊(mesh k : ℚ) * x⌋.toNat, ?_, ?_⟩
  · have : ⌊(mesh k : ℚ) * x⌋ ≤ (mesh k : ℤ) := by exact_mod_cast h1
    omega
  · change down k x = _
    unfold down
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg h0).symm

theorem grid_cube (hk : 0 < k) {y : Query k} (hy : OnGrid y) :
    cube (fun i ↦ (y i : ℝ)) := by
  intro i
  obtain ⟨n,hn,eq⟩ := hy i
  have hm := mesh_pos hk
  change 0 ≤ (y i : ℝ) ∧ (y i : ℝ) ≤ 1
  rw [eq]
  push_cast
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hn)⟩

theorem clip_sq {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) (x : ℚ) :
    ((clip x : ℝ) - w)^2 ≤ ((x : ℝ) - w)^2 := by
  rcases le_total x 0 with hx|hx
  · rw [clip, max_eq_left ((min_le_right _ _).trans hx)]
    have : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    push_cast
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this hw.1]
  rcases le_total x 1 with hx'|hx'
  · rw [clip, min_eq_right hx', max_eq_right hx]
  rw [clip, min_eq_left hx', max_eq_right zero_le_one]
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx'
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr hw.2)]

/-- The square of the distance can increase by at most two mesh widths
per coordinate at the rounding stage. -/
theorem down_sq (hk : 0 < k) {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 1)
    {x : ℚ} (hx : 0 ≤ x) :
    ((down k x : ℝ) - w)^2 ≤ ((x : ℝ) - w)^2 + 2 / (mesh k : ℝ) := by
  obtain ⟨hu,hl⟩ := down_bounds hk x
  have low : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have low' : (0 : ℝ) ≤ down k x := by
    have ht : 0 ≤ ⌊(mesh k : ℚ) * x⌋ := Int.floor_nonneg.mpr (by positivity)
    unfold down
    positivity
  have h1 : (down k x : ℝ) ≤ x := by exact_mod_cast hu
  have h2 : (x : ℝ) - down k x ≤ 1 / (mesh k : ℝ) := by
    have h : ((x - down k x : ℚ) : ℝ) ≤ ((1 / (mesh k : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hl
    simpa using h
  rw [show (2 : ℝ) / mesh k = 2 * (1 / mesh k : ℝ) by ring]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ (x : ℝ) + down k x + 2 * (1 - w) by linarith [hw.2])]

theorem one_coord (hk : 0 < k) {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 1)
    (y a : ℚ) (ha : |(a : ℝ)| ≤ 1) :
    ((down k (clip (y + eta k * a)) : ℝ) - w)^2 ≤
      ((y : ℝ) - w)^2 - (2 * (eta k : ℝ)) * ((a : ℝ) * (w - y)) +
      ((eta k : ℝ)^2 + 2 / (mesh k : ℝ)) := by
  refine (down_sq hk hw (clip_bounds _).1).trans ?_
  refine (add_le_add_left (clip_sq hw _) _).trans ?_
  have hsq : (a : ℝ)^2 ≤ 1 := by
    obtain ⟨ha1,ha2⟩ := abs_le.mp ha
    nlinarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (eta k : ℝ))]

theorem decrease (hk : 0 < k) (y a : Query k) {w : Point k}
    (hw : cube w) (ha : unitCut a) (sep : (eps k : ℝ) ≤ product a w y) :
    distSq (step y a) w + 1 / (32 * (k : ℝ)^3) ≤ distSq y w := by
  have estimate := sum_le_sum (s := univ) fun i _ ↦ one_coord hk (hw i) (y i) (a i) (ha i)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at estimate
  change distSq (step y a) w ≤ distSq y w - (2 * (eta k : ℝ)) * product a w y +
    (k : ℝ) * ((eta k : ℝ)^2 + 2 / mesh k) at estimate
  have hm : 0 ≤ (2 * (eta k : ℝ)) := by unfold eta; positivity
  have algebra : 2 * (eta k : ℝ) * eps k =
      (k : ℝ) * ((eta k : ℝ)^2 + 2 / mesh k) + 1 / (32 * (k : ℝ)^3) := by
    unfold eps eta mesh
    push_cast
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
    ring
  linarith only [estimate, mul_le_mul_of_nonneg_left sep hm, algebra]

/-- A reply either supplies a halting answer or a separating row. -/
abbrev Reply (k : ℕ) (α : Type) := Sum α (Query k)

variable {α : Type} {S : Set (Point k)} {accept : α → Prop}

def Valid (S : Set (Point k)) (accept : α → Prop) (y : Query k) (δ : ℝ) :
    Reply k α → Prop
  | .inl b => accept b
  | .inr a => unitCut a ∧ ∀ w ∈ S, δ ≤ product a w y

/-- The loop has no access to S. One invocation of the query routine per step. -/
def walk (f : Query k → Reply k α) : ℕ → Query k → Option α
  | 0, _ => none
  | j+1, y => match f y with
    | .inl b => some b
    | .inr a => walk f j (step y a)

/-- A loop invariant that accounts for the full potential decrement on
each non-halting step, even when S is not rational or convex. -/
theorem walk_spec (hk : 0 < k) (bound : ∀ w ∈ S, cube w)
    {f : Query k → Reply k α}
    (hf : ∀ y, OnGrid y → Valid S accept y (eps k) (f y))
    (j : ℕ) (y : Query k) (hy : OnGrid y) :
    match walk f j y with
    | some b => accept b
    | none => ∀ w ∈ S, (j : ℝ) * (1 / (32 * (k : ℝ)^3)) ≤ distSq y w := by
  induction j generalizing y with
  | zero =>
    intro w _
    simp only [Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  | succ j ih =>
    have valid := hf y hy
    rw [walk]
    cases h : f y with
    | inl b => rw [h] at valid; exact valid
    | inr a =>
      rw [h] at valid
      obtain ⟨ha,hs⟩ := valid
      specialize ih _ (step_grid y a)
      simp only
      cases progress : walk f j (step y a) with
      | some b => rw [progress] at ih; exact ih
      | none =>
        rw [progress] at ih
        intro w hw
        have hw' := hs w hw
        have hwc : cube w := bound w hw
        rw [Nat.cast_succ, add_mul, one_mul]
        exact (add_le_add_left (ih w hw) _).trans (decrease hk y a hwc ha hw')

/-- Exactly the cutoff from Lemma 3.1. Exhausting the loop proves S empty. -/
theorem fixedMarginSearch (hk : 0 < k) (bound : ∀ w ∈ S, cube w)
    {f : Query k → Reply k α}
    (hf : ∀ y, OnGrid y → Valid S accept y (eps k) (f y)) :
    match walk f (32 * k^4 + 1) 0 with
    | some b => accept b
    | none => S = ∅ := by
  have g : OnGrid (0 : Query k) := fun _ ↦ ⟨0,Nat.zero_le _,by simp⟩
  have h := walk_spec hk bound hf (32 * k^4 + 1) 0 g
  cases he : walk f (32 * k^4 + 1) 0 with
  | some b => rw [he] at h; exact h
  | none =>
    rw [he] at h
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    have upper : distSq 0 w ≤ (k : ℝ) := by
      have hc : ∑ _i : Fin k, (1 : ℝ) = k := by simp
      rw [← hc]
      refine sum_le_sum fun i _ ↦ ?_
      obtain ⟨lo,hi⟩ := bound w hw i
      simp only [Pi.zero_apply, Rat.cast_zero, zero_sub, neg_sq]
      nlinarith
    have lower := (h w hw).trans upper
    push_cast at lower
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp at lower
    nlinarith

def liftQ (u : Query k) : Point k := fun i ↦ (u i : ℝ)

/-- The error made by querying an infinity-norm projection within ε is
at most k ε = 1/4. -/
theorem shift_near (hk : 0 < k) {a y u : Query k} (ha : unitCut a)
    (huy : ∀ i, |u i - y i| ≤ eps k) {w : Point k}
    (hw : (1 : ℝ) / 2 ≤ product a w u) : (eps k : ℝ) ≤ product a w y := by
  have err : product a w u - product a w y ≤ (k : ℝ) * eps k := by
    unfold product
    rw [← sum_sub_distrib]
    have he : (∑ _i : Fin k, (eps k : ℝ)) = (k : ℝ) * eps k := by simp
    rw [← he]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, sub_sub_sub_cancel_left]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm]
    have hc : |(u i : ℝ) - y i| ≤ (eps k : ℝ) := by exact_mod_cast huy i
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans hc
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) * eps k = 1 / 4 := by
    unfold eps
    push_cast
    have : (0 : ℝ) < k := by linarith
    field_simp
  have hp : 0 ≤ (eps k : ℝ) := by unfold eps; positivity
  linarith [mul_le_mul_of_nonneg_right h1 hp]

/-- A near projection can be sent to the oracle. A far projection yields
a separating row without calling the oracle. -/
inductive Projection (k : ℕ) where
  | near (u : Query k)
  | far (a : Query k)

def Projection.ValidFor (X : Set (Point k)) (y : Query k) : Projection k → Prop
  | .near u => liftQ u ∈ X ∧ ∀ i, |u i - y i| ≤ eps k
  | .far a => unitCut a ∧ ∀ w ∈ X, (eps k : ℝ) < product a w y

def ask (proj : Query k → Projection k) (oracle : Query k → Reply k α)
    (y : Query k) : Reply k α :=
  match proj y with
  | .near u => oracle u
  | .far a => .inr a

/-- The two ways to construct a cut for one iteration in Lemma 3.1. -/
theorem ask_valid (hk : 0 < k) {X : Set (Point k)} (sub : S ⊆ X)
    {proj : Query k → Projection k} {oracle : Query k → Reply k α}
    (hp : ∀ y, OnGrid y → Projection.ValidFor X y (proj y))
    (ho : ∀ u, liftQ u ∈ X → Valid S accept u (1 / 2) (oracle u))
    (y : Query k) (hy : OnGrid y) :
    Valid S accept y (eps k) (ask proj oracle y) := by
  have h := hp y hy
  unfold ask
  cases eq : proj y with
  | near u =>
    rw [eq] at h
    obtain ⟨hu,huy⟩ := h
    have valid := ho u hu
    change Valid S accept y (eps k) (oracle u)
    cases ans : oracle u with
    | inl b => rw [ans] at valid; exact valid
    | inr a =>
      rw [ans] at valid
      exact ⟨valid.1,fun w hw ↦ shift_near hk valid.1 huy (valid.2 w hw)⟩
  | far a =>
    rw [eq] at h
    exact ⟨h.1,fun w hw ↦ (h.2 w (sub hw)).le⟩

/-- For dimension zero, one query on the unique point suffices whenever
the projected LP is nonempty. -/
theorem zero_dimension {X : Set (Point 0)} (hne : X.Nonempty)
    {T : Set (Point 0)} {oracle : Query 0 → Reply 0 α}
    (ho : ∀ u, liftQ u ∈ X → Valid T accept u (1 / 2) (oracle u)) :
    match oracle 0 with
    | .inl b => accept b
    | .inr _ => T = ∅ := by
  obtain ⟨x,hx⟩ := hne
  have ok := ho 0 (show liftQ (0 : Query 0) ∈ X from (Subsingleton.elim x _ : x = liftQ 0) ▸ hx)
  cases ans : oracle 0 with
  | inl b => rw [ans] at ok; exact ok
  | inr a =>
    rw [ans] at ok
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    have bad := ok.2 w hw
    norm_num [product] at bad

/-- With a projection routine for a nonempty X, no target description or
membership test for S is used. In positive dimension there are at most
32 k^4 + 1 oracle calls, all made on rational points of X. -/
theorem projectedSearch (hk : 0 < k) {X : Set (Point k)}
    (box : ∀ w ∈ X, cube w) (sub : S ⊆ X)
    {proj : Query k → Projection k} {oracle : Query k → Reply k α}
    (hp : ∀ y, OnGrid y → Projection.ValidFor X y (proj y))
    (ho : ∀ u, liftQ u ∈ X → Valid S accept u (1 / 2) (oracle u)) :
    match walk (ask proj oracle) (32 * k^4 + 1) 0 with
    | some b => accept b
    | none => S = ∅ :=
  fixedMarginSearch hk (fun w hw ↦ box w (sub hw)) (ask_valid hk sub hp ho)

end GroupOptimization.TrimodularIP.Margin
