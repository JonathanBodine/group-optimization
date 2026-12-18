import GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma

/-!
# Partial integral assignments in a finite box

Claim 15.B. Endpoints can be arbitrarily far from the origin.
Only a width parameter is used as loop fuel. Reversed endpoints and empty
sets of columns are allowed.
-/

namespace GroupOptimization.IP

open Polyhedra

/-- Two finite integer endpoints per coordinate. -/
structure Window (n : ℕ) where
  lo : Vec ℤ n
  hi : Vec ℤ n

namespace Window

variable {n R : ℕ} {W : Window n} {j : Fin n} {s : List (Fin n)} {x y : Vec ℤ n}

def Short (W : Window n) (R : ℕ) : Prop := ∀ j, W.hi j - W.lo j ≤ (R : ℤ)

def Contains (W : Window n) (x : Vec ℤ n) : Prop :=
  ∀ i, W.lo i ≤ x i ∧ x i ≤ W.hi i

def Partial (W : Window n) (s : List (Fin n)) (x : Vec ℤ n) : Prop :=
  ∀ i, if i ∈ s then W.lo i ≤ x i ∧ x i ≤ W.hi i else x i = 0

@[simp] theorem partial_nil : W.Partial [] x ↔ x = 0 := by
  simp [Partial, funext_iff]

@[simp] theorem partial_all : W.Partial (List.finRange n) x ↔ W.Contains x := by
  simp [Partial, Contains]

/-- A common offset to measure the partial reading vectors. -/
def offset (W : Window n) (s : List (Fin n)) : Vec ℤ n :=
  fun i ↦ if i ∈ s then W.lo i else 0

theorem Partial.close (h : W.Partial s x) (hs : W.Short R) (i : Fin n) :
    |(x - W.offset s) i| ≤ (R : ℤ) := by
  have hx := h i
  rw [abs_le, Pi.sub_apply, offset]
  split <;> simp_all only [ite_true, ite_false] <;> have := hs i <;> omega

/-- The finite list of permitted unit-coordinate moves. -/
def choices (W : Window n) (R : ℕ) (j : Fin n) : List (Vec ℤ n) :=
  ((List.range (R+1)).filter (fun (k : ℕ) ↦ decide (W.lo j + (k : ℤ) ≤ W.hi j))).map
    (fun (k : ℕ) ↦ Pi.single j (W.lo j + (k : ℤ)))

theorem choices_length (W : Window n) (R : ℕ) (j : Fin n) :
    (W.choices R j).length ≤ R + 1 := by
  rw [choices, List.length_map]
  exact List.length_filter_le .. |>.trans (List.length_range.le)

theorem mem_choices (hs : W.Short R) :
    y ∈ W.choices R j ↔ ∃ z, W.lo j ≤ z ∧ z ≤ W.hi j ∧ Pi.single j z = y := by
  simp only [choices, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨_, hk⟩, rfl⟩
    exact ⟨_, by omega, hk, rfl⟩
  rintro ⟨z, hl, hu, rfl⟩
  refine ⟨(z - W.lo j).toNat, ⟨?_, ?_⟩, ?_⟩
  · have := hs j
    omega
  · omega
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]

/-- Add one available move, without modifying already assigned columns. -/
theorem Partial.add (h : W.Partial s x) (hj : j ∉ s) (hs : W.Short R)
    (hy : y ∈ W.choices R j) : W.Partial (j :: s) (x + y) := by
  obtain ⟨z, hl, hu, rfl⟩ := (mem_choices hs).mp hy
  intro i
  have hx := h i
  by_cases he : i = j
  · subst i
    rw [ite_eq_right hj] at hx
    simpa [hx] using And.intro hl hu
  simpa [he] using hx

/-- Peel a specified coordinate off an arbitrary partial assignment. -/
theorem Partial.split (h : W.Partial (j :: s) x) (hj : j ∉ s) (hs : W.Short R) :
    ∃ u, W.Partial s u ∧ ∃ y ∈ W.choices R j, u + y = x := by
  have hx := h j
  rw [ite_eq_left List.mem_cons_self] at hx
  refine ⟨x - Pi.single j (x j), ?_, _, (mem_choices hs).mpr ⟨x j, hx.1, hx.2, rfl⟩,
    sub_add_cancel _ _⟩
  intro i
  by_cases he : i = j
  · subst i
    simp [hj]
  simpa [he] using h i

end Window

end GroupOptimization.IP
/-!
# Least-cost representatives for a finite list

Claim 15.B. A deterministic scan keeps one witness at each
distinct key, preserving a minimum cost. No ordering on the keys or
enumeration of an ambient group is necessary.
-/

namespace GroupOptimization.IP.Representatives

variable {α β : Type} (key : α → β) (cost : α → ℚ) [DecidableEq β]

/-- Replace the first matching key if its new candidate costs less. -/
def offer (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if key x = key y then (if cost x < cost y then x else y) :: ys
    else y :: offer x ys

/-- Process from right to left, keeping the last tie. -/
def compact : List α → List α
  | [] => []
  | x :: xs => offer key cost x (compact xs)

theorem offer_sub (x : α) (xs : List α) : offer key cost x xs ⊆ x :: xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons y ys ih =>
    rw [offer]
    split
    · split
      · exact List.cons_subset_cons x (List.subset_cons_of_subset y (List.Subset.refl _))
      exact List.subset_cons_of_subset x (List.Subset.refl _)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp
    rcases List.mem_cons.mp (ih hz) with rfl | hz <;> simp [hz]

theorem compact_sub (xs : List α) : compact key cost xs ⊆ xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons x xs ih => exact List.Subset.trans (offer_sub key cost x _) (List.cons_subset_cons x ih)

theorem offer_nodup (x : α) {xs : List α} (h : (xs.map key).Nodup) :
    ((offer key cost x xs).map key).Nodup := by
  induction xs with
  | nil => simp [offer]
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [offer]
    split
    next he =>
      split
      · rwa [List.map_cons, he, List.nodup_cons]
      rwa [List.map_cons, List.nodup_cons]
    next he =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hy
      obtain ⟨z, hz, heq⟩ := List.mem_map.mp hy
      rcases List.mem_cons.mp (offer_sub key cost x _ hz) with rfl | hz
      · exact he heq
      exact h.1 (List.mem_map.mpr ⟨z, hz, heq⟩)

theorem compact_nodup (xs : List α) : ((compact key cost xs).map key).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih => exact offer_nodup key cost x ih

/-- A witness with this key at no higher cost is present. -/
def Covers (xs : List α) (x : α) : Prop :=
  ∃ y ∈ xs, key y = key x ∧ cost y ≤ cost x

theorem offer_covers (x : α) (xs : List α) {z : α} (hz : z ∈ x :: xs) :
    Covers key cost (offer key cost x xs) z := by
  induction xs with
  | nil => exact ⟨z, hz, rfl, le_rfl⟩
  | cons y ys ih =>
    rw [offer]
    split
    next he =>
      split
      next lt =>
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨_, List.mem_cons_self, rfl, le_rfl⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self, he, lt.le⟩
        exact ⟨_, List.mem_cons_of_mem _ h, rfl, le_rfl⟩
      next le =>
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨_, List.mem_cons_self, he.symm, le_of_not_gt le⟩
        exact ⟨_, h, rfl, le_rfl⟩
    by_cases h : z = y
    · subst z
      exact ⟨_, List.mem_cons_self, rfl, le_rfl⟩
    have hz' : z ∈ x :: ys := by simpa [h] using hz
    obtain ⟨u, hu, hk, hc⟩ := ih hz'
    exact ⟨u, List.mem_cons_of_mem _ hu, hk, hc⟩

theorem compact_covers {xs : List α} {x : α} (hx : x ∈ xs) :
    Covers key cost (compact key cost xs) x := by
  induction xs with
  | nil => exact (List.not_mem_nil hx).elim
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact offer_covers key cost _ _ List.mem_cons_self
    obtain ⟨z, hz, he, hc⟩ := ih h
    obtain ⟨u, hu, hk, hu'⟩ := offer_covers key cost y _ (List.mem_cons_of_mem _ hz)
    exact ⟨u, hu, hk.trans he, hu'.trans hc⟩

end GroupOptimization.IP.Representatives
/-!
# Dynamic programming for bounded integer variables

Claim 15.B. The key may be any additive image. Each stage of
the scan stores actual assignment vectors. After expanding one column
we keep only one least-cost representative of each key.
-/

namespace GroupOptimization.IP.Window

open Polyhedra Representatives

variable {n R : ℕ} {β : Type} [AddCommGroup β] [DecidableEq β]
variable {W : Window n} {j : Fin n} {s : List (Fin n)} {x : Vec ℤ n}

/-- The uncompressed list at one iteration. -/
def grow (W : Window n) (R : ℕ) (j : Fin n) (xs : List (Vec ℤ n)) : List (Vec ℤ n) :=
  (xs ×ˢ W.choices R j).map fun p ↦ p.1 + p.2

variable (key : Vec ℤ n →+ β) (c : Vec ℚ n)

/-- Process the indicated columns from right to left. -/
def scan (W : Window n) (R : ℕ) (key : Vec ℤ n →+ β) (c : Vec ℚ n) :
    List (Fin n) → List (Vec ℤ n)
  | [] => [0]
  | j :: s => compact key (evaluate c) (W.grow R j (scan W R key c s))

theorem scan_keys (W : Window n) (R : ℕ) (s : List (Fin n)) :
    ((W.scan R key c s).map key).Nodup := by
  cases s with
  | nil => simp [scan]
  | cons j s => exact compact_nodup _ _ _

theorem scan_sound (hw : W.Short R) (hs : s.Nodup) (hx : x ∈ W.scan R key c s) :
    W.Partial s x := by
  induction s generalizing x with
  | nil =>
    rw [scan, List.mem_singleton] at hx
    exact partial_nil.mpr hx
  | cons j s ih =>
    rw [List.nodup_cons] at hs
    obtain ⟨⟨u, v⟩, hm, rfl⟩ := List.mem_map.mp (compact_sub key (evaluate c) _ hx)
    obtain ⟨hu, hv⟩ := List.mem_product.mp hm
    exact (ih hs.2 hu).add hs.1 hw hv

theorem scan_complete (hw : W.Short R) (hs : s.Nodup) (hx : W.Partial s x) :
    Covers key (evaluate c) (W.scan R key c s) x := by
  induction s generalizing x with
  | nil =>
    obtain rfl := partial_nil.mp hx
    exact ⟨_, List.mem_singleton_self _, rfl, le_rfl⟩
  | cons j s ih =>
    rw [List.nodup_cons] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := hx.split hs.1 hw
    obtain ⟨y, hy, he, hc⟩ := ih hs.2 hu
    have hm : y + v ∈ W.grow R j (W.scan R key c s) :=
      List.mem_map.mpr ⟨(y, v), List.mem_product.mpr ⟨hy, hv⟩, rfl⟩
    obtain ⟨z, hz, hk, hd⟩ := compact_covers key (evaluate c) hm
    refine ⟨z, hz, hk.trans ?_, hd.trans ?_⟩
    · rw [map_add, map_add, he]
    simp only [evaluate, Pi.add_apply, add_smul, Finset.sum_add_distrib] at hc ⊢
    exact add_le_add_left hc _

/-- The complete table for the specified finite box. -/
def table (W : Window n) (R : ℕ) (key : Vec ℤ n →+ β) (c : Vec ℚ n) :=
  W.scan R key c (List.finRange n)

/-- One least-cost assignment for each attainable key and no other entries. -/
theorem table_correct (hw : W.Short R) :
    let xs := W.table R key c
    (xs.map key).Nodup ∧ (∀ y ∈ xs, W.Contains y) ∧
    ∀ x, W.Contains x → Covers key (evaluate c) xs x := by
  refine ⟨scan_keys .., fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · exact partial_all.mp (scan_sound key c hw (List.nodup_finRange _) hy)
  exact scan_complete key c hw (List.nodup_finRange _) (partial_all.mpr hx)

end GroupOptimization.IP.Window
/-!
# Counting bounded readings at low rank

Claim 15.B. We store the full vector of partial row sums. An
existential row basis bounds how many different vectors occur, without a
basis computation in the algorithm. In particular, a rank-h submatrix with
entries in [−Δ,Δ] has at most (2Δ+1)^h distinct columns.
-/

namespace GroupOptimization.IP

open Polyhedra Matrix Finset Submodule GroupConstrainedIP.Distance

variable {p n B r : ℕ} {A : Mat ℤ p n}

theorem cast_mulVec (T : Mat ℤ p n) (d : Vec ℤ n) :
    intVec ℚ (T *ᵥ d) = T.map (Int.castRingHom ℚ) *ᵥ intVec ℚ d :=
  funext fun i ↦ (Int.castRingHom ℚ).map_mulVec T d i

theorem dot_bound {u v : Vec ℤ n} {a b : ℕ} (hu : ∀ i, |u i| ≤ (a : ℤ))
    (hv : ∀ i, |v i| ≤ (b : ℤ)) : |u ⬝ᵥ v| ≤ ((n * (a * b) : ℕ) : ℤ) := by
  calc
    _ ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (a : ℤ) * b := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) (Int.natCast_nonneg _)
    _ = _ := by simp

private def linearValue {H : Type} [AddCommGroup H] (a : Fin n → H) : Vec ℤ n →+ H where
  toFun := evaluate a
  map_zero' := by simp [evaluate]
  map_add' x y := by simp [evaluate, add_smul, sum_add_distrib]

/-- At most rank A coordinates distinguish all vectors in the column space. -/
theorem probe (A : Mat ℤ p n) :
    ∃ (s : ℕ) (I : Fin s → Fin p), s = (A.map (Int.castRingHom ℚ)).rank ∧
      ∀ x y : Vec ℤ n, (∀ j, (A *ᵥ x) (I j) = (A *ᵥ y) (I j)) → A *ᵥ x = A *ᵥ y := by
  let M := A.map (Int.castRingHom ℚ)
  obtain ⟨s, I, hs, _, he⟩ := column_basis Mᵀ
  rw [rank_transpose] at hs
  rw [range_mulVecLin, range_mulVecLin] at he
  refine ⟨s, I, hs, fun x y hx ↦ ?_⟩
  have ho : ∀ w ∈ span ℚ (Set.range Mᵀ.col), w ⬝ᵥ intVec ℚ x = w ⬝ᵥ intVec ℚ y := by
    rw [← he]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      change (A.map (Int.castRingHom ℚ) *ᵥ intVec ℚ x) (I j) =
        (A.map (Int.castRingHom ℚ) *ᵥ intVec ℚ y) (I j)
      rw [← cast_mulVec, ← cast_mulVec]
      exact congrArg (Int.cast (R := ℚ)) (hx j)
    | zero => simp
    | add a b _ _ ha hb => rw [add_dotProduct, add_dotProduct, ha, hb]
    | smul a v _ h => rw [smul_dotProduct, smul_dotProduct, h]
  ext i
  have hh := ho _ (subset_span (Set.mem_range_self i))
  change (A.map (Int.castRingHom ℚ) *ᵥ intVec ℚ x) i =
    (A.map (Int.castRingHom ℚ) *ᵥ intVec ℚ y) i at hh
  rw [← cast_mulVec, ← cast_mulVec] at hh
  exact Int.cast_injective (α := ℚ) hh

/-- Width measured around an arbitrary translation. The bound is
independent of the size of that translation. -/
theorem reading_count (hr : (A.map (Int.castRingHom ℚ)).rank ≤ r)
    (S : Finset (Vec ℤ p)) (b : Vec ℤ p)
    (hm : ∀ v ∈ S, ∃ x, A *ᵥ x = v)
    (hb : ∀ v ∈ S, ∀ i, |v i - b i| ≤ (B : ℤ)) :
    S.card ≤ (2 * B + 1) ^ r := by
  obtain ⟨s, I, hs, hi⟩ := probe A
  let D := Icc (-(B : ℤ)) (B : ℤ)
  let f : S → Fin s → D := fun v j ↦
    ⟨v.val (I j) - b (I j), mem_Icc.mpr (abs_le.mp (hb _ v.property _))⟩
  have hf : Function.Injective f := by
    intro v w h
    obtain ⟨x, hx⟩ := hm _ v.property
    obtain ⟨y, hy⟩ := hm _ w.property
    apply Subtype.ext
    rw [← hx, ← hy]
    apply hi
    intro j
    rw [hx, hy]
    exact sub_left_inj.mp (congrArg Subtype.val (congrFun h j))
  have hc : D.card = 2 * B + 1 := by
    unfold D
    rw [Int.card_Icc]
    omega
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_pi_const, Fintype.card_coe, hc] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (hs.trans_le hr))

end GroupOptimization.IP

/-!
# The exceptional-column cost table

Claim 15.B. Direct enumeration of all assignments would be
exponential in the number of exceptional columns. Here each partial table
has size polynomial in the dimensions and width for fixed rank, entry bound
and group. We never calculate a row basis or reconstruct missing readings.
-/

namespace GroupOptimization.IP.Window

open Polyhedra Matrix Finset Representatives

variable {p n h Δ R : ℕ} {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Mat ℤ p n} {W : Window n}

/-- Partial or complete output to the remaining variables. -/
def effect (A : Mat ℤ p n) (γ : Vec G n) : Vec ℤ n →+ Vec ℤ p × G :=
  A.mulVecLin.toAddMonoidHom.prod (linearValue γ)

omit [DecidableEq G] [Fintype G] in
/-- The full key is compared directly. -/
theorem effect_eq (A : Mat ℤ p n) (γ : Vec G n) (x y : Vec ℤ n) :
    effect A γ x = effect A γ y ↔
      A *ᵥ x = A *ᵥ y ∧ evaluate γ x = evaluate γ y :=
  Prod.mk.injEq .. |>.to_iff

/-- Fixed-rank polynomial bound for each frontier. -/
def capacity (n R Δ h m : ℕ) := (2 * (n * (Δ * R)) + 1) ^ h * m

variable (γ : Vec G n) (c : Vec ℚ n)

theorem scan_length (hr : (A.map (Int.castRingHom ℚ)).rank ≤ h)
    (ha : ∀ i j, |A i j| ≤ (Δ : ℤ)) (hw : W.Short R)
    {s : List (Fin n)} (hs : s.Nodup) :
    (W.scan R (effect A γ) c s).length ≤ capacity n R Δ h (Fintype.card G) := by
  let xs := W.scan R (effect A γ) c s
  let S := xs.toFinset.image A.mulVec
  have hS : S.card ≤ (2 * (n * (Δ * R)) + 1) ^ h := by
    apply reading_count hr _ (A *ᵥ W.offset s)
    · intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact ⟨x, rfl⟩
    intro v hv i
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have h := scan_sound (effect A γ) c hw hs (List.mem_toFinset.mp hx)
    rw [← Pi.sub_apply, ← mulVec_sub]
    exact dot_bound (ha i) (h.close hw)
  have hm : (xs.map (effect A γ)).toFinset ⊆ S ×ˢ (univ : Finset G) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact mem_product.mpr ⟨mem_image_of_mem A.mulVec (List.mem_toFinset.mpr hx), mem_univ _⟩
  have hh := card_le_card hm
  rw [List.toFinset_card_of_nodup (scan_keys ..), List.length_map, card_product, card_univ] at hh
  exact hh.trans (Nat.mul_le_mul_right _ hS)

end GroupOptimization.IP.Window
