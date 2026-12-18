import GroupOptimization.Minimization.Selection
import GroupOptimization.Minimization.Denominators
import GroupOptimization.Algorithms.SubmodularMin

/-!
# Deterministic rational basis exchange

SchrijverSFM's column exchanges and invariants are already over the rationals. Here we select
an update deterministically, skip zero-weight columns, and prove the invariant after
every prefix. This step needs no magnitude bound on unqueried values.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open Machine GroupOptimization.SchrijverSFM
open scoped Matrix Classical

open private Reduction.Basis Reduction.Basis.slot Reduction.Basis.inv Reduction.Basis.weight
  Reduction.basisMat Reduction.Represents Reduction.emptyBasis Reduction.empty_rep
  Reduction.stepCap Reduction.absorb Reduction.insertCol
  Reduction.Update Reduction.Update.dummy Reduction.Update.blocked Reduction.Update.full
  Reduction.update_rep Reduction.update_old_or_new Reduction.cap_hits
  Reduction.basis_coordinates Reduction.basis_li
  from GroupOptimization.Algorithms.SubmodularMin

noncomputable section

/-- Initially r dummy unit columns. Each occupied slot indexes one input column. -/
abbrev Frame (r c : ℕ) := Reduction.Basis (Fin r) (Fin c)

namespace Frame

variable {r c : ℕ}

abbrev slot (b : Frame r c) := Reduction.Basis.slot b
abbrev inv (b : Frame r c) := Reduction.Basis.inv b
abbrev coef (b : Frame r c) := Reduction.Basis.weight b
abbrev mat (b : Frame r c) (A : Fin c → Fin r → ℚ) := Reduction.basisMat A (slot b)
abbrev origin (r c : ℕ) : Frame r c := Reduction.emptyBasis

abbrev Valid (b : Frame r c) (A : Fin c → Fin r → ℚ) (z : Fin r → ℚ) :=
  Reduction.Represents A z b

theorem identity (b : Frame r c) {A z} (h : b.Valid A z) : b.inv * b.mat A = 1 := h.1

theorem coefficients (b : Frame r c) {A z} (h : b.Valid A z) : b.coef = b.inv *ᵥ z := h.2.1

theorem nonnegative (b : Frame r c) {A z} (h : b.Valid A z) : ∀ i, 0 ≤ b.coef i := h.2.2.1

theorem dummy_zero (b : Frame r c) {A z} (h : b.Valid A z) :
    ∀ i, b.slot i = none → b.coef i = 0 := h.2.2.2

theorem coordinates (b : Frame r c) {A z} (h : b.Valid A z) : b.mat A *ᵥ b.coef = z :=
  Reduction.basis_coordinates h

theorem independent (b : Frame r c) {A z} (h : b.Valid A z) :
    LinearIndependent ℚ (fun j i ↦ b.mat A i j) :=
  Reduction.basis_li h

theorem mat_none (b : Frame r c) {i : Fin r} (h : b.slot i = none)
    (A : Fin c → Fin r → ℚ) (k) : b.mat A k i = if k = i then 1 else 0 := by
  unfold mat Reduction.basisMat
  rw [h]

theorem mat_some (b : Frame r c) {i : Fin r} {j} (h : b.slot i = some j)
    (A : Fin c → Fin r → ℚ) (k) : b.mat A k i = A j k := by
  unfold mat Reduction.basisMat
  rw [h]

abbrev cap (b : Frame r c) (x : Fin r → ℚ) (g : ℚ) := Reduction.stepCap b.coef x g
abbrev absorb (b : Frame r c) (x : Fin r → ℚ) (g : ℚ) : Frame r c := Reduction.absorb b x g
abbrev put (b : Frame r c) (j : Fin c) (x : Fin r → ℚ) (p : Fin r)
    (t g : ℚ) : Frame r c := Reduction.insertCol b j x p t g

def Dummy (b : Frame r c) (x : Fin r → ℚ) (i : Fin r) : Prop := b.slot i = none ∧ x i ≠ 0

def LeastCap (b : Frame r c) (x : Fin r → ℚ) (g : ℚ) (i : Fin r) : Prop :=
  ∀ j, b.cap x g i ≤ b.cap x g j

theorem exists_least [NeZero r] (b : Frame r c) (x : Fin r → ℚ) (g : ℚ) :
    ∃ i, b.LeastCap x g i := by
  obtain ⟨i, _, h⟩ := Finset.exists_min_image Finset.univ (b.cap x g) Finset.univ_nonempty
  exact ⟨i, fun j ↦ h j (Finset.mem_univ j)⟩

/-- Prioritize a nonzero dummy. Otherwise insert at a blocking row only when the full
weight cannot be absorbed. Both scans resolve ties by greatest index. -/
def advance [NeZero r] (b : Frame r c) (j : Fin c) (x : Fin r → ℚ) (g : ℚ) : Frame r c :=
  if h : ∃ i, b.Dummy x i then b.put j x (pick h) 0 g
  else
    let p := pick (b.exists_least x g)
    let t := b.cap x g p
    if t < g then b.put j x p t g else b.absorb x g

theorem cap_eq (b : Frame r c) (x : Fin r → ℚ) (g : ℚ) (i) :
    b.cap x g i = if x i < 0 then min g (b.coef i / -x i) else g := rfl

theorem cap_hits (b : Frame r c) (x : Fin r → ℚ) (g : ℚ) (i)
    (h : b.cap x g i < g) : x i ≠ 0 :=
  (Reduction.cap_hits (x := b.coef) (c := x) (i := i) rfl h).1.ne

theorem put_eq (b : Frame r c) (j : Fin c) (x : Fin r → ℚ) (p : Fin r) (t g : ℚ) :
    (b.put j x p t g).slot = Function.update b.slot p (some j) ∧
      (∀ i k, (b.put j x p t g).inv i k =
        if i = p then b.inv p k / x p else b.inv i k - x i * (b.inv p k / x p)) ∧
      (b.put j x p t g).coef = Function.update (fun i ↦ b.coef i + t * x i) p (g - t) :=
  ⟨rfl, fun _ _ ↦ rfl, rfl⟩

variable [NeZero r]

private theorem advance_rule (b : Frame r c) (A : Fin c → Fin r → ℚ) (j : Fin c) (g : ℚ) :
    Reduction.Update A b j g (b.advance j (b.inv *ᵥ A j) g) := by
  unfold advance
  split
  · rename_i h
    exact Reduction.Update.dummy _ (pick_spec h).1 (pick_spec h).2
  · rename_i h
    have hd : ∀ i, b.slot i = none → (b.inv *ᵥ A j) i = 0 :=
      fun i hi ↦ by_contra fun hn ↦ h ⟨i, hi, hn⟩
    have hl := pick_spec (b.exists_least (b.inv *ᵥ A j) g)
    dsimp only
    split
    · rename_i ht
      exact Reduction.Update.blocked _ _ hd rfl ht hl
    · rename_i ht
      exact Reduction.Update.full hd fun i ↦ (le_of_not_gt ht).trans (hl i)

def scan (A : Fin c → Fin r → ℚ) (g : Fin c → ℚ) : ℕ → Frame r c
  | 0 => origin r c
  | k + 1 =>
      let b := scan A g k
      if ht : k < c then
        let j := (⟨k, ht⟩ : Fin c)
        if g j = 0 then b else b.advance j (b.inv *ᵥ A j) (g j)
      else b

theorem scan_step (A : Fin c → Fin r → ℚ) (g : Fin c → ℚ) (j : Fin c) :
    scan A g (j.val + 1) =
      let b := scan A g j.val
      if g j = 0 then b else b.advance j (b.inv *ᵥ A j) (g j) := by
  rw [scan, dite_eq_left j.isLt]

/-- Key invariant. Slots of real columns always refer to genuinely positive input
weights, even if a later update sends the coefficient in that slot to zero. -/
theorem scan_valid (A : Fin c → Fin r → ℚ) (g : Fin c → ℚ) (hg : ∀ j, 0 ≤ g j)
    (k : ℕ) (hk : k ≤ c) :
    let b := scan A g k
    b.Valid A (upto (fun j ↦ g j • A j) k) ∧
      ∀ i j, b.slot i = some j → g j ≠ 0 := by
  induction k with
  | zero =>
    rw [scan, upto_zero]
    exact ⟨Reduction.empty_rep _, fun _ _ h ↦ by cases h⟩
  | succ k ih =>
    let j : Fin c := ⟨k, hk⟩
    obtain ⟨hp, hs⟩ := ih (by omega)
    rw [scan_step A g j, upto_step _ j]
    dsimp only
    split
    · rename_i hz
      simp only [hz, zero_smul, add_zero]
      exact ⟨hp, hs⟩
    · rename_i hz
      have hu := advance_rule (scan A g k) A j (g j)
      refine ⟨Reduction.update_rep hp (hg j) hu, ?_⟩
      intro i l hl
      rcases Reduction.update_old_or_new hu hl with hj | h
      · exact hj.symm ▸ hz
      · exact hs _ _ h

theorem complete (A : Fin c → Fin r → ℚ) (g : Fin c → ℚ) (hg : ∀ j, 0 ≤ g j) :
    let b := scan A g c
    b.Valid A (∑ j, g j • A j) ∧ ∀ i j, b.slot i = some j → g j ≠ 0 := by
  have h := scan_valid A g hg c le_rfl
  rw [upto_full] at h
  exact h

end Frame

end

end GroupOptimization.GroupSFM.Schrijver
