import GeneralDeltaChallenges.Paper3Blocks

/-!
# Shortest augmenting paths for the two physical bases of Lemma 3.18
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


variable {K E : Type} [Field K] {P H X : Set E}
    {a b : E → E → K} {n : ℕ} {p c : ℕ → E} {y : E}

/-- The path begins at a fresh left mark. The `p` vertices are the
common pivots. Intermediate `c` vertices are physical columns. -/
structure Walk (P H X : Set E) (a b : E → E → K) (n : ℕ) (p c : ℕ → E) : Prop where
  start : c 0 ∈ X
  pins : ∀ i, i ≤ n → p i ∈ H
  middle : ∀ i, i < n → c (i+1) ∈ P
  left : ∀ i, i ≤ n → a (p i) (c i) ≠ 0
  right : ∀ i, i < n → b (p i) (c (i+1)) ≠ 0

def Reaches (P H X : Set E) (a b : E → E → K) (y : E) :=
  ∃ n p c, Walk P H X a b n p c ∧ b (p n) y ≠ 0

/-- The last column in `c` is set to the prescribed fresh right mark. -/
structure Shortest (P H X : Set E) (a b : E → E → K) (y : E) (n : ℕ) (p c : ℕ → E)
    : Prop extends Walk P H X a b n p c where
  finish : c (n+1) = y
  last : b (p n) y ≠ 0
  best : ∀ m p' c', Walk P H X a b m p' c' → b (p' m) y ≠ 0 → n ≤ m

theorem shortest (h : Reaches P H X a b y) :
    ∃ n p c, Shortest P H X a b y n p c := by
  let n := Nat.find h
  obtain ⟨p,c,hc,ne⟩ := Nat.find_spec h
  let d (i : ℕ) := if i ≤ n then c i else y
  refine ⟨n,p,d,⟨⟨by simpa [d] using hc.start,hc.pins,?_,?_,?_⟩,
    by simp [d],ne,fun m p' c' tr u ↦ Nat.find_min' h ⟨p',c',tr,u⟩⟩⟩
  · intro i hi
    simpa [d,show i+1 ≤ n by omega] using hc.middle i hi
  · intro i hi
    simpa [d,hi] using hc.left i hi
  intro i hi
  simpa [d,show i+1 ≤ n by omega] using hc.right i hi

theorem Walk.extend (h : Walk P H X a b n p c) (u v : E)
    (hu : u ∈ H) (hv : v ∈ P) (hb : b (p n) v ≠ 0) (ha : a u v ≠ 0) :
    ∃ p' c', Walk P H X a b (n+1) p' c' ∧ p' (n+1) = u := by
  let d (i : ℕ) := if i ≤ n then c i else v
  let q (i : ℕ) := if i ≤ n then p i else u
  refine ⟨q,d,⟨by simpa [d] using h.start,?_,?_,?_,?_⟩,by simp [q]⟩
  · intro i hi
    unfold q
    split <;> first | exact h.pins i (by omega) | exact hu
  · intro i hi
    unfold d
    split <;> first | exact h.middle i (by omega) | exact hv
  · intro i hi
    unfold q d
    split <;> first | exact h.left i (by omega) | exact ha
  intro i hi
  by_cases lt : i < n
  · simpa [d,q,lt.le,show i+1 ≤ n by omega] using h.right i lt
  obtain rfl : i = n := by omega
  simpa [d,q] using hb

namespace Shortest

variable (h : Shortest P H X a b y n p c)
include h

theorem right_all (i : ℕ) (hi : i ≤ n) : b (p i) (c (i+1)) ≠ 0 := by
  rcases hi.eq_or_lt with rfl|lt
  · rw [h.finish]
    exact h.last
  exact h.right i lt

/-- Skipping from an earlier incoming column to a later pivot
would give a shorter walk. -/
theorem left_zero {i j : ℕ} (ij : i < j) (jn : j ≤ n) : a (p j) (c i) = 0 := by
  by_contra nz
  let d := j - i
  let m := n - d
  have pos : 0 < d := by unfold d; omega
  have im : i ≤ m := by unfold m d; omega
  have md : m + d = n := by unfold m d; omega
  let q (r : ℕ) := if r < i then p r else p (r+d)
  let u (r : ℕ) := if r ≤ i then c r else c (r+d)
  have path : Walk P H X a b m q u := by
    refine ⟨by simpa [u] using h.start,?_,?_,?_,?_⟩
    · intro r hr
      unfold q
      split <;> apply h.pins <;> omega
    · intro r hr
      unfold u
      split
      · exact h.middle r (by omega)
      rw [show r+1+d = r+d+1 by omega]
      exact h.middle _ (by omega)
    · intro r hr
      unfold q u
      split_ifs with h1 h2
      · exact h.left _ (by omega)
      · omega
      · rw [show r+d = j by unfold d; omega,show r = i by omega]
        exact nz
      exact h.left _ (by omega)
    intro r hr
    unfold q u
    split_ifs
    · exact h.right _ (by omega)
    · omega
    · omega
    rw [show r+1+d = r+d+1 by omega]
    exact h.right _ (by omega)
  have endp : q m = p n := by simp [q,not_lt.mpr im,md]
  have := h.best _ _ _ path (by rw [endp]; exact h.last)
  omega

theorem right_zero {i j : ℕ} (ij : i < j) (jn : j ≤ n) :
    b (p i) (c (j+1)) = 0 := by
  by_contra nz
  let d := j - i
  let m := n - d
  have pos : 0 < d := by unfold d; omega
  have im : i ≤ m := by unfold m d; omega
  have md : m + d = n := by unfold m d; omega
  let q (r : ℕ) := if r ≤ i then p r else p (r+d)
  let u (r : ℕ) := if r ≤ i then c r else c (r+d)
  have path : Walk P H X a b m q u := by
    refine ⟨by simpa [u] using h.start,?_,?_,?_,?_⟩
    · intro r hr
      unfold q
      split <;> apply h.pins <;> omega
    · intro r hr
      unfold u
      split
      · exact h.middle r (by omega)
      rw [show r+1+d = r+d+1 by omega]
      exact h.middle _ (by omega)
    · intro r hr
      unfold q u
      split <;> exact h.left _ (by omega)
    intro r hr
    unfold q u
    split_ifs
    · exact h.right _ (by omega)
    · rw [show r+1+d = j+1 by unfold d; omega,show r = i by omega]
      exact nz
    · omega
    rw [show r+1+d = r+d+1 by omega]
    exact h.right _ (by omega)
  have last : b (q m) y ≠ 0 := by
    rcases im.eq_or_lt with eq|lt
    · have eq' : j = n := by unfold m d at eq; omega
      rw [eq',h.finish] at nz
      simpa [q,eq.symm] using nz
    simp [q,not_le.mpr lt,md,h.last]
  have := h.best _ _ _ path last
  omega

theorem distinct : Injective (fun i : Fin (n+1) ↦ p i.val) := by
  have ne (i j : Fin (n+1)) (lt : i < j) : p i.val ≠ p j.val := by
    intro eq
    have h' := h.left i.val (by omega)
    rw [eq,h.left_zero lt (by omega)] at h'
    exact h' rfl
  intro i j eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (ne i j lt eq).elim
  · rfl
  exact (ne j i gt eq.symm).elim

end Shortest

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
