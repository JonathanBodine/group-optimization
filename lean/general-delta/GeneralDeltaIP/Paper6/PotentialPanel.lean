import GeneralDeltaIP.Paper6.PotentialBox
import GeneralDeltaChallenges.Paper6Potential

/-! # Stacking finite batches of signed constraints with integral objectives -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n m K : ℕ}

def pad (a : ℤ) (v : Fin m → ℤ) (i : Fin (m+1)) :=
  if h : i.val < m then v ⟨i,h⟩ else a

def bottom (a : ℤ) (v : Fin m → ℤ) :=
  univ.inf' univ_nonempty (pad a v)

theorem le_bottom {a x : ℤ} {v : Fin m → ℤ} : x ≤ bottom a v ↔ x ≤ a ∧ ∀ i, x ≤ v i := by
  simp only [bottom,le_inf'_iff,mem_univ,true_implies]
  constructor
  · intro h
    exact ⟨by simpa [pad] using h (Fin.last m),fun i ↦ by simpa [pad] using h i.castSucc⟩
  rintro ⟨hx,hy⟩ i
  unfold pad
  split
  · apply hy
  exact hx

structure Panel (n : ℕ) where
  unary : Literal (Fin n) → ℤ
  pair : Literal (Fin n) → Literal (Fin n) → ℤ
  profit : Fin n → ℤ

namespace Panel

variable (A B : Panel n) (P : Fin m → Panel n) (K : ℕ)

def system : Stable.Box.System (Fin n) where
  k := K
  upper i := min K (A.unary i)
  bound i j := min (A.pair i j) (A.pair j i)
  box _ := min_le_left _ _
  symm _ _ := min_comm _ _

def ok (x : Fin n → ℤ) :=
  (∀ i, atLit x i ≤ A.unary i) ∧
  ∀ i j, i.1 ≠ j.1 → atLit x i + atLit x j ≤ A.pair i j

def colors (S : Finset (Fin n)) (b : Fin n → Bool) : Prop :=
  ∀ x y, x.1 ∈ S → y.1 ∈ S → x.1 ≠ y.1 →
    (b x.1 == x.2) = (b y.1 == y.2) → 2 * (K : ℤ) ≤ A.pair x y

def pay (x : Fin n → ℤ) := A.profit ⬝ᵥ x

def merge : Panel n where
  unary x := min (A.unary x) (B.unary x)
  pair x y := min (A.pair x y) (B.pair x y)
  profit := A.profit + B.profit

def batch : Panel n where
  unary x := bottom K fun i ↦ (P i).unary x
  pair x y := bottom (2*K) fun i ↦ (P i).pair x y
  profit x := ∑ i, (P i).profit x

def within (x : Fin n → ℤ) := ∀ i, atLit x i ≤ K

theorem within_abs {x : Fin n → ℤ} : within K x ↔ ∀ i, |x i| ≤ K := by
  constructor
  · intro h i
    have hi : x i ≤ K := h (i,true)
    have lo : -x i ≤ K := h (i,false)
    rw [abs_le]
    omega
  intro h i
  have := abs_le.mp (h i.1)
  simp only [atLit,act]
  split <;> omega

theorem system_ok (x : Fin n → ℤ) : holds (A.system K) x ↔ within K x ∧ A.ok x := by
  constructor
  · intro h
    have b (i) := le_min_iff.mp (h.1 i)
    refine ⟨fun i ↦ (b i).1,fun i ↦ (b i).2,fun i j ne ↦ ?_⟩
    by_cases le : A.pair i j < 2*(K:ℤ)
    · exact (le_min_iff.mp (h.2 i j ⟨ne,(min_le_left _ _).trans_lt le⟩)).1
    have := (b i).1
    have := (b j).1
    omega
  rintro ⟨u,v,w⟩
  refine ⟨fun i ↦ le_min (u i) (v i),fun i j h ↦ le_min (w i j h.1) ?_⟩
  rw [add_comm]
  exact w j i h.1.symm

theorem colored {S : Finset (Fin n)} {b : Fin n → Bool} (col : A.colors K S b) :
    Clause.Balanced (signs (A.system K)) S := by
  refine ⟨b,fun i j u v h eq ↦ ?_⟩
  exact (not_lt.mpr (le_min (col i j u v h.1 eq) (col j i v u h.1.symm eq.symm))) h.2

theorem merge_ok (x : Fin n → ℤ) : (A.merge B).ok x ↔ A.ok x ∧ B.ok x := by
  simp only [ok,merge,le_min_iff,forall_and]
  tauto

theorem merge_colors {S : Finset (Fin n)} {b : Fin n → Bool} (a : A.colors K S b)
    (c : B.colors K S b) : (A.merge B).colors K S b :=
  fun i j hi hj ne eq ↦ le_min (a i j hi hj ne eq) (c i j hi hj ne eq)

theorem merge_pay (x : Fin n → ℤ) : (A.merge B).pay x = A.pay x + B.pay x :=
  add_dotProduct _ _ _

theorem batch_ok {x : Fin n → ℤ} (h : within K x) :
    (batch P K).ok x ↔ ∀ i, (P i).ok x := by
  constructor
  · intro a i
    exact ⟨fun z ↦ (le_bottom.mp (a.1 z)).2 i,fun u v ne ↦ (le_bottom.mp (a.2 u v ne)).2 i⟩
  intro a
  refine ⟨fun i ↦ le_bottom.mpr ⟨h i,fun j ↦ (a j).1 i⟩,
    fun u v ne ↦ le_bottom.mpr ⟨?_,fun j ↦ (a j).2 u v ne⟩⟩
  have := h u
  have := h v
  omega

theorem batch_colors {S : Finset (Fin n)} {b : Fin n → Bool} (a : ∀ i, (P i).colors K S b) :
    (batch P K).colors K S b :=
  fun i j hi hj ne eq ↦ le_bottom.mpr ⟨le_rfl,fun z ↦ a z i j hi hj ne eq⟩

theorem batch_pay (x : Fin n → ℤ) : (batch P K).pay x = ∑ i, (P i).pay x := by
  simp only [pay,dotProduct,batch,sum_mul]
  rw [sum_comm]

end Panel

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
