module

public import Challenges.GroupConstrainedIP.GainGraphs

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log

/-!
# Elementary bounds

All growth certificates below use a fixed-height binary tower with
linear top argument. A certificate supplies one height *before* the
input. In particular, it gives a computable upper bound even when the
quantity being bounded is defined by classical choice.

The domain can be any indexing family. This allows graph orders,
routing parameters and subgroup sizes to vary simultaneously.
-/

@[expose] public section

namespace GroupOptimization.Elementary

theorem tower_step (h n : ℕ) : tower h n < tower (h+1) n :=
  Nat.lt_two_pow_self

theorem tower_height {a b : ℕ} (h : a ≤ b) (x : ℕ) : tower a x ≤ tower b x :=
  (strictMono_nat_of_lt_succ fun i ↦ tower_step i x).monotone h

theorem two_le (a n : ℕ) : 2 ≤ tower a n :=
  (Nat.le_add_left 2 n).trans (tower_height (Nat.zero_le a) n)

theorem twice (n : ℕ) : n + n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have : n < 2^n := Nat.lt_two_pow_self
    omega

theorem square (h n : ℕ) : tower h n * tower h n ≤ tower (h+2) n := by
  have hl := (tower_step h n).le
  apply (Nat.mul_le_mul hl hl).trans
  simp only [tower, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (twice _)

theorem power {x y : ℕ} (h n : ℕ) (hx : x ≤ tower h n) (hy : y ≤ tower h n) :
    x^y ≤ tower (h+3) n := by
  refine (Nat.pow_le_pow_left (hx.trans (tower_step h n).le) y).trans ?_
  change (2 ^ tower h n)^y ≤ 2 ^ tower (h+2) n
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ hy).trans (square h n))

variable {α : Type*} {s f g : α → ℕ}

/-- A single fixed tower height for every member of a family. -/
def Small (s f : α → ℕ) : Prop := ∃ h, ∀ i, f i ≤ tower h (s i)

namespace Small

theorem base : Small s s := ⟨0, fun _ ↦ Nat.le_add_right ..⟩

theorem const (d : ℕ) : Small s (fun _ ↦ d) := by
  refine ⟨d, fun i ↦ ?_⟩
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => exact Nat.lt_of_le_of_lt ih (tower_step d _)

theorem mono {g : α → ℕ} (h : Small s f) (he : ∀ i, g i ≤ f i) : Small s g :=
  h.imp fun _ hf i ↦ (he i).trans (hf i)

theorem max (hf : Small s f) (hg : Small s g) : Small s (fun i ↦ Max.max (f i) (g i)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨Max.max p q, fun i ↦ max_le ((hp i).trans (tower_height (le_max_left ..) _))
    ((hq i).trans (tower_height (le_max_right ..) _))⟩

theorem add (hf : Small s f) (hg : Small s g) : Small s (fun i ↦ f i + g i) := by
  obtain ⟨p, hp⟩ := hf.max hg
  exact ⟨p+1, fun i ↦ (Nat.add_le_add (le_of_max_le_left (hp i))
    (le_of_max_le_right (hp i))).trans (twice _)⟩

theorem mul (hf : Small s f) (hg : Small s g) : Small s (fun i ↦ f i * g i) := by
  obtain ⟨p, hp⟩ := hf.max hg
  exact ⟨p+2, fun i ↦ (Nat.mul_le_mul (le_of_max_le_left (hp i))
    (le_of_max_le_right (hp i))).trans (square p _)⟩

theorem pow (hf : Small s f) (hg : Small s g) : Small s (fun i ↦ f i ^ g i) := by
  obtain ⟨p, hp⟩ := hf.max hg
  exact ⟨p+3, fun i ↦ power p _ (le_of_max_le_left (hp i)) (le_of_max_le_right (hp i))⟩

theorem sub (hf : Small s f) (g : α → ℕ) : Small s (fun i ↦ f i - g i) :=
  hf.mono fun _ ↦ Nat.sub_le ..

theorem factorial (hf : Small s f) : Small s (fun i ↦ (f i).factorial) :=
  (hf.pow hf).mono fun _ ↦ Nat.factorial_le_pow ..

theorem choose (hf : Small s f) (g : α → ℕ) : Small s (fun i ↦ (f i).choose (g i)) :=
  ((const 2).pow hf).mono fun _ ↦ Nat.choose_le_two_pow ..

theorem comp {β : Type*} {d x : β → ℕ} (hx : Small d x) (k : α → β) (hk : Small s (d ∘ k)) :
    Small s (x ∘ k) := by
  obtain ⟨p, hp⟩ := hx
  have hl (n : ℕ) : Small s (fun i ↦ tower n (d (k i))) := by
    induction n with
    | zero => exact hk.add (const 2)
    | succ n ih => exact (const 2).pow ih
  exact (hl p).mono fun i ↦ hp _

end Small
end GroupOptimization.Elementary
