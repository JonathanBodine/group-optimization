import GeneralDeltaIP.SortedLift.Channels
import GeneralDeltaIP.CircuitIntervals.Results
import GeneralDeltaIP.HeightDisplay.Linear
import GeneralDeltaIP.HeightIntervals.Move

/-! # Removing one word at the lower rounded terminal heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Matrix Circuits

namespace Sorted

variable {n k t N : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {a b c x y z : Fin n → ℤ}
  {u v : Fin t → ℚ} {h p : Fin 3 → ℤ} {I : Box n}

theorem Fiber.residual (hx : Fiber T a b c (N+1) h x) (hy : Fiber T a b c 1 p y) :
    Fiber T a b c N (h-p) (x-y) := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨q, hq⟩ := hy
  refine ⟨w-q, ?_⟩
  rw [mulVec_sub,hw,hq]
  ext i
  simp only [realGain,shift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

private theorem cast_dot (z y : Fin n → ℤ) :
    realGain z ⬝ᵥ realGain y = ((y ⬝ᵥ z : ℤ) : ℝ) := by
  rw [dotProduct_comm]
  simp [realGain,dotProduct]

theorem Fiber.read (hx : Fiber T a b c N h x) (hz : Circuit (null T) z) :
    realGain z ⬝ᵥ realGain x = ((shift a b c N h ⬝ᵥ z : ℤ) : ℝ) := by
  obtain ⟨w,hw⟩ := hx
  have ker : realMatrix T *ᵥ realGain z = 0 := hz.elementary.mem
  rw [← cast_dot,← sub_eq_zero,← dotProduct_sub,
    show realGain x - realGain (shift a b c N h) = realGain (x - shift a b c N h) by
      ext; simp [realGain],← hw,dotProduct_mulVec,vecMul_transpose,ker,zero_dotProduct]

private theorem floor_diff {x y : ℝ} {k : ℤ} (h : x-y ≤ k) :
    (⌊x⌋ : ℝ) - ⌊y⌋ ≤ k := by
  have le := Int.floor_mono (show x ≤ y + k by linarith)
  rw [Int.floor_add_intCast] at le
  exact_mod_cast (show ⌊x⌋ - ⌊y⌋ ≤ k by omega)

private theorem preserve (x y : ℝ) (a : ℤ) :
    Preserves (a + (x-y)) (a + ((⌊x⌋ : ℝ) - ⌊y⌋)) := by
  constructor
  · intro k h
    have high := floor_diff (k := k-a) (x := x) (y := y) (by push_cast; linarith)
    push_cast at high
    linarith
  intro k h
  have low := floor_diff (k := a-k) (x := y) (y := x) (by push_cast; linarith)
  push_cast at low
  linarith

def mean (N : ℕ) (x : Fin n → ℤ) : Fin n → ℝ := (N : ℝ)⁻¹ • realGain x

private theorem pass (g : PortMinor.Given T a b u v) (hx : Fiber T a b c (N+1) h x)
    (hz : Circuit (null T) z) :
    Preserves (realGain z ⬝ᵥ mean (N+1) x)
      (realGain z ⬝ᵥ realGain (shift a b c 1 (layer (N+1) h 0))) := by
  obtain ⟨i,j,eq⟩ := endpoints g hz
  have pos : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mean,dotProduct_smul,smul_eq_mul,hx.read hz,eq,cast_dot,eq]
  have floor (i : Fin 3) : layer (N+1) h 0 i = ⌊(h i : ℝ) / ((N+1 : ℕ) : ℝ)⌋ := by
    rw [Int.floor_div_natCast,Int.floor_intCast]
    simp [layer]
  rw [floor,floor,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
    Int.cast_add,Nat.cast_one,one_mul,Int.cast_sub]
  convert preserve ((h i : ℝ) / ((N+1 : ℕ) : ℝ)) ((h j : ℝ) / ((N+1 : ℕ) : ℝ))
    (c ⬝ᵥ z) using 1
  field_simp

/-- The interval enforces the original box for the word and its scaled
version for the remainder. In particular both endpoints are pinned when
the total saturates a binary bound. -/
private theorem residual_box (hx : Bounds I (N+1) x) :
    ∃ l u, Inside (realGain l) (realGain u) (mean (N+1) x) ∧
      ∀ y : Fin n → ℤ, (∀ i, l i ≤ y i ∧ y i ≤ u i) → I.Contains y ∧ Bounds I N (x-y) := by
  refine ⟨fun i ↦ max (I.lower i) (x i - N * I.upper i),
    fun i ↦ min (I.upper i) (x i - N * I.lower i), ?_, ?_⟩
  · intro i
    have lo : ((N:ℝ)+1) * I.lower i ≤ x i := by exact_mod_cast (hx i).1
    have hi : (x i : ℝ) ≤ ((N:ℝ)+1) * I.upper i := by exact_mod_cast (hx i).2
    have pos : (0:ℝ) < N+1 := by positivity
    simp only [mean,Pi.smul_apply,smul_eq_mul,realGain,Nat.cast_add,Nat.cast_one,
      Int.cast_max,Int.cast_min,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      max_le_iff,le_min_iff,inv_mul_eq_div]
    simp only [le_div_iff₀ pos,div_le_iff₀ pos]
    have lo' := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg N)
    have hi' := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg N)
    constructor <;> constructor <;> linarith
  intro y hy
  simp only [max_le_iff,le_min_iff] at hy
  exact ⟨fun i ↦ ⟨(hy i).1.1,(hy i).2.1⟩, fun i ↦ by
    rw [Pi.sub_apply]
    have := hy i
    omega⟩

private theorem lift_head (g : PortMinor.Given T a b u v) (hx : Fiber T a b c (N+1) h x)
    {l r : Fin n → ℤ} (box : Inside (realGain l) (realGain r) (mean (N+1) x)) :
    ∃ y : Fin n → ℤ, (∀ i, l i ≤ y i ∧ y i ≤ r i) ∧
      Fiber T a b c 1 (layer (N+1) h 0) y := by
  let w := shift a b c 1 (layer (N+1) h 0)
  obtain ⟨tu,full,_⟩ := private_data g
  obtain ⟨q,hq⟩ := circuitIntervals T (realGain w) _ _
    (fun i ↦ (box i).1.trans (box i).2) (fun z hz ↦
      move z l r _ _ ⟨_,box,rfl⟩ (pass g hx hz))
  have bx : Inside (realGain (l - w)) (realGain (r - w)) ((realMatrix T)ᵀ *ᵥ q) := by
    intro i
    have h := hq i
    simp only [realGain,Pi.add_apply,Pi.sub_apply,Int.cast_sub] at h ⊢
    constructor <;> linarith
  obtain ⟨y,hy,q',eq⟩ := HeightsFrame.roundImage full tu q _ _ bx
  refine ⟨y+w,fun i ↦ ?_,q',?_⟩
  · have h := hy i
    simp only [Pi.sub_apply,Pi.add_apply] at h ⊢
    omega
  change _ = realGain (y+w-w)
  rwa [add_sub_cancel_right]

end Sorted

open Sorted

theorem sortedPeel : SortedPeel := by
  intro n k t N T a b c x u v h I g bx hx
  obtain ⟨_,_,box,keep⟩ := residual_box bx
  obtain ⟨y,hy,mem⟩ := lift_head g hx box
  exact ⟨y,(keep y hy).1,mem,(keep y hy).2,hx.residual mem⟩

end GroupOptimization.GeneralDeltaIP.Terrain
