import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence
import GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec
import GroupOptimization.DeltaModularIP.Shared.Terrain.HeightDisplay
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Integer endpoints of the interval of achievable readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Matrix Gain Finset

variable {n : ℕ}

private theorem cast_dot (z y : Fin n → ℤ) :
    realGain z ⬝ᵥ realGain y = ((z ⬝ᵥ y : ℤ) : ℝ) := by
  simp [realGain,dotProduct]

theorem reading_interval (z l u : Fin n → ℤ) (ok : ∀ i, l i ≤ u i) :
    ∃ L U : ℤ, ∀ a : ℝ,
      Achieves z (realGain l) (realGain u) a ↔ (L : ℝ) ≤ a ∧ a ≤ (U : ℝ) := by
  let lo := fun i ↦ if 0 ≤ z i then l i else u i
  let hi := fun i ↦ if 0 ≤ z i then u i else l i
  have ord (i) : (l i : ℝ) ≤ u i := by exact_mod_cast ok i
  have ends (i) : ((l i : ℝ) ≤ lo i ∧ (lo i : ℝ) ≤ u i) ∧
      ((l i : ℝ) ≤ hi i ∧ (hi i : ℝ) ≤ u i) := by
    by_cases h : 0 ≤ z i <;> simp [lo,hi,h,ord]
  refine ⟨z ⬝ᵥ lo,z ⬝ᵥ hi,fun a ↦ ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    have term (i) : realGain z i * realGain lo i ≤ realGain z i * x i ∧
        realGain z i * x i ≤ realGain z i * realGain hi i := by
      by_cases h : 0 ≤ z i
      · have pos : 0 ≤ realGain z i := by simp [realGain,h]
        simpa [realGain,lo,hi,h] using And.intro (mul_le_mul_of_nonneg_left (hx i).1 pos)
          (mul_le_mul_of_nonneg_left (hx i).2 pos)
      have neg : realGain z i ≤ 0 := by simpa [realGain] using (le_of_not_ge h)
      simpa [realGain,lo,hi,h] using And.intro (mul_le_mul_of_nonpos_left (hx i).2 neg)
        (mul_le_mul_of_nonpos_left (hx i).1 neg)
    rw [← cast_dot,← cast_dot]
    exact ⟨sum_le_sum fun i _ ↦ (term i).1,sum_le_sum fun i _ ↦ (term i).2⟩
  rintro ⟨below,above⟩
  exact interpolate _ _ _ _ _ _ ⟨realGain lo,fun i ↦ (ends i).1,cast_dot _ _⟩
    ⟨realGain hi,fun i ↦ (ends i).2,cast_dot _ _⟩ below above

theorem move :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ {n : ℕ} (z l u : Fin n → ℤ) (a b : ℝ),
      Achieves z (realGain l) (realGain u) a → Preserves a b →
        Achieves z (realGain l) (realGain u) b := by
  intro n z l u a b attained preserve
  have ok (i) : l i ≤ u i := by
    obtain ⟨x,hx,_⟩ := attained
    simpa [realGain] using (hx i).1.trans (hx i).2
  obtain ⟨L,U,range⟩ := reading_interval z l u ok
  obtain ⟨low,high⟩ := (range a).mp attained
  exact (range b).mpr ⟨preserve.2 L low,preserve.1 U high⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Truncating odd height functions toward zero

On either side of zero the floor operation respects integral upper
bounds on differences. Across zero both absolute values decrease.
The reading intervals of the unit box all contain zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Matrix

theorem truncate_neg (x : ℝ) : truncate (-x) = -truncate x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [truncate,not_le.mpr h,neg_nonneg.mpr h.le]
  · simp [h,truncate]
  simp [truncate,h.le,not_le.mpr h]

private theorem floor_diff {x y : ℝ} {k : ℤ} (h : x-y ≤ k) :
    (⌊x⌋ : ℝ) - ⌊y⌋ ≤ k := by
  have le := Int.floor_mono (show x ≤ y + k by linarith)
  rw [Int.floor_add_intCast] at le
  exact_mod_cast (show ⌊x⌋ - ⌊y⌋ ≤ k by omega)

theorem truncate_diff {x y : ℝ} {k : ℤ} (hk : 0 ≤ (k : ℝ)) (h : x-y ≤ k) :
    (truncate x : ℝ) - truncate y ≤ k := by
  unfold truncate
  split_ifs with hx hy hy
  · exact floor_diff h
  · rw [Int.cast_neg]
    linarith [Int.floor_le x,Int.floor_le (-y)]
  · have a : (0 : ℝ) ≤ ⌊-x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ -x)
    have b : (0 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.mpr hy
    rw [Int.cast_neg]
    linarith
  rw [Int.cast_neg,Int.cast_neg]
  linarith [floor_diff (k := k) (show -y - -x ≤ k by linarith)]

private theorem truncate_test {n : ℕ} (z : Fin n → ℤ) {x : Fin n → ℝ}
    (box : Inside 0 1 x) {a b : ℝ} (value : realGain z ⬝ᵥ x = a-b) :
    Achieves z (realGain 0) (realGain 1) ((truncate a : ℝ) - truncate b) := by
  obtain ⟨L,U,range⟩ := reading_interval z 0 1 (fun _ ↦ zero_le_one)
  have zero : (L : ℝ) ≤ 0 ∧ 0 ≤ (U : ℝ) := by
    refine (range 0).mp ⟨0,?_,by simp⟩
    intro i
    simp [realGain]
  have orig : Achieves z (realGain 0) (realGain 1) (a-b) := by
    refine ⟨x,fun i ↦ ?_,value⟩
    simpa [realGain] using box i
  obtain ⟨lo,hi⟩ := (range _).mp orig
  refine (range _).mpr ⟨?_,truncate_diff zero.2 hi⟩
  have low := truncate_diff (k := -L) (by push_cast; linarith [zero.1])
    (show b - a ≤ ((-L : ℤ) : ℝ) by push_cast; linarith)
  rw [Int.cast_neg] at low
  linarith

theorem truncateHeights :
    open Finset Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ {n : ℕ} (D : Atlas n), D.Valid → ∀ (x : Fin n → ℝ) p, Inside 0 1 x →
      D.Realizes x p → ∃ y : Fin n → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧
        D.Realizes (realGain y) (fun v ↦ (truncate (p v) : ℝ)) := by
  intro n D valid x p box real
  let q := fun v ↦ (truncate (p v) : ℝ)
  have odd : D.Odd q := by
    intro v
    simp [q,real.1 v,truncate_neg]
  have tests : D.Passes (realGain 0) (realGain 1) q :=
    fun j ↦ truncate_test (D.z j) box (a := p (D.left j)) (b := p (D.right j)) (real.2 j)
  obtain ⟨y,inside,eq⟩ := valid.lattice 0 1 q (fun _ ↦ zero_le_one) odd
    (fun _ ↦ ⟨_,rfl⟩) tests
  refine ⟨y,fun i ↦ ?_,eq⟩
  have bounds : 0 ≤ y i ∧ y i ≤ 1 := inside i
  omega

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Removing one word at the lower rounded terminal heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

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

theorem sortedPeel :
    ∀ {n k t N : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {a b c x : Fin n → ℤ}
      {u v : Fin t → ℚ} {h : Fin 3 → ℤ} {I : Box n},
      PortMinor.Given T a b u v → Bounds I (N+1) x → Fiber T a b c (N+1) h x →
      ∃ y, I.Contains y ∧ Fiber T a b c 1 (layer (N+1) h 0) y ∧
        Bounds I N (x-y) ∧ Fiber T a b c N (h - layer (N+1) h 0) (x-y) := by
  intro n k t N T a b c x u v h I g bx hx
  obtain ⟨_,_,box,keep⟩ := residual_box bx
  obtain ⟨y,hy,mem⟩ := lift_head g hx box
  exact ⟨y,(keep y hy).1,mem,(keep y hy).2,hx.residual mem⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Decomposition of a scaled private potential word -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Sorted

theorem sortedLift :
    open Gain Matrix in
    ∀ {n k t N : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {a b c x : Fin n → ℤ}
      {u v : Fin t → ℚ} {h : Fin 3 → ℤ} {I : Box n},
      0 < N → PortMinor.Given T a b u v → Bounds I N x → Fiber T a b c N h x →
      ∃ y : Fin N → Fin n → ℤ, (∑ j, y j) = x ∧ (∑ j, layer N h j) = h ∧
        ∀ j, I.Contains (y j) ∧ Fiber T a b c 1 (layer N h j) (y j) := by
  intro n k t N T a b c x u v h I pos g bounds fiber
  induction N generalizing h x with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      refine ⟨fun _ ↦ x, by simp, layer_sum h pos, fun j ↦ ?_⟩
      have eq : layer 1 h j = h := by ext; simp [layer,Fin.eq_zero j]
      rw [eq]
      exact ⟨fun i ↦ by simpa using bounds i,fiber⟩
    | succ N =>
      obtain ⟨y,box,word,rest,mem⟩ := sortedPeel g bounds fiber
      obtain ⟨w,sum,_,ok⟩ := ih (Nat.succ_pos _) rest mem
      refine ⟨Fin.cons y w, ?_, layer_sum h pos, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,sum,add_sub_cancel]
      intro j
      cases j using Fin.cases with
      | zero => exact ⟨box,word⟩
      | succ i =>
        rw [Fin.cons_succ,← layer_tail]
        exact ok i

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Maximum local profit at ordinary and doubled terminal heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Gain Matrix

/-- A private block with an affine offset, a binary box, and a profit vector. -/
structure Site (n k : ℕ) where
  T : Matrix (Fin k) (Fin n) ℤ
  a : Fin n → ℤ
  b : Fin n → ℤ
  c : Fin n → ℤ
  I : Box n
  w : Fin n → ℤ

/-- Round half an integer to the nearest integer, choosing even on ties. -/
def evenHalf (z : ℤ) := (z+1)/4 + (z+2)/4

/-- Round half an integer to the nearest integer, choosing odd on ties. -/
def oddHalf (z : ℤ) := z/4 + (z+3)/4

def middle (h : Fin 3 → ℤ) := evenHalf ∘ h
def outer (h : Fin 3 → ℤ) := oddHalf ∘ h

namespace Site

variable {n k : ℕ} (D : Site n k) (h : Fin 3 → ℤ)

def Valid := ∃ t : ℕ, ∃ u v : Fin t → ℚ, PortMinor.Given D.T D.a D.b u v

def accepts (x : Fin n → ℤ) := D.I.Contains x ∧ Fiber D.T D.a D.b D.c 1 h x

def feasible := ∃ x, D.accepts h x

/-- Only used on feasible heights. -/
def score := sSup ((fun x ↦ D.w ⬝ᵥ x) '' {x | D.accepts h x})

def doubled := D.feasible (layer 2 h 0) ∧ D.feasible (layer 2 h 1)

def doubleScore := D.score (layer 2 h 0) + D.score (layer 2 h 1)

def total (N : ℕ) (x : Fin n → ℤ) := Bounds D.I N x ∧ Fiber D.T D.a D.b D.c N h x

end Site

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Prices and witnesses for arbitrary numbers of layers -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Site

open Matrix Finset

variable {n k N M : ℕ} {D : Site n k} {h r : Fin 3 → ℤ} {x y : Fin n → ℤ}

private theorem finite (D : Site n k) (h : Fin 3 → ℤ) :
    {x | D.accepts h x}.Finite :=
  (Set.Finite.pi (fun i ↦ Set.finite_Icc (D.I.lower i) (D.I.upper i))).subset
    fun _ hx i _ ↦ hx.1 i

theorem accepts.le_score (hx : D.accepts h x) : D.w ⬝ᵥ x ≤ D.score h :=
  le_csSup ((finite D h).image _).bddAbove ⟨x,hx,rfl⟩

theorem attained (hh : D.feasible h) : ∃ x, D.accepts h x ∧ D.w ⬝ᵥ x = D.score h := by
  obtain ⟨x,hx⟩ := hh
  let A := (finite D h).toFinset
  have mem (y) : y ∈ A ↔ D.accepts h y := Set.Finite.mem_toFinset _
  obtain ⟨y,hy,top⟩ := A.exists_max_image (fun y ↦ D.w ⬝ᵥ y) ⟨x,(mem x).mpr hx⟩
  refine ⟨y,(mem y).mp hy, ((mem y).mp hy).le_score.antisymm ?_⟩
  refine csSup_le ?_ ?_
  · exact ⟨_,x,hx,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact top z ((mem z).mpr hz)

theorem accepts.total_one (hx : D.accepts h x) : D.total h 1 x :=
  ⟨fun i ↦ by simpa using hx.1 i,hx.2⟩

theorem total.add (hx : D.total h N x) (hy : D.total r M y) :
    D.total (h+r) (N+M) (x+y) := by
  constructor
  · intro i
    rw [Nat.cast_add,add_mul,add_mul,Pi.add_apply]
    exact ⟨add_le_add (hx.1 i).1 (hy.1 i).1,add_le_add (hx.1 i).2 (hy.1 i).2⟩
  obtain ⟨v,hv⟩ := hx.2
  obtain ⟨w,hw⟩ := hy.2
  refine ⟨v+w,?_⟩
  rw [mulVec_add,hv,hw]
  ext i
  simp only [Gain.realGain,shift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem sum_words {p : Fin N → Fin 3 → ℤ} {z : Fin N → Fin n → ℤ}
    (hz : ∀ j, D.accepts (p j) (z j)) : D.total (∑ j, p j) N (∑ j, z j) := by
  induction N with
  | zero =>
    simp only [sum_empty,univ_eq_empty]
    refine ⟨fun i ↦ by simp,0,?_⟩
    ext i
    simp [shift,Gain.realGain]
  | succ N ih =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,add_comm (p 0),add_comm (z 0)]
    exact (ih (p := fun j ↦ p j.succ) (z := fun j ↦ z j.succ)
      (fun j ↦ hz j.succ)).add (hz 0).total_one

/-- Sorted splitting gives a simultaneous upper bound on the profit of a total. -/
theorem total.price (hx : D.total h N x) (ok : D.Valid) (pos : 0 < N) :
    (∀ j, D.feasible (layer N h j)) ∧ D.w ⬝ᵥ x ≤ ∑ j, D.score (layer N h j) := by
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨z,rfl,_,hz⟩ := sortedLift pos g hx.1 hx.2
  refine ⟨fun j ↦ ⟨_,hz j⟩,?_⟩
  rw [dotProduct_sum]
  exact sum_le_sum fun j _ ↦ accepts.le_score (D := D) (hz j)

/-- Conversely, independent optimal choices in every layer attain the bound. -/
theorem total_attained (pos : 0 < N) (hh : ∀ j, D.feasible (layer N h j)) :
    ∃ x, D.total h N x ∧ D.w ⬝ᵥ x = ∑ j, D.score (layer N h j) := by
  choose z hz value using fun j ↦ attained (hh j)
  have all := sum_words hz
  rw [layer_sum h pos] at all
  exact ⟨_,all,by rw [dotProduct_sum]; exact sum_congr rfl (fun i _ ↦ value i)⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Site

/-! # Uncrossing terminal heights while preserving the sum of physical words -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Site

open Gain Matrix Circuits

variable {n k : ℕ} {D : Site n k} {h r : Fin 3 → ℤ} {x y z : Fin n → ℤ}

private theorem pass_inf (ok : D.Valid) (hx : D.accepts h x) (hy : D.accepts r y)
    (hz : Circuit (null D.T) z) :
    Achieves z (realGain (x ⊓ y)) (realGain (x ⊔ y))
      (realGain z ⬝ᵥ realGain (shift D.a D.b D.c 1 (h ⊓ r))) := by
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨i,j,eq⟩ := endpoints g hz
  obtain ⟨l,u,interval⟩ := reading_interval z (x ⊓ y) (x ⊔ y)
    (fun _ ↦ inf_le_left.trans le_sup_left)
  have lo := (interval _).mp
    ⟨realGain x,fun a ↦ ⟨Int.cast_le.mpr inf_le_left,Int.cast_le.mpr le_sup_left⟩,hx.2.read hz⟩
  have hi := (interval _).mp
    ⟨realGain y,fun a ↦ ⟨Int.cast_le.mpr inf_le_right,Int.cast_le.mpr le_sup_right⟩,hy.2.read hz⟩
  apply (interval _).mpr
  have cast (w : Fin n → ℤ) : realGain z ⬝ᵥ realGain w = ((w ⬝ᵥ z : ℤ) : ℝ) := by
    rw [dotProduct_comm]
    simp [realGain,dotProduct]
  rw [cast]
  simp only [eq,Nat.cast_one,one_mul,Int.cast_le,Pi.inf_apply] at lo hi ⊢
  omega

theorem uncross (ok : D.Valid) (hx : D.accepts h x) (hy : D.accepts r y) :
    ∃ p q, D.accepts (h ⊓ r) p ∧ D.accepts (h ⊔ r) q ∧ p+q = x+y := by
  let l := x ⊓ y
  let u := x ⊔ y
  let w := shift D.a D.b D.c 1 (h ⊓ r)
  have ord (i) : realGain l i ≤ realGain u i := Int.cast_le.mpr (inf_le_left.trans le_sup_left)
  obtain ⟨v,hv⟩ := circuitIntervals D.T (realGain w) _ _ ord
    (fun z hz ↦ pass_inf ok hx hy hz)
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨tu,full,_⟩ := private_data g
  have bx : Inside (realGain (l-w)) (realGain (u-w)) ((realMatrix D.T)ᵀ *ᵥ v) := by
    intro i
    have h := hv i
    simp only [realGain,Pi.add_apply,Pi.sub_apply,Int.cast_sub] at h ⊢
    constructor <;> linarith
  obtain ⟨a,ha,v',eq⟩ := HeightsFrame.roundImage full tu v _ _ bx
  let p := a+w
  have fiber : Fiber D.T D.a D.b D.c 1 (h ⊓ r) p := by
    refine ⟨v',?_⟩
    change _ = realGain (a+w-w)
    rwa [add_sub_cancel_right]
  have box (i) : (D.I.lower i ≤ p i ∧ p i ≤ D.I.upper i) ∧
      D.I.lower i ≤ (x+y-p) i ∧ (x+y-p) i ≤ D.I.upper i := by
    have hl := ha i
    have xok := hx.1 i
    have yok := hy.1 i
    simp only [l,u,p,Pi.sub_apply,Pi.add_apply,Pi.inf_apply,Pi.sup_apply] at hl ⊢
    omega
  have res := (hx.total_one.add hy.total_one).2.residual fiber
  have e : h+r-(h ⊓ r) = h ⊔ r := by
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.inf_apply,Pi.sup_apply]
    omega
  rw [e] at res
  exact ⟨p,x+y-p,⟨fun i ↦ (box i).1,fiber⟩,⟨fun i ↦ (box i).2,res⟩,add_sub_cancel ..⟩

theorem supermodular (ok : D.Valid) (hh : D.feasible h) (hr : D.feasible r) :
    D.feasible (h ⊓ r) ∧ D.feasible (h ⊔ r) ∧
      D.score h + D.score r ≤ D.score (h ⊓ r) + D.score (h ⊔ r) := by
  obtain ⟨x,hx,px⟩ := attained hh
  obtain ⟨y,hy,py⟩ := attained hr
  obtain ⟨p,q,hp,hq,eq⟩ := uncross ok hx hy
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,?_⟩
  rw [← px,← py,← dotProduct_add,← eq,dotProduct_add]
  exact add_le_add hp.le_score hq.le_score

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Site

/-! # Midpoints of doubled terminal heights

In the four sorted layers of the combined total, the two middle words
encode rounding to even on ties. The two outside words encode rounding
to odd. The pairing works simultaneously in all terminal coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix

@[simp] theorem evenHalf_neg (z : ℤ) : evenHalf (-z) = -evenHalf z := by
  unfold evenHalf
  omega

@[simp] theorem oddHalf_neg (z : ℤ) : oddHalf (-z) = -oddHalf z := by
  unfold oddHalf
  omega

theorem half_sum (z : ℤ) : evenHalf z + oddHalf z = z := by
  unfold evenHalf oddHalf
  omega

theorem middle_low (h : Fin 3 → ℤ) : layer 2 (middle h) 0 = layer 4 h 1 := by
  ext i
  simp [layer,middle,evenHalf]
  omega

theorem middle_high (h : Fin 3 → ℤ) : layer 2 (middle h) 1 = layer 4 h 2 := by
  ext i
  simp [layer,middle,evenHalf]
  omega

theorem outer_low (h : Fin 3 → ℤ) : layer 2 (outer h) 0 = layer 4 h 0 := by
  ext i
  simp [layer,outer,oddHalf]
  omega

theorem outer_high (h : Fin 3 → ℤ) : layer 2 (outer h) 1 = layer 4 h 3 := by
  ext i
  simp [layer,outer,oddHalf]
  omega

namespace Site

variable {n k : ℕ} {D : Site n k} {h r : Fin 3 → ℤ} {x : Fin n → ℤ}

theorem doubleScore_attained (hh : D.doubled h) :
    ∃ x, D.total h 2 x ∧ D.w ⬝ᵥ x = D.doubleScore h := by
  have all : ∀ j, D.feasible (layer 2 h j) := by
    intro j
    fin_cases j
    · exact hh.1
    exact hh.2
  simpa only [doubleScore,Fin.sum_univ_two] using total_attained (by decide : 0 < 2) all

theorem midpoint (ok : D.Valid) (hh : D.doubled h) (hr : D.doubled r) :
    D.doubled (middle (h+r)) ∧ D.doubled (outer (h+r)) ∧
      D.doubleScore h + D.doubleScore r ≤ D.doubleScore (middle (h+r)) +
        D.doubleScore (outer (h+r)) := by
  obtain ⟨x,hx,px⟩ := doubleScore_attained hh
  obtain ⟨y,hy,py⟩ := doubleScore_attained hr
  have joint : D.total (h+r) 4 (x+y) := hx.add hy
  obtain ⟨all,price⟩ := joint.price ok (by decide)
  rw [doubled,doubled,← px,← py,← dotProduct_add,doubleScore,doubleScore,
    middle_low,middle_high,outer_low,outer_high]
  refine ⟨⟨all 1,all 2⟩,⟨all 0,all 3⟩,price.trans_eq ?_⟩
  rw [Fin.sum_univ_four]
  abel

end Site

theorem sortedScore :
    open Gain in
    ∀ {n k : ℕ} {D : Site n k}, D.Valid →
      (∀ {h r}, D.feasible h → D.feasible r →
        D.feasible (h ⊓ r) ∧ D.feasible (h ⊔ r) ∧
          D.score h + D.score r ≤ D.score (h ⊓ r) + D.score (h ⊔ r)) ∧
      (∀ {h r}, D.doubled h → D.doubled r →
        D.doubled (middle (h+r)) ∧ D.doubled (outer (h+r)) ∧
          D.doubleScore h + D.doubleScore r ≤ D.doubleScore (middle (h+r)) +
            D.doubleScore (outer (h+r))) :=
  fun ok ↦ ⟨Site.supermodular ok,Site.midpoint ok⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Localizing a strict improvement in doubled height space -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

variable {V : Type}

def evenMid (x y : V → ℤ) (i : V) := evenHalf (x i + y i)

def oddMid (x y : V → ℤ) (i : V) := oddHalf (x i + y i)

def Midpoint (D : (V → ℤ) → Prop) (F : (V → ℤ) → ℤ) : Prop :=
  ∀ ⦃x y⦄, D x → D y → D (evenMid x y) ∧ D (oddMid x y) ∧
    F x + F y ≤ F (evenMid x y) + F (oddMid x y)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Combining midpoint inequalities for local scores -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset

variable {V W J : Type} {D : (V → ℤ) → Prop} {F : (V → ℤ) → ℤ}

theorem Site.valid_midpoint {n k : ℕ} {A : Site n k} (ok : A.Valid) :
    Midpoint A.doubled A.doubleScore :=
  fun _ _ hx hy ↦ A.midpoint ok hx hy

theorem Midpoint.pullback (h : Midpoint D F) (p : (W → ℤ) → V → ℤ)
    (even : ∀ x y, p (evenMid x y) = evenMid (p x) (p y))
    (odd : ∀ x y, p (oddMid x y) = oddMid (p x) (p y)) :
    Midpoint (fun x ↦ D (p x)) (fun x ↦ F (p x)) := by
  intro x y hx hy
  simpa only [even,odd] using h hx hy

/-- The ground and either sign of a single height commute with both midpoints. -/
theorem Midpoint.signed (h : Midpoint D F) (p : (W → ℤ) → V → ℤ)
    (coord : ∀ i, (∀ x, p x i = 0) ∨ ∃ j, (∀ x, p x i = x j) ∨ (∀ x, p x i = -x j)) :
    Midpoint (fun x ↦ D (p x)) (fun x ↦ F (p x)) := by
  apply h.pullback p
  · intro x y
    funext i
    rcases coord i with e | ⟨j,e|e⟩ <;> simp only [evenMid,e]
    · decide
    · rw [← neg_add,evenHalf_neg]
  intro x y
  funext i
  rcases coord i with e | ⟨j,e|e⟩ <;> simp only [oddMid,e]
  · decide
  · rw [← neg_add,oddHalf_neg]

theorem Midpoint.sum [Fintype J] {E : J → (V → ℤ) → Prop} {f : J → (V → ℤ) → ℤ}
    (h : ∀ j, Midpoint (E j) (f j)) :
    Midpoint (fun x ↦ ∀ j, E j x) (fun x ↦ ∑ j, f j x) := by
  intro x y hx hy
  have part (j) := h j (hx j) (hy j)
  refine ⟨fun j ↦ (part j).1,fun j ↦ (part j).2.1,?_⟩
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun j _ ↦ (part j).2.2

theorem Midpoint.restrict (h : Midpoint D F) {P : (V → ℤ) → Prop}
    (closed : ∀ ⦃x y⦄, P x → P y → P (evenMid x y) ∧ P (oddMid x y)) :
    Midpoint (fun x ↦ D x ∧ P x) F := by
  intro x y hx hy
  obtain ⟨e,o,sum⟩ := h hx.1 hy.1
  obtain ⟨a,b⟩ := closed hx.2 hy.2
  exact ⟨⟨e,a⟩,⟨o,b⟩,sum⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Local improvement at the boundary of a temporary box -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset

variable {V : Type} {D : (V → ℤ) → Prop} {F : (V → ℤ) → ℤ} {x z u : V → ℤ}

/-- If the current radius exceeds one, both rounded midpoints decrease it. -/
theorem mid_reduces {a b : ℤ} {n : ℕ} (pos : 0 < n) (h : |b-a| ≤ (n:ℤ)+1) :
    |evenHalf (a+b)-a| ≤ n ∧ |oddHalf (a+b)-a| ≤ n := by
  simp only [abs_le,evenHalf,oddHalf] at h ⊢
  omega

theorem Midpoint.improve [Fintype V] (md : Midpoint D F) (dz : D z)
    (du : D u) (better : F z < F u) :
    ∃ y, D y ∧ F z < F y ∧ ∀ i, |y i - z i| ≤ 1 := by
  suffices aux : ∀ n : ℕ, ∀ v, D v → F z < F v → (∀ i, |v i - z i| ≤ n) →
      ∃ y, D y ∧ F z < F y ∧ ∀ i, |y i - z i| ≤ 1 by
    let dist := fun i ↦ (u i - z i).natAbs
    apply aux (univ.sup dist) u du better
    intro i
    have h : dist i ≤ univ.sup dist := le_sup (f := dist) (mem_univ _)
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr h
  intro n
  induction n with
  | zero =>
    intro v dv bv close
    exact ⟨v,dv,bv,fun i ↦ (close i).trans (by simp)⟩
  | succ n ih =>
    intro v dv bv close
    by_cases e : n = 0
    · exact ⟨v,dv,bv,fun i ↦ by simpa [e] using close i⟩
    obtain ⟨de,do',profit⟩ := md dz dv
    have shrink (i) := mid_reduces (a := z i) (b := v i) (Nat.pos_of_ne_zero e)
      (by simpa using close i)
    by_cases step : F z < F (evenMid z v)
    · exact ih _ de step (fun i ↦ (shrink i).1)
    exact ih _ do' (by omega) (fun i ↦ (shrink i).2)

/-- In a unit move the parity of the starting coordinate decides which
midpoint keeps it fixed. The other midpoint takes the new coordinate. -/
theorem mid_unit {a b : ℤ} (near : |b-a| ≤ 1) :
    (a % 2 = 0 → evenHalf (a+b) = a ∧ oddHalf (a+b) = b) ∧
    (a % 2 = 1 → evenHalf (a+b) = b ∧ oddHalf (a+b) = a) := by
  simp only [abs_le,evenHalf,oddHalf] at near ⊢
  omega

theorem Midpoint.boundary (md : Midpoint D F) (even : ∀ i, x i % 2 = 0)
    (dz : D z) (near : ∀ i, |z i - x i| ≤ 1)
    (best : ∀ v, D v → (∀ i, |v i - x i| ≤ 1) → F v ≤ F z)
    (du : D u) (better : F z < F u) (step : ∀ i, |u i - z i| ≤ 1) :
    D (evenMid z u) ∧ F z < F (evenMid z u) ∧
      (∀ i, |evenMid z u i - z i| ≤ 1) ∧ ∀ i, z i = x i → evenMid z u i = z i := by
  obtain ⟨de,do',profit⟩ := md dz du
  have control : F (oddMid z u) ≤ F z := by
    apply best _ do'
    intro i
    have e := even i
    have bound := near i
    have move := step i
    have rule := mid_unit move
    simp only [oddMid,abs_le] at bound move ⊢
    omega
  refine ⟨de,by omega,?_,?_⟩
  · intro i
    exact (mid_reduces (n := 1) (a := z i) (b := u i) (by decide)
      ((step i).trans (by decide))).1
  intro i eq
  exact ((mid_unit (step i)).1 (by rw [eq,even])).1

/-- A temporary maximizer can only improve by moving some of the
coordinates that it moved away from the even center. -/
theorem midpointBox :
    ∀ {V : Type} [Fintype V] {D : (V → ℤ) → Prop} {F : (V → ℤ) → ℤ} {x z : V → ℤ},
      Midpoint D F → (∀ i, x i % 2 = 0) → D z → (∀ i, |z i - x i| ≤ 1) →
      (∀ u, D u → (∀ i, |u i - x i| ≤ 1) → F u ≤ F z) →
      (∃ u, D u ∧ F z < F u) →
      ∃ y, D y ∧ F z < F y ∧ (∀ i, |y i - z i| ≤ 1) ∧ ∀ i, z i = x i → y i = z i := by
  rintro V _ D F x z md even dz near best ⟨u,du,better⟩
  obtain ⟨v,dv,bv,step⟩ := md.improve dz du better
  exact ⟨_,md.boundary even dz near best dv bv step⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # A fixed bonus basis for a partial supermodular table on three bits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset GroupSFM.Machine
open scoped Classical

namespace Cubic

abbrev Bits := Fin 3 → Bool

def hamming (t b : Bits) : ℤ := ∑ i, if t i = b i then 0 else 1

def extend (D : Bits → Prop) (w : Bits → ℤ) (H : ℤ) (t : Bits) : ℤ :=
  if h : (univ.filter D).Nonempty then
    (univ.filter D).sup' h (fun b ↦ w b - H * hamming t b)
  else 0

/-- Three signed pairs of singletons, three positive pairs, and two triples. -/
abbrev h := 11

def incl (j : Fin h) (i : Fin 3) : Prop :=
  ![i = 0, i = 0, i = 1, i = 1, i = 2, i = 2,
    i ≠ 2, i ≠ 1, i ≠ 0, True, True] j

def goal : Fin h → Bool :=
  ![true, false, true, false, true, false, true, true, true, true, false]

def earns (t : Bits) (j : Fin h) := ∀ i, incl j i → t i = goal j

def table (k : ℤ) (a : Fin h → ℤ) (t : Bits) :=
  k + ∑ j, if earns t j then a j else 0

def triple (q : Bits → ℤ) :=
  q ![true,true,true] - q ![true,true,false] - q ![true,false,true] - q ![false,true,true] +
    q ![true,false,false] + q ![false,true,false] + q ![false,false,true] - q ![false,false,false]

def down (q : Bits → ℤ) := max (-triple q) 0

def linear (q : Bits → ℤ) (i : Fin 3) :=
  q (fun j ↦ decide (j = i)) - q ![false,false,false] + down q

def pair (q : Bits → ℤ) (i j : Fin 3) :=
  q (fun k ↦ decide (k = i ∨ k = j)) + q ![false,false,false] -
    q (fun k ↦ decide (k = i)) - q (fun k ↦ decide (k = j)) - down q

def offset (q : Bits → ℤ) :=
  q ![false,false,false] - down q - max (-linear q 0) 0 -
    max (-linear q 1) 0 - max (-linear q 2) 0

def weights (q : Bits → ℤ) : Fin h → ℤ :=
  ![max (linear q 0) 0, max (-linear q 0) 0, max (linear q 1) 0, max (-linear q 1) 0,
    max (linear q 2) 0, max (-linear q 2) 0, pair q 0 1, pair q 0 2, pair q 1 2,
    max (triple q) 0, down q]

end Cubic

open GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Hamming penalties preserve supermodularity under maximization -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic

open Finset
open scoped Classical

variable {D : Bits → Prop} {w : Bits → ℤ} {H : ℤ}

private theorem distance_order (a b u v : Bits) :
    hamming (a ⊓ b) (u ⊓ v) + hamming (a ⊔ b) (u ⊔ v) ≤ hamming a u + hamming b v := by
  unfold hamming
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have bit : ∀ x y p q : Bool,
      (if x ⊓ y = p ⊓ q then (0 : ℤ) else 1) + (if x ⊔ y = p ⊔ q then 0 else 1) ≤
      (if x = p then 0 else 1) + (if y = q then 0 else 1) := by decide
  exact bit (a i) (b i) (u i) (v i)

private theorem distance_pos {a b : Bits} (ne : a ≠ b) : 1 ≤ hamming a b := by
  obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
  have le := single_le_sum (f := fun j ↦ if a j = b j then (0 : ℤ) else 1)
    (fun _ _ ↦ by split <;> omega) (mem_univ i)
  simpa [hamming, diff] using le

theorem attain (ne : ∃ b, D b) (w : Bits → ℤ) (H : ℤ) (t : Bits) :
    ∃ b, D b ∧ extend D w H t = w b - H * hamming t b := by
  have live : (univ.filter D).Nonempty := by simpa [Finset.Nonempty] using ne
  rw [extend, dite_eq_left live]
  obtain ⟨b, hb, eq⟩ := exists_mem_eq_sup' live (fun b ↦ w b - H * hamming t b)
  exact ⟨b, (mem_filter.mp hb).2, eq⟩

theorem candidate (t : Bits) {b : Bits} (hb : D b) :
    w b - H * hamming t b ≤ extend D w H t := by
  have mem : b ∈ univ.filter D := mem_filter.mpr ⟨mem_univ _, hb⟩
  rw [extend, dite_eq_left (show (univ.filter D).Nonempty from ⟨b, mem⟩)]
  exact le_sup' (fun u ↦ w u - H * hamming t u) mem

theorem extend_super (ne : ∃ b, D b) (nn : 0 ≤ H)
    (sm : ∀ a b, D a → D b → D (a ⊓ b) ∧ D (a ⊔ b) ∧ w a + w b ≤ w (a ⊓ b) + w (a ⊔ b))
    (a b : Bits) : extend D w H a + extend D w H b ≤
      extend D w H (a ⊓ b) + extend D w H (a ⊔ b) := by
  obtain ⟨u, hu, eu⟩ := attain ne w H a
  obtain ⟨v, hv, ev⟩ := attain ne w H b
  obtain ⟨lo, hi, sum⟩ := sm u v hu hv
  apply le_trans _ (add_le_add (candidate _ lo) (candidate _ hi))
  rw [eu, ev]
  have le := mul_le_mul_of_nonneg_left (distance_order a b u v) nn
  linarith only [sum, le]

theorem extend_bound (ne : ∃ b, D b) (nn : 0 ≤ H) (B : ℤ) (bound : ∀ t, D t → |w t| ≤ B) :
    (2 * B ≤ H → ∀ t, D t → extend D w H t = w t) ∧
    (∀ t, ¬ D t → extend D w H t ≤ B - H) := by
  have strict (t b) (hb : D b) (diff : t ≠ b) : w b - H * hamming t b ≤ B - H := by
    have le := mul_le_mul_of_nonneg_left (distance_pos diff) nn
    rw [mul_one] at le
    exact sub_le_sub (abs_le.mp (bound _ hb)).2 le
  constructor
  · intro large t ht
    obtain ⟨b, hb, eq⟩ := attain ne w H t
    by_cases same : t = b
    · simpa [same, hamming] using eq
    refine le_antisymm (eq.trans_le ((strict _ _ hb same).trans ?_)) ?_
    · have low := (abs_le.mp (bound t ht)).1
      omega
    · simpa [hamming] using (candidate (w := w) (H := H) t ht)
  · intro t missing
    obtain ⟨b, hb, eq⟩ := attain ne w H t
    exact eq.trans_le (strict t b hb (fun same ↦ missing (same.symm ▸ hb)))

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic

/-! # An eleven-term representation of a supermodular three-bit table -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic

open Finset
open scoped Classical

private theorem bits_eta (t : Bits) : t = ![t 0, t 1, t 2] := by
  funext i
  fin_cases i <;> rfl

private theorem pos_part (a : ℤ) : max a 0 = a + max (-a) 0 := by omega

private theorem single (i : Fin 3) :
    (fun k ↦ decide (k = i)) = ![decide (0 = i), decide (1 = i), decide (2 = i)] :=
  bits_eta _

private theorem double (i j : Fin 3) :
    (fun k ↦ decide (k = i) || decide (k = j)) =
      ![decide (0 = i) || decide (0 = j), decide (1 = i) || decide (1 = j),
        decide (2 = i) || decide (2 = j)] :=
  bits_eta _

theorem nonneg (q : Bits → ℤ)
    (sm : ∀ a b, q a + q b ≤ q (a ⊓ b) + q (a ⊔ b)) : ∀ j, 0 ≤ weights q j := by
  have test (a b : Bits) :
      q a + q b ≤ q ![(a 0 ⊓ b 0), (a 1 ⊓ b 1), (a 2 ⊓ b 2)] +
        q ![(a 0 ⊔ b 0), (a 1 ⊔ b 1), (a 2 ⊔ b 2)] := by
    have hs := sm a b
    rw [bits_eta (a ⊓ b), bits_eta (a ⊔ b)] at hs
    exact hs
  have parity (a b c d e f : Bool) := test ![a,b,c] ![d,e,f]
  have p01 := parity true false false false true false
  have p02 := parity true false false false false true
  have p12 := parity false true false false false true
  have r01 := parity true false true false true true
  have r02 := parity true true false false true true
  have r12 := parity true true false true false true
  simp at p01 p02 p12 r01 r02 r12
  intro j
  fin_cases j <;> simp [weights, pair, down, triple, single, double] <;> omega

theorem formula (q : Bits → ℤ) (t : Bits) :
    q t = table (offset q) (weights q) t := by
  rw [bits_eta t]
  cases t 0 <;> cases t 1 <;> cases t 2 <;>
    simp [table, h, Fin.sum_univ_succ, earns, incl, goal, Fin.forall_fin_succ, weights]
  all_goals
    simp [offset, pos_part (linear q 0), pos_part (linear q 1), pos_part (linear q 2),
      pos_part (triple q)]
    simp [linear, pair, single, double, down, triple]
    ring

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic

/-! # Recovering feasibility alongside the rounded LP solution -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin FiniteLP
open scoped Classical
open private divide from GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

variable {Ω : Type} {src : Ω → Value} {m n : Ω → ℕ}
  {P : ∀ i, Problem (Fin (m i)) (Fin (n i))}

private theorem checkFlag {p : Ω → ℕ} {x : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (P i).input))
    (reply : Binary src (fun i ↦ .pair (.rat (p i)) (.integerVector (x i))))
    (pos : ∀ i, 0 < p i) :
    Binary src (fun i ↦ .bit (decide ((P i).holds (fun j ↦ (x i j : ℚ) / p i)))) := by
  refine Binary.map seed (arg.pair reply) fun _ h ↦ ?_
  have a := h.fst.snd.fst.matrixVecZ h.snd.snd
  have b := h.fst.snd.snd.fst
  refine (b.len.all (R := fun i j ↦
    (((P i).A *ᵥ x i) j : ℚ) ≤ ((P i).b j : ℚ) * p i) ?_).iff ?_
  · exact fun _ l j ↦ ((a.pull l).entry j).leQ (((b.pull l).entry j).mulQ (h.snd.fst.pull l))
  intro i
  have pp : (0:ℚ) < p i := by exact_mod_cast pos i
  rw [Problem.holds,Pi.le_def]
  apply forall_congr'
  intro j
  rw [← div_le_iff₀ pp]
  simp [mulVec,dotProduct,Finset.sum_div,mul_div_assoc]

theorem flagLP (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (P i).input))
    (small : ∀ i, (P i).Small 3) (ray : ∀ i, (P i).noRay) :
    ∃ (tag : Ω → Bool) (p : Ω → ℕ) (x : ∀ i, Fin (n i) → ℤ),
      (∀ i, 0 < p i ∧ (tag i = true ↔ ∃ z, (P i).holds z) ∧
        (tag i = true → (P i).maximizes (fun j ↦ (x i j : ℚ) / p i))) ∧
      Binary src (fun i ↦ .pair (.bit (tag i))
        (.integerVector fun j ↦ 2 * x i j / (p i : ℤ))) := by
  obtain ⟨q,a,e,run⟩ := FiniteLP.optional 3
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := a) (e := e) arg arg.sized fun i ↦
    run (P i) (small i) (ray i)
  choose p x pos opt he using reply
  have bit := checkFlag (P := P) (p := p) (x := x) seed arg (actCongr code he) pos
  have word := divide (p := p) (x := x) seed (actCongr code he) pos
  refine ⟨_,p,x,fun i ↦ ⟨pos i,?_,?_⟩,bit.pair word⟩
  · rw [decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨_,h⟩,fun h ↦ (opt i h).1⟩
  rw [decide_eq_true_eq]
  exact fun h ↦ opt i ⟨_,h⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Realizing each trimmed comparison separately

If all nonzero active coefficients are negative, the interior margin
forces the original reading to be at most minus the margin. The
trimmed reading then cannot be positive. Negating the coefficients
gives the other sign. A single surviving coordinate suffices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Matrix Finset Gain
open scoped Classical

variable {n : ℕ} {F : Finset (Fin n)} {δ : ℝ} {x : Fin n → ℝ}

private theorem hasOne {z : Fin n → ℤ} (small : ∀ i, |z i| ≤ 1)
    (pos : 0 < δ) (box : Interior F δ x) {i : Fin n} (hi : i ∈ F) (nz : z i ≠ 0)
    (high : -δ < realGain z ⬝ᵥ x) : ∃ j ∈ F, z j = 1 := by
  by_contra! none
  have down (j) (hj : j ∈ F) : z j ≤ 0 := by
    have := (abs_le.mp (small j)).2
    have := none j hj
    omega
  have neg (j) : 0 ≤ -(realGain z j * x j) := by
    by_cases hj : j ∈ F
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (Int.cast_nonpos.mpr (down j hj)) (pos.le.trans (box.2 j hj).1))
    simp [box.1 j hj]
  have leading : z i = -1 := by
    have := (abs_le.mp (small i)).1
    have := down i hi
    omega
  have h := single_le_sum (f := fun j ↦ -(realGain z j * x j)) (fun j _ ↦ neg j) (mem_univ i)
  rw [sum_neg_distrib,show realGain z i = -1 by simp [realGain,leading],neg_one_mul,neg_neg] at h
  unfold dotProduct at high
  linarith [(box.2 i hi).1]

theorem individual :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n H : ℕ} (D : Atlas n) (B : Finset D.V) (F : Finset (Fin n)) (δ : ℝ)
      (x : Fin n → ℝ) (p q : D.V → ℝ),
      D.Local → D.Clean F → 0 < δ → Interior F δ x → D.Realizes x p → D.Trimmed B H δ p q →
        D.Passes 0 (fun i ↦ if i ∈ F \ D.zone B (2*H) then room H else 0) q := by
  intro n H D B F δ x p q ok clean pos box real trim j
  let S := F \ D.zone B (2*H)
  let u := fun i ↦ if i ∈ S then room H else 0
  have nonneg (i) : 0 ≤ u i := by
    unfold u room
    split <;> positivity
  by_cases zero : D.value j q = 0
  · exact ⟨0,fun i ↦ ⟨le_rfl,nonneg i⟩,by simp [Atlas.reads,zero]⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show D.live F j ≠ ∅ from fun h ↦
    zero (sub_eq_zero.mpr (congrArg q (clean j h))))
  obtain ⟨hi,nz⟩ := mem_filter.mp hi
  have pick : ∃ a ∈ F, (D.z j a = 1 ∧ 0 < D.value j q) ∨ (D.z j a = -1 ∧ D.value j q < 0) := by
    rcases lt_or_gt_of_ne zero with neg | high
    · have low : -δ < realGain (-D.z j) ⬝ᵥ x := by
        rw [show realGain (-D.z j) = -realGain (D.z j) by ext; simp [realGain],
          neg_dotProduct,neg_lt_neg_iff]
        exact (real.2 j).trans_lt (lt_of_not_ge fun ge ↦ neg.not_ge (trim.lower j ge))
      obtain ⟨a,ha,eq⟩ := hasOne (z := -D.z j) (fun i ↦ by simpa using ok.unit j i)
        pos box hi (by simpa using nz) low
      exact ⟨a,ha,.inr ⟨by rw [Pi.neg_apply] at eq; omega,neg⟩⟩
    have low : -δ < realGain (D.z j) ⬝ᵥ x :=
      (lt_of_not_ge fun le ↦ high.not_ge (trim.upper j le)).trans_eq (real.2 j).symm
    obtain ⟨a,ha,eq⟩ := hasOne (ok.unit j) pos box hi nz low
    exact ⟨a,ha,.inl ⟨eq,high⟩⟩
  obtain ⟨a,ha,sign⟩ := pick
  have keep : a ∈ S := by
    refine mem_sdiff.mpr ⟨ha,fun h ↦ zero (trim.vanishes j ?_)⟩
    have nz' : D.z j a ≠ 0 := by rcases sign with h|h <;> omega
    rw [← ok.support j a nz']
    exact (mem_filter.mp h).2
  have size : |D.value j q| ≤ room H := by
    refine (abs_sub _ _).trans ?_
    unfold room
    linarith [trim.range (D.left j),trim.range (D.right j)]
  refine ⟨Pi.single a |D.value j q|,?_,?_⟩
  · intro b
    change _ ∧ _ ≤ u b
    by_cases eq : b = a
    · subst b
      simpa [u,keep] using And.intro (abs_nonneg (D.value j q)) size
    simpa [Pi.single_eq_of_ne eq] using nonneg b
  rw [Atlas.reads,dotProduct_single]
  rcases sign with ⟨eq,h⟩ | ⟨eq,h⟩
  · simp [realGain,eq,abs_of_pos h]
  simp [realGain,eq,abs_of_neg h]

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Restoring the unchanged blocks

Lift the individual tests simultaneously, then restore the original
coordinates outside the larger zone. Every comparison reads just one
block, so it sees either the full lift or the original reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain
open scoped Classical

variable {n : ℕ} {D : Atlas n} {B : Finset D.V}

private theorem nested {a b : ℕ} (le : a ≤ b) : D.zone B a ⊆ D.zone B b := by
  intro i hi
  obtain ⟨w,site,free,v,hv,path⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,w,site,free,v,hv,path.mono (by exact fun _ h ↦ h) le⟩

private theorem readBlock (ok : D.Local) (j : D.J) {x y : Fin n → ℝ}
    (agree : ∀ i, D.owner i = D.block j → x i = y i) : D.reads j x = D.reads j y := by
  unfold Atlas.reads dotProduct
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases zero : D.z j i = 0
  · simp [realGain,zero]
  rw [agree i (ok.support j i zero)]

theorem localChangeOf (make : (
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n H : ℕ} (D : Atlas n) (B : Finset D.V) (δ : ℝ) (p : D.V → ℝ),
      D.Local → D.G.Stable B → 0 < δ → D.Odd p → (∀ v, |p v| ≤ H) →
        D.Trimmed B H δ p (D.reset B H δ p))) :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n k H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
      (B : Finset D.V) (F : Finset (Fin n)) (δ : ℝ),
      D.Valid → D.Clean F → D.Presents U F → D.Bounded F H → D.G.Stable B → 0 < δ →
        Modify U F (F \ D.zone B (2*H)) (D.zone B (reach H δ)) δ (room H) := by
  intro n k H D U B F δ ok clean pres bound stable pos
  refine ⟨sdiff_subset,?_⟩
  intro x interior ker
  obtain ⟨p,real⟩ := (pres x interior.1).mp ker
  have old (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    by_cases hi : i ∈ F
    · exact ⟨pos.le.trans (interior.2 i hi).1,(interior.2 i hi).2⟩
    simp [interior.1 i hi]
  let q := D.reset B H δ p
  have trim : D.Trimmed B H δ p q := make D B δ p ok.toLocal stable pos real.1
    (bound x p interior.1 (fun i ↦ by rw [abs_of_nonneg (old i).1]; exact (old i).2) real)
  let S := F \ D.zone B (2*H)
  let A := D.zone B (reach H δ)
  let u := fun i ↦ if i ∈ S then room H else 0
  have space : 1 ≤ room H := by unfold room; simp
  have ord (i) : (0 : Fin n → ℝ) i ≤ u i := by
    unfold u
    split
    · exact zero_le_one.trans space
    exact le_rfl
  obtain ⟨y,box,test⟩ := ok.lift 0 u q ord trim.odd
    (individual D B F δ x p q ok.toLocal clean pos interior real trim)
  let z := fun i ↦ if i ∈ A then y i else x i
  have supp : On S z := by
    intro i hi
    by_cases mem : i ∈ A
    · have zero : u i = 0 := ite_eq_right hi
      exact (ite_eq_left mem).trans (le_antisymm ((box i).2.trans_eq zero) (box i).1)
    have outside : i ∉ F := fun hf ↦ hi (mem_sdiff.mpr ⟨hf,fun h ↦
      mem (nested (by unfold reach; omega : 2*H ≤ reach H δ) h)⟩)
    exact (ite_eq_right mem).trans (interior.1 i outside)
  refine ⟨z,supp,fun i ↦ ?_,?_,fun i hi ↦ ite_eq_right hi⟩
  · unfold z
    split
    · refine ⟨(box i).1,(box i).2.trans ?_⟩
      unfold u
      split
      · exact le_rfl
      exact zero_le_one.trans space
    exact ⟨(old i).1,(old i).2.trans space⟩
  have onF : On F z := fun i hi ↦ supp i fun h ↦ hi (mem_sdiff.mp h).1
  refine (pres z onF).mpr ⟨q,trim.odd,fun j ↦ ?_⟩
  by_cases hit : D.touches B (reach H δ) (D.block j)
  · refine (readBlock ok.toLocal j (x := z) (y := y) ?_).trans (test.2 j)
    intro i owner
    exact ite_eq_left (mem_filter.mpr ⟨mem_univ _,owner.symm ▸ hit⟩)
  rw [trim.agrees j hit,← real.2 j]
  refine readBlock ok.toLocal j fun i owner ↦ ite_eq_right ?_
  intro mem
  exact hit (owner ▸ (mem_filter.mp mem).2)

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Peeling one disjoint binary word per unit of height -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

private def clip (x : ℝ) := min 1 (max (-1) x)

private theorem clip_odd (x : ℝ) : clip (-x) = - clip x := by
  unfold clip
  grind

private theorem clip_int (x : ℤ) : ∃ y : ℤ, clip x = y := by
  refine ⟨min 1 (max (-1) x),?_⟩
  simp [clip]

private theorem toward (a b : ℝ) :
    min 0 (a-b) ≤ clip a - clip b ∧ clip a - clip b ≤ max 0 (a-b) := by
  unfold clip
  grind

theorem Atlas.zero (D : Atlas n) : D.Realizes 0 0 := by
  constructor
  · intro v; simp
  intro j
  simp [reads,value]

theorem Atlas.sub {D : Atlas n} {x y : Fin n → ℝ} {p q : D.V → ℝ}
    (u : D.Realizes x p) (v : D.Realizes y q) : D.Realizes (x-y) (p-q) := by
  constructor
  · intro w
    simp only [Pi.sub_apply,u.1 w,v.1 w]
    ring
  intro j
  rw [reads,dotProduct_sub,← reads,← reads,u.2 j,v.2 j]
  simp only [value,Pi.sub_apply]
  ring

private theorem peel (interp : (
    ∀ {n : ℕ} (z : Fin n → ℤ) (l u : Fin n → ℝ) (a b c : ℝ),
      Achieves z l u a → Achieves z l u b → a ≤ c → c ≤ b → Achieves z l u c)) {D : Atlas n} (ok : D.Valid)
    {x : Fin n → ℤ} {p : D.V → ℝ} (bits : ∀ i, x i = 0 ∨ x i = 1)
    (hx : D.Realizes (realGain x) p) (ints : D.Integral p) :
    ∃ y : Fin n → ℤ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) ∧
      D.Realizes (realGain y) (clip ∘ p) := by
  have pos (i) : (0 : Fin n → ℤ) i ≤ x i := by
    change 0 ≤ x i
    rcases bits i with h|h <;> simp [h]
  apply ok.lattice (0 : Fin n → ℤ) x (clip ∘ p) pos
  · intro v
    simp [Function.comp,hx.1 v,clip_odd]
  · intro v
    obtain ⟨m,h⟩ := ints v
    rw [Function.comp_apply,h]
    exact clip_int m
  intro j
  let A := Achieves (D.z j) (realGain 0) (realGain x)
  have zero : A 0 := by
    refine ⟨0,fun i ↦ ?_,dotProduct_zero _⟩
    simpa [realGain] using pos i
  have full : A (D.value j p) := by
    refine ⟨realGain x,fun i ↦ ⟨?_,le_rfl⟩,hx.2 j⟩
    simpa [realGain] using pos i
  have le : min 0 (D.value j p) ≤ D.value j (clip ∘ p) ∧
      D.value j (clip ∘ p) ≤ max 0 (D.value j p) := toward _ _
  have lower : A (min 0 (D.value j p)) := by rcases min_choice 0 (D.value j p) with h|h <;> rw [h] <;> assumption
  have upper : A (max 0 (D.value j p)) := by rcases max_choice 0 (D.value j p) with h|h <;> rw [h] <;> assumption
  exact interp _ _ _ _ _ _ lower upper le.1 le.2

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Cutting at successive depths inside coherent patches

A vertex is on layer i if its radius-i ball fits in the patch but the
next ball does not. Delete this layer and its reverse in every patch.
Along a surviving walk, containment of the radius-i ball propagates.
Within a radius-R ball the layers of one patch span at most 2R indices.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Finset
open scoped Classical

namespace Layers

variable {V : Type} [Fintype V] {G : Mirror V} {A : Finset (Finset V)}
    {X : Finset V} {u v : V} {i k R t : ℕ}

private def layer (G : Mirror V) (X : Finset V) (i : ℕ) (v : V) :=
  G.ball univ i v ⊆ X ∧ ¬ G.ball univ (i+1) v ⊆ X

def cut (G : Mirror V) (A : Finset (Finset V)) (i : ℕ) :=
  univ.filter fun v ↦ ∃ X ∈ A, layer G X i v ∨ layer G X i (G.rev v)

theorem stable : G.Stable (cut G A i) := by
  intro v hv
  obtain ⟨X,hX,h⟩ := (mem_filter.mp hv).2
  refine mem_filter.mpr ⟨mem_univ _,X,hX,?_⟩
  rw [G.rev_rev]
  exact h.symm

private theorem along (hX : X ∈ A) (p : G.Walk (univ \ cut G A i) k u v)
    (start : G.ball univ i u ⊆ X) : G.ball univ i v ⊆ X := by
  induction p with
  | here => exact start
  | @step k u w v hu edge tail ih =>
    have deep : G.ball univ (i+1) u ⊆ X := by
      by_contra outside
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,X,hX,.inl ⟨start,outside⟩⟩)
    apply ih
    intro z hz
    obtain ⟨r,le,walk⟩ := Mirror.mem_ball.mp hz
    exact deep (Mirror.mem_ball.mpr ⟨r+1,Nat.succ_le_succ le,.step (mem_univ _) edge walk⟩)

theorem balanced (good : ∀ X ∈ A, G.Coherent X)
    (cover : ∀ v ∈ univ, ∃ X ∈ A, G.ball univ t v ⊆ X) (le : i ≤ t) :
    ¬ G.Bad (univ \ cut G A i) := by
  rintro ⟨_,v,ne,k,_,p⟩
  obtain ⟨X,hX,sub⟩ := cover v (mem_univ _)
  have start : G.ball univ i v ⊆ X := fun _ hz ↦
    sub (Mirror.mem_ball.mpr ((Mirror.mem_ball.mp hz).mono Subset.rfl le))
  have self (w : V) : w ∈ G.ball univ i w :=
    Mirror.mem_ball.mpr ⟨0,Nat.zero_le _,.here (mem_univ _)⟩
  exact (good X hX).1 v (start (self _)) ne (along hX p start (self _))

private def hits (G : Mirror V) (t R : ℕ) (v : V) (X : Finset V) :=
  univ.filter fun i : Fin t ↦ ∃ w, G.Near univ R v w ∧ layer G X i.val w

private theorem few : (hits G t R v X).card ≤ 2*R+1 := by
  let H := hits G t R v X
  by_cases live : H.Nonempty
  · let a := H.min' live
    have ha : a ∈ H := min'_mem _ live
    obtain ⟨u,near,_,out⟩ := (mem_filter.mp ha).2
    have gap (b : Fin t) (hb : b ∈ H) : b.val ≤ a.val + 2*R := by
      obtain ⟨w,hw,inside,_⟩ := (mem_filter.mp hb).2
      by_contra! large
      apply out
      intro z hz
      have path := (hw.symm.trans near).trans (Mirror.mem_ball.mp hz)
      exact inside (Mirror.mem_ball.mpr (path.mono Subset.rfl (by omega)))
    refine (card_le_card_of_injOn (s := H) (t := range (2*R+1))
      (fun b ↦ b.val - a.val) ?_ ?_).trans (card_range _).le
    · intro b hb
      apply mem_range.mpr
      change b.val - a.val < 2*R+1
      have := gap b hb
      omega
    intro b hb c hc eq
    have lb : a ≤ b := min'_le H b hb
    have lc : a ≤ c := min'_le H c hc
    change b.val - a.val = c.val - a.val at eq
    omega
  rw [show hits G t R v X = ∅ from not_nonempty_iff_eq_empty.mp live,card_empty]
  exact Nat.zero_le _

theorem overlap (G : Mirror V) (A : Finset (Finset V)) (t R : ℕ) (v : V) :
    (univ.filter fun i : Fin t ↦ ∃ w ∈ cut G A i.val, G.Near univ R v w).card ≤
      A.card * ((2*R+1) + (2*R+1)) := by
  let both (X : Finset V) := hits G t R v X ∪ hits G t R (G.rev v) X
  have count (X) (_ : X ∈ A) : (both X).card ≤ (2*R+1) + (2*R+1) :=
    (card_union_le _ _).trans (Nat.add_le_add few few)
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul A both _ count)
  intro i hi
  obtain ⟨w,hw,path⟩ := (mem_filter.mp hi).2
  obtain ⟨X,hX,h⟩ := (mem_filter.mp hw).2
  refine mem_biUnion.mpr ⟨X,hX,mem_union.mpr ?_⟩
  rcases h with h|h
  · exact .inl (mem_filter.mpr ⟨mem_univ _,w,path,h⟩)
  exact .inr (mem_filter.mpr ⟨mem_univ _,G.rev w,path.flip (Mirror.Stable.univ G),h⟩)

end Layers

theorem mirrorCuts :
    ∀ q R : ℕ, ∃ a : ℕ, ∀ t : ℕ, ∃ K : ℕ, ∀ {V : Type} [Fintype V] (G : Mirror V),
      G.Pack univ q → ¬ G.Short univ K →
      ∃ D : Fin t → Finset V, (∀ i, G.Stable (D i) ∧ ¬ G.Bad (univ \ D i)) ∧
        ∀ v, (univ.filter fun i ↦ ∃ w ∈ D i, G.Near univ R v w).card ≤ a := by
  intro q R
  obtain ⟨l,cover⟩ := paddedCover q
  refine ⟨l * ((2*R+1) + (2*R+1)),fun t ↦ ?_⟩
  obtain ⟨K,patches⟩ := cover t
  refine ⟨K,?_⟩
  intro V _ G pack long
  obtain ⟨A,size,good,deep⟩ := patches G univ (Mirror.Stable.univ G) pack long
  refine ⟨fun i ↦ Layers.cut G A i.val,fun i ↦ ⟨Layers.stable,?_⟩,fun v ↦ ?_⟩
  · exact Layers.balanced (fun X hX ↦ (good X hX).2) deep i.isLt.le
  exact (Layers.overlap G A t R v).trans (Nat.mul_le_mul_right _ size)

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Module

private theorem diagBound (a : ℕ) (B : ℝ) (hb : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r t : ℕ} (U : Submodule ℝ ((Fin r → ℝ) →ₗ[ℝ] ℝ))
      (f : Fin t → (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin t → Fin r → ℝ),
      finrank ℝ U ≤ a → (∀ i, f i ∈ U) → (∀ i, ∑ j, |f i (e j)| ≤ B) →
      ∑ i, |f i (e i)| ≤ K := by
  induction a generalizing B with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro r t U f e rank mem _
    have bot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero rank)
    have vanish (i) : f i = 0 := by simpa [bot] using mem i
    simp [vanish]
  | succ a ih =>
    obtain ⟨K, hk, bound⟩ := ih (B + B) (add_nonneg hb hb)
    refine ⟨K + B, add_nonneg hk hb, ?_⟩
    intro r t U f e rank mem row
    by_cases z : ∀ i, f i (e i) = 0
    · simpa [z] using add_nonneg hk hb
    obtain ⟨j, hj⟩ := not_forall.mp z
    obtain ⟨p, _, largest⟩ := exists_max_image univ (fun i ↦ |f i (e j)|) ⟨j, mem_univ j⟩
    have pos : 0 < |f p (e j)| := (abs_pos.mpr hj).trans_le (largest j (mem_univ _))
    let c := fun i ↦ f i (e j) / f p (e j)
    have unit (i) : |c i| ≤ 1 := by
      unfold c
      rw [abs_div, div_le_iff₀ pos, one_mul]
      exact largest i (mem_univ _)
    have scaled (i l) : |c i * f p (e l)| ≤ |f p (e l)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (unit i)
    let g := fun i ↦ f i - c i • f p
    let ev : ((Fin r → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x (e j)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let V := U ⊓ LinearMap.ker ev
    have low : finrank ℝ V ≤ a := by
      by_contra! high
      have eq : V = U := Submodule.eq_of_le_of_finrank_le inf_le_left (rank.trans high)
      have hit : f p ∈ V := eq.symm ▸ mem p
      exact (abs_pos.mp pos) hit.2
    have inside (i) : g i ∈ V := by
      refine ⟨U.sub_mem (mem i) (U.smul_mem _ (mem p)), ?_⟩
      change f i (e j) - c i * f p (e j) = 0
      unfold c
      rw [div_mul_cancel₀ _ (abs_pos.mp pos), sub_self]
    have cost (i) : ∑ l, |g i (e l)| ≤ B + B := by
      refine le_trans (b := ∑ l, (|f i (e l)| + |f p (e l)|)) (sum_le_sum fun l _ ↦ ?_) ?_
      · exact (abs_sub _ _).trans (add_le_add le_rfl (scaled i l))
      rw [sum_add_distrib]
      exact add_le_add (row i) (row p)
    refine le_trans (b := ∑ i, (|g i (e i)| + |f p (e i)|)) (sum_le_sum fun i _ ↦ ?_) ?_
    · have eq : g i (e i) + c i * f p (e i) = f i (e i) := sub_add_cancel _ _
      exact (congrArg abs eq.symm).le.trans ((abs_add_le _ _).trans (add_le_add le_rfl (scaled i i)))
    rw [sum_add_distrib]
    exact add_le_add (bound V g e low inside cost) (row p)

theorem smallDiagonal :
    ∀ (a : ℕ) (δ B : ℝ), 0 < δ → 0 ≤ B → ∃ t : ℕ, ∀ {r : ℕ}, r ≤ a →
      ∀ (f : Fin t → (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin t → Fin r → ℝ),
        (∀ i, ∑ j, |f i (e j)| ≤ B) → ∃ i, f i (e i) ≤ δ := by
  intro a δ B hδ hb
  obtain ⟨K, _, bound⟩ := diagBound a B hb
  obtain ⟨t, ht⟩ := exists_nat_gt (K / δ)
  refine ⟨t, ?_⟩
  intro r hr f e row
  have rank : finrank ℝ (⊤ : Submodule ℝ ((Fin r → ℝ) →ₗ[ℝ] ℝ)) ≤ a := by
    rwa [finrank_top, finrank_linearMap_self, finrank_pi, Fintype.card_fin]
  by_contra! bad
  have lower : ∑ _i : Fin t, δ ≤ ∑ i, |f i (e i)| :=
    sum_le_sum fun i _ ↦ (bad i).le.trans (le_abs_self _)
  have le := lower.trans (bound ⊤ f e rank (fun _ ↦ Submodule.mem_top) row)
  exact ((div_lt_iff₀ hδ).mp ht).not_ge (by simpa using le)

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # The gain rank bounds the number of incompatible cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

theorem keepGain :
    ∀ a b : ℕ, ∀ δ H : ℝ, 0 < δ → δ ≤ 1/2 → 1 ≤ H →
      ∃ t : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
        (W : Matrix (Fin r) (Fin N) ℤ) (F : Finset (Fin N))
        (S A : Fin t → Finset (Fin N)),
        r ≤ a → Overlap A b → (∀ i, Modify T F (S i) (A i) δ H) →
        ∀ z, On F z → (∀ i ∈ F, 2*δ ≤ z i ∧ z i ≤ 1/2) → realMatrix T *ᵥ z = 0 →
        ∃ i y, On (S i) y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
          realMatrix W *ᵥ y = realMatrix W *ᵥ z := by
  intro a b δ H pos small large
  have hH : 0 ≤ H := zero_le_one.trans large
  obtain ⟨t,low⟩ := smallDiagonal a δ (1 + (b : ℝ)*H) pos (by positivity)
  refine ⟨t,?_⟩
  intro N h r T W F S A rank overlap fix z supp box ker
  by_contra fail
  choose f e err bound strict using fun i ↦
    forceOne T W pos small large (fix i) supp box ker (fun v ↦ fail ⟨i,v⟩)
  have rows (i) : ∑ j, |f i (realMatrix W *ᵥ e j)| ≤ 1 + (b : ℝ)*H :=
    smallError T F A H hH overlap e err ((f i).comp (realMatrix W).mulVecLin) (bound i)
  obtain ⟨i,le⟩ := low rank f (fun j ↦ realMatrix W *ᵥ e j) rows
  exact (strict i).not_ge le

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Uniform reduction of exceptional pinning steps

Dilate to a point with an interior margin on its new support. Choose
the dilation large enough both to undo a local modification at the
requested load and to invoke small deletion at the next recursive load.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain
open scoped Classical

variable {N n k h r a t b c d q : ℕ} {δ H ε m : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    {U : Matrix (Fin k) (Fin n) ℤ} {p : Fin r → ℤ}

private theorem rescaled {z : Fin N → ℝ}
    (hm : 0 < m) (bound : H ≤ ε*m) (load : Load z H)
    (ker : realMatrix T *ᵥ z = 0) (gain : realMatrix W *ᵥ z = m • realGain p) :
    Leveled T W p ε (m⁻¹ • z) := by
  refine ⟨fun i ↦ ?_,?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]
    exact ⟨div_nonneg (load i).1 hm.le,(div_le_iff₀ hm).mpr ((load i).2.trans bound)⟩
  · rw [mulVec_smul,ker,smul_zero]
  rw [mulVec_smul,gain,inv_smul_smul₀ hm.ne']

private theorem query {F S : Finset (Fin n)} (scheme : Scheme U t b c δ H q F)
    (sub : S ⊆ F) :
    Options U S t b δ H ∨ ∃ l Z, q = l+1 ∧ Z.card ≤ c ∧ Scheme U t b c δ H l (S \ Z) := by
  cases q with
  | zero => exact .inl (scheme S sub)
  | succ l =>
    rcases scheme S sub with done|⟨Z,size,next⟩
    · exact .inl done
    exact .inr ⟨l,Z,rfl,size,next⟩

private def Solves (a d t b c q : ℕ) (H ε δ : ℝ) : Prop :=
  ∀ {N n h k r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (U : Matrix (Fin k) (Fin n) ℤ) (e : Fin n → Fin N),
    r ≤ a → Gain.Frame T W d → Component T U e →
    ∀ B, Scheme U t b c (margin d) H q B →
    ∀ p x, On B (x ∘ e) → Leveled T W p δ x →
      ∃ y, Leveled T W p ε y ∧ Within y x ∧ Roundable U (y ∘ e)

theorem schemeFlex :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ P q a d, HasScheme P q d → Flexible P a d := by
  rintro P q a d ⟨H,b,large,schemes⟩ ε pos
  have hH : 0 < H := zero_lt_one.trans_le large
  obtain ⟨t,keep⟩ := keepGain a b (margin d) H (margin_pos d)
    ((margin_le d).trans (by norm_num)) large
  obtain ⟨c,init⟩ := schemes t
  have step (j : ℕ) (η : ℝ) (hη : 0 < η)
      (prev : ∀ l, j = l+1 → Solves a d t b c l H ε η) :
      ∃ δ, 0 < δ ∧ Solves a d t b c j H ε δ := by
    obtain ⟨ρ,hρ,delete⟩ := smallDeletion d c η hη
    obtain ⟨δ,hδ,dilate⟩ := gainInterior d (min (ε/H) ρ) (lt_min (div_pos pos hH) hρ)
    refine ⟨δ,hδ,?_⟩
    intro N n h k r T W U e rank frame comp B scheme p x old load
    obtain ⟨m,z,hm,scale,sub,box,ker,gain⟩ := dilate T W frame p x load
    let F := univ.filter fun v ↦ z v ≠ 0
    have supp : On F z := fun v hv ↦ by simpa [F] using hv
    have inside (v) (hv : v ∈ F) : 2*margin d ≤ z v ∧ z v ≤ 1/2 :=
      (box v).resolve_left (mem_filter.mp hv).2
    have allowed : positions e F ⊆ B := by
      intro i hi
      by_contra miss
      exact (mem_filter.mp (mem_filter.mp hi).2).2 (sub _ (old i miss))
    rcases query scheme allowed with options|⟨l,Z,eq,size,next⟩
    · obtain ⟨S,A,overlap,mods,round⟩ := globalOptions T U e F _ _ comp
        (margin_pos d) large options
      obtain ⟨i,y,onS,small,yt,yw⟩ := keep T W F S A rank overlap mods z supp inside ker
      have enough := scale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le)
      rw [div_mul_eq_mul_div,le_div_iff₀ hH,one_mul] at enough
      refine ⟨_,rescaled hm enough small yt (yw.trans gain),?_,round i _ ?_⟩
      · intro v hv
        have off : v ∉ F := fun mem ↦ (mem_filter.mp mem).2 (sub v hv)
        simp [onS v (fun mem ↦ off ((mods i).1 mem))]
      intro v hv
      simp [onS v hv]
    -- Return to the original integral gain before deleting the exceptional coordinates.
    have enough := scale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le)
    have unit : Load z 1 := by
      intro v
      rcases box v with zero|⟨lo,hi⟩
      · simp [zero]
      constructor <;> linarith [margin_pos d]
    obtain ⟨small,zt,zw⟩ := rescaled hm enough unit ker gain
    have onF : On F (m⁻¹ • z) := fun v hv ↦ by simp [supp v hv]
    have reading : realMatrix W *ᵥ (m⁻¹ • z) = ((1 : ℕ) : ℝ) • realGain p := by simpa using zw
    obtain ⟨y,hy,low,values⟩ := delete _ frame.joint F (Z.image e)
      (card_image_le.trans size) _ _ onF small (stacked_reading zt reading)
    obtain ⟨yt,yw⟩ := split_reading values
    have localY : On (positions e F \ Z) (y ∘ e) := by
      intro i hi
      apply hy
      intro mem
      obtain ⟨live,free⟩ := mem_sdiff.mp mem
      exact hi (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,live⟩,
        fun hit ↦ free (mem_image_of_mem e hit)⟩)
    obtain ⟨w,final,within,round⟩ := prev l eq T W U e rank frame comp _ next p y localY
      ⟨low,yt,by simpa using yw⟩
    refine ⟨w,final,fun v hv ↦ within v (hy v ?_),round⟩
    exact fun mem ↦ (mem_filter.mp (mem_sdiff.mp mem).1).2 (sub v hv)
  have run (j : ℕ) : ∃ δ, 0 < δ ∧ Solves a d t b c j H ε δ := by
    induction j with
    | zero => exact step 0 1 zero_lt_one (by simp)
    | succ j ih =>
      obtain ⟨η,hη,prev⟩ := ih
      apply step (j+1) η hη
      intro l eq
      exact Nat.succ.inj eq ▸ prev
  obtain ⟨δ,hδ,solve⟩ := run q
  refine ⟨δ,hδ,?_⟩
  intro N n h k r T W U e rank frame comp fit p x load
  exact solve T W U e rank frame comp _ (init U fit) p x
    (fun i miss ↦ (miss (mem_univ i)).elim) load

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # A short path to the reversed literal

Take the odd part of the capped distance to the reversed literal.
Each test permits the entire interval between plus and minus its live
length. The distance inequalities place our comparisons in those
intervals, so the height bound applies to the odd part.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain
open scoped Classical

variable {n : ℕ} (D : Atlas n) (F : Finset (Fin n))

private theorem distances (target : D.V) (cap : ℕ) :
    ∃ d : D.V → ℕ, d target = 0 ∧ (∀ v, d v = cap ∨ D.Path F (d v) v target) ∧
      ∀ (j : D.J) a b, D.Step j a b → (d a : ℝ) ≤ (D.live F j).card + (d b : ℝ) := by
  have ex (v : D.V) : ∃ k, k = cap ∨ D.Path F k v target := ⟨cap,.inl rfl⟩
  let d := fun v ↦ Nat.find (ex v)
  have spec (v) : d v = cap ∨ D.Path F (d v) v target := Nat.find_spec (ex v)
  refine ⟨d,Nat.eq_zero_of_le_zero (Nat.find_min' (ex target) (.inr (.here _))),spec,?_⟩
  intro j a b step
  suffices d a ≤ (D.live F j).card + d b by exact_mod_cast this
  rcases spec b with eq | path
  · rw [eq]
    exact (Nat.find_min' (ex a) (.inl rfl)).trans (Nat.le_add_left _ _)
  exact Nat.find_min' (ex a) (.inr (.cons step path))

private def radius (i : Fin n) : ℝ := if i ∈ F then 1 else 0

private theorem passesBox (ok : D.Local) {p : D.V → ℝ}
    (diff : ∀ j, |D.value j p| ≤ (D.live F j).card) :
    D.Passes (-(radius F)) (radius F) p := by
  intro j
  let x := fun i ↦ if i ∈ F then realGain (D.z j) i else 0
  have box (i) : |x i| ≤ radius F i := by
    by_cases hi : i ∈ F
    · simp only [x,radius,hi,ite_true,realGain]
      exact_mod_cast ok.unit j i
    simp [x,radius,hi]
  have top : realGain (D.z j) ⬝ᵥ x = ((D.live F j).card : ℝ) := by
    have same : realGain (D.z j) ⬝ᵥ x = ∑ i ∈ D.live F j, (1 : ℝ) := by
      rw [dotProduct,Atlas.live,sum_filter]
      refine Eq.trans (sum_subset (subset_univ F) ?_).symm ?_
      · intro i _ hi
        simp [x,hi]
      exact sum_congr rfl fun i hi ↦ by
        have small := ok.unit j i
        have ternary : D.z j i = 0 ∨ D.z j i = 1 ∨ D.z j i = -1 := by
          have := abs_le.mp small
          omega
        rcases ternary with h | h | h <;> simp [x,hi,realGain,h]
    simpa using same
  have bot : realGain (D.z j) ⬝ᵥ (-x) = -((D.live F j).card : ℝ) := by
    rw [dotProduct_neg,top]
  exact interpolate _ _ _ _ _ _ ⟨-x,fun i ↦ abs_le.mp (by rw [Pi.neg_apply,abs_neg]; exact box i),bot⟩
    ⟨x,fun i ↦ abs_le.mp (box i),top⟩ (abs_le.mp (diff j)).1 (abs_le.mp (diff j)).2

private theorem oddBound {H : ℕ} (ok : D.Valid) (bound : D.Bounded F H)
    {p : D.V → ℝ} (odd : D.Odd p) (diff : ∀ j, |D.value j p| ≤ (D.live F j).card) :
    ∀ v, |p v| ≤ H := by
  have rad (i) : 0 ≤ radius F i ∧ radius F i ≤ 1 := by
    unfold radius
    split <;> simp
  obtain ⟨x,box,real⟩ := ok.lift _ _ p (fun i ↦ neg_le_self (rad i).1) odd
    (passesBox D F ok.toLocal diff)
  have size (i) : |x i| ≤ radius F i := abs_le.mpr (box i)
  refine bound x p ?_ (fun i ↦ (size i).trans (rad i).2) real
  intro i hi
  exact abs_nonpos_iff.mp (by simpa [radius,hi] using size i)

theorem opposite :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n H : ℕ} (D : Atlas n) (F : Finset (Fin n)), D.Valid → D.Bounded F H →
      ∀ v, ∃ m ≤ 2*H, D.Path F m v (D.G.rev v) := by
  intro n H D F ok bound v
  obtain ⟨d,zero,spec,step⟩ := distances D F (D.G.rev v) (2*H+1)
  let p := fun w ↦ ((d w : ℝ) - d (D.G.rev w))/2
  have odd : D.Odd p := by
    intro w
    unfold p
    rw [D.G.inv,← neg_div,neg_sub]
  have diff (j) : |D.value j p| ≤ (D.live F j).card := by
    have ab := step j _ _ (.inl ⟨rfl,rfl⟩)
    have ba := step j _ _ (.inr (.inl ⟨rfl,rfl⟩))
    have revab := step j _ _ (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    have revba := step j _ _ (.inr (.inr (.inr ⟨rfl,rfl⟩)))
    unfold Atlas.value p
    rw [abs_le]
    constructor <;> linarith
  have le := (le_abs_self _).trans (oddBound D F ok bound odd diff v)
  unfold p at le
  rw [zero,Nat.cast_zero,sub_zero] at le
  have size : d v ≤ 2*H := by exact_mod_cast (show (d v : ℝ) ≤ 2*H by linarith)
  rcases spec v with eq | path
  · omega
  exact ⟨d v,size,path⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Sequential support restriction on parallel factors

The second restriction only removes support, so the first factor retains
its rounding guarantee. Each step keeps the ambient gain equations. The
two integer roundings extend by zero on complementary coordinate sets.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Function Gain Gain.RaiseSheet
open GroupOptimization.DeltaModularIP.Shared.Flow

variable {N n m h k l : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {U : Matrix (Fin k) (Fin n) ℤ} {V : Matrix (Fin l) (Fin m) ℤ}
    {e : Fin n → Fin N} {f : Fin m → Fin n} {B : Finset (Fin N)}

theorem Component.trans (outer : Component T U e) (inner : Component U V f) :
    Component T V (e ∘ f) := by
  refine ⟨outer.inj.comp inner.inj,fun x hx ↦ inner.project _ (outer.project x hx),?_⟩
  intro x y hx hy same
  apply outer.replace x y hx
  · apply inner.replace (x ∘ e) (y ∘ e) (outer.project _ hx) hy
    intro j hj
    exact same (e j) fun ⟨a,ha⟩ ↦ hj ⟨a,outer.inj ha⟩
  intro j hj
  exact same j fun ⟨a,ha⟩ ↦ hj ⟨f a,ha⟩

theorem Component.of_separable (sep : Separable T B) :
    Component T (restrictCols B T) (B.orderEmbOfFin rfl) := by
  have proj (x) (hx : realMatrix T *ᵥ x = 0) :
      realMatrix (restrictCols B T) *ᵥ (x ∘ B.orderEmbOfFin rfl) = 0 := by
    let u := fun i ↦ if i ∈ B then x i else 0
    have supp : On B u := fun _ hi ↦ ite_eq_right hi
    have eq : u ∘ B.orderEmbOfFin rfl = x ∘ B.orderEmbOfFin rfl :=
      funext fun i ↦ ite_eq_left (B.orderEmbOfFin_mem rfl i)
    rw [← eq,restrict_real T supp]
    exact sep x hx
  refine ⟨(B.orderEmbOfFin rfl).injective,proj,?_⟩
  intro x y hx hy same
  have supp : On B (y - x) := by
    intro j hj
    exact sub_eq_zero.mpr (same j (by rw [range_orderEmbOfFin]; exact hj))
  have eq := restrict_real T supp
  rw [show (y - x) ∘ B.orderEmbOfFin rfl =
    y ∘ B.orderEmbOfFin rfl - x ∘ B.orderEmbOfFin rfl from rfl,
    mulVec_sub,hy,proj x hx,sub_zero,mulVec_sub,hx,sub_zero] at eq
  exact eq.symm

private theorem side {x y : Fin N → ℝ} (sep : Separable T B)
    (rounding : Roundable (restrictCols B T) (y ∘ B.orderEmbOfFin rfl))
    (sub : Within x y) (ker : realMatrix T *ᵥ x = 0) :
    ∃ z : Fin N → ℤ, T *ᵥ z = 0 ∧ On B z ∧
      ∀ i ∈ B, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉ := by
  obtain ⟨w,hw,box⟩ := rounding (x ∘ B.orderEmbOfFin rfl) (fun i ↦ sub _)
    ((Component.of_separable sep).project x ker)
  refine ⟨pad B w,?_,off w,?_⟩
  · rw [← restrict_int T (off w),show pad B w ∘ B.orderEmbOfFin rfl = w from funext (at_col w)]
    exact hw
  intro i hi
  obtain ⟨j,rfl⟩ : i ∈ Set.range (B.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
  rw [at_col]
  exact box j

private theorem round_both {y : Fin N → ℝ} (sep : Separable T B)
    (left : Roundable (restrictCols B T) (y ∘ B.orderEmbOfFin rfl))
    (right : Roundable (restrictCols (univ \ B) T) (y ∘ (univ \ B).orderEmbOfFin rfl)) :
    Roundable T y := by
  intro x sub ker
  obtain ⟨u,hu,su,bu⟩ := side sep left sub ker
  obtain ⟨v,hv,sv,bv⟩ := side sep.compl right sub ker
  refine ⟨u+v,by rw [mulVec_add,hu,hv,zero_add],fun i ↦ ?_⟩
  by_cases hi : i ∈ B
  · rw [Pi.add_apply,sv i (by simp [hi]),add_zero]
    exact bu i hi
  rw [Pi.add_apply,su i hi,zero_add]
  exact bv i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

theorem combine :
    open Module in
    open scoped Classical in
    ∀ (P Q : Gain.Family) a d,
     Flexible P a d → Flexible Q a d → Flexible (Flow.Parallel P Q) a d := by
  intro P Q a d left right ε pos
  obtain ⟨η,hη,second⟩ := right ε pos
  obtain ⟨δ,hδ,first⟩ := left η hη
  refine ⟨δ,hδ,?_⟩
  intro N n h k r T W U e small frame component fit p x load
  obtain ⟨B,sep,fitB,fitC⟩ := parallel_of_fit fit
  obtain ⟨y,mid,sy,ly⟩ := first T W _ _ small frame
    (component.trans (Component.of_separable sep)) fitB p x load
  obtain ⟨z,final,sz,rz⟩ := second T W _ _ small frame
    (component.trans (Component.of_separable sep.compl)) fitC p y mid
  refine ⟨z,final,fun i hi ↦ sz i (sy i hi),round_both sep ?_ rz⟩
  intro u sub ker
  exact ly u (fun i hi ↦ sub i (sz _ hi)) ker

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Passing on both sides of a parallel decomposition

Lift the two local pin sets to their original coordinates. Each side
then loses only its own pins, and the two bounds add.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain
open GroupOptimization.DeltaModularIP.Shared.Flow

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {X : Finset (Fin N)}
    {P Q : Gain.Family}

private theorem liftPins {K : ℕ} (Z : Finset (Fin X.card)) (small : Z.card ≤ K)
    (fit : Fits P (restrictCols (univ \ Z) (restrictCols X T))) :
    ∃ S ⊆ X, S.card ≤ K ∧ Fits P (restrictCols (X \ S) T) := by
  refine ⟨Z.image (X.orderEmbOfFin rfl),?_,card_image_le.trans small,(fits_sdiff X Z).mp fit⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact X.orderEmbOfFin_mem rfl j

private theorem rejoin (sep : Separable T X) {S R : Finset (Fin N)}
    (s : S ⊆ X) (r : R ⊆ univ \ X)
    (left : Fits P (restrictCols (X \ S) T))
    (right : Fits Q (restrictCols ((univ \ X) \ R) T)) :
    Fits (Flow.Parallel P Q) (restrictCols (univ \ (S ∪ R)) T) := by
  let F := (univ : Finset (Fin N)) \ (S ∪ R)
  have l : F ∩ X = X \ S := by
    ext i
    simp only [F,mem_inter,mem_sdiff,mem_univ,true_and,mem_union,not_or]
    exact ⟨fun h ↦ ⟨h.2,h.1.1⟩,fun h ↦ ⟨⟨h.2,fun hi ↦ (mem_sdiff.mp (r hi)).2 h.1⟩,h.1⟩⟩
  have q : F ∩ (univ \ X) = (univ \ X) \ R := by
    ext i
    simp only [F,mem_inter,mem_sdiff,mem_univ,true_and,mem_union,not_or]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨fun hi ↦ h.1 (s hi),h.2⟩,h.1⟩⟩
  have eq : univ \ Wiring.keep F X = Wiring.keep F (univ \ X) := by
    ext i
    simp [Wiring.mem_keep]
  refine ⟨_,restrictCols F T,rfl,Wiring.keep F X,sep.read (F.orderEmbOfFin rfl),?_,?_⟩
  · rw [fits_nested,Wiring.image_keep,l]
    exact left
  rw [eq,fits_nested,Wiring.image_keep,q]
  exact right

theorem passParallel :
    open Module Function in
    open scoped Classical in
    ∀ (P Q A B : Gain.Family) c, Pass P A c → Pass Q B c →
      Pass (Flow.Parallel P Q) (Flow.Parallel A B) c := by
  rintro P Q A B c ⟨K,first⟩ ⟨L,second⟩
  refine ⟨K+L,?_⟩
  intro N h T fit one lim
  obtain ⟨X,sep,left,right⟩ := parallel_of_fit fit
  obtain ⟨⟨oneX,limX⟩,⟨oneY,limY⟩⟩ := sep.sides one lim
  obtain ⟨Z,size,a⟩ := first _ left oneX limX
  obtain ⟨W,bound,b⟩ := second _ right oneY limY
  obtain ⟨S,s,hs,ha⟩ := liftPins Z size a
  obtain ⟨R,r,hr,hb⟩ := liftPins W bound b
  exact ⟨S ∪ R,(card_union_le _ _).trans (Nat.add_le_add hs hr),rejoin sep s r ha hb⟩

private theorem signedParallel (p : SignedClosed P) (q : SignedClosed Q) :
    SignedClosed (Flow.Parallel P Q) := by
  intro N h T fit σ units
  obtain ⟨X,sep,left,right⟩ := parallel_of_fit fit
  exact ⟨_,_,rfl,X,sep.sign σ,
    p _ left (σ ∘ X.orderEmbOfFin rfl) (fun i ↦ units _),
    q _ right (σ ∘ (univ \ X).orderEmbOfFin rfl) (fun i ↦ units _)⟩

theorem together :
    open Module Function in
    open scoped Classical in
    ∀ (P Q : Gain.Family), Admits P → Admits Q → Admits (Flow.Parallel P Q) := by
  intro P Q p q
  refine ⟨parallelCopies P Q p.copies q.copies,parallelRestriction P Q p.restrict q.restrict,?_⟩
  intro c
  obtain ⟨A,sa,pa,fa⟩ := p.transfer c
  obtain ⟨B,sb,pb,fb⟩ := q.transfer c
  exact ⟨Flow.Parallel A B,signedParallel sa sb,passParallel P Q A B c pa pb,
    fun a d hd ↦ combine A B a d (fa a d hd) (fb a d hd)⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Pulling height comparisons back along signed coordinate maps

The signed total of each fiber is one old coordinate. An empty fiber
gives the singleton interval at zero. Local and simultaneous feasibility
therefore transport across arbitrary column maps, even for integer boxes.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain

variable {m n k : ℕ}

namespace Atlas

variable (D : Atlas m) (π : Fin n → Fin m) (s : Fin n → ℤ)

private def pull : Atlas n where
  I := D.I
  J := D.J
  V := D.V
  finite := D.finite
  G := D.G
  owner := D.owner ∘ π
  block := D.block
  left := D.left
  right := D.right
  z j i := D.z j (π i) * s i
  sites := D.sites

private theorem dot (z : Fin m → ℤ) (x : Fin n → ℝ) :
    realGain (fun i ↦ z (π i) * s i) ⬝ᵥ x = realGain z ⬝ᵥ totals π s x := by
  simp only [realGain,dotProduct,totals,Int.cast_mul,← sum_filter]
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2,mul_assoc]

private theorem realizes (x : Fin n → ℝ) (p : D.V → ℝ) :
    (D.pull π s).Realizes x p ↔ D.Realizes (totals π s x) p := by
  refine and_congr Iff.rfl (forall_congr' fun j ↦ ?_)
  exact iff_of_eq (congrArg (· = D.value j p) (dot π s (D.z j) x))

private theorem passes (unit : ∀ i, |s i| = 1) {l u : Fin n → ℝ}
    {p : D.V → ℝ} (ord : ∀ i, l i ≤ u i) (test : (D.pull π s).Passes l u p) :
    D.Passes (loSum π s l u) (hiSum π s l u) p := by
  intro j
  obtain ⟨x,hx,eq⟩ := test j
  exact ⟨totals π s x,(signedIntervals π s l u unit ord _).mpr ⟨x,hx,rfl⟩,
    (dot π s (D.z j) x).symm.trans eq⟩

private theorem ordered {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (unit : ∀ i, |s i| = 1) {l u : Fin n → K} (ord : ∀ i, l i ≤ u i) (j) :
    loSum π s l u j ≤ hiSum π s l u j := by
  have h := (signedIntervals π s l u unit ord (totals π s l)).mpr
    ⟨l,fun i ↦ ⟨le_rfl,ord i⟩,rfl⟩ j
  exact h.1.trans h.2

private theorem valid (unit : ∀ i, |s i| = 1) (ok : D.Valid) : (D.pull π s).Valid := by
  refine ⟨⟨?_,?_,ok.ends,ok.link,ok.clique⟩,?_,?_,?_⟩
  · intro j i
    change |D.z j (π i) * s i| ≤ 1
    rw [abs_mul,unit,mul_one]
    exact ok.unit _ _
  · intro j i hi
    exact ok.support j (π i) (left_ne_zero_of_mul hi)
  · intro x p q hp hq
    exact ok.unique _ _ _ ((D.realizes π s x p).mp hp) ((D.realizes π s x q).mp hq)
  · intro l u p ord odd test
    obtain ⟨y,hy,real⟩ := ok.lift _ _ p (ordered π s unit ord) odd
      (D.passes π s unit ord test)
    obtain ⟨x,hx,rfl⟩ := (signedIntervals π s l u unit ord y).mp hy
    exact ⟨x,hx,(D.realizes π s x p).mpr real⟩
  intro l u p ord odd ints test
  have pass := D.passes π s unit (l := realGain l) (u := realGain u)
    (fun i ↦ Int.cast_le.mpr (ord i)) test
  rw [← show realGain (loSum π s l u) = loSum π s (realGain l) (realGain u) from
      funext (loSum_cast π s l u),
    ← show realGain (hiSum π s l u) = hiSum π s (realGain l) (realGain u) from
      funext (hiSum_cast π s l u)] at pass
  obtain ⟨y,hy,real⟩ := ok.lattice _ _ p (ordered π s unit ord) odd ints pass
  obtain ⟨x,hx,rfl⟩ := (signedIntervals π s l u unit ord y).mp hy
  refine ⟨x,hx,(D.realizes π s _ p).mpr ?_⟩
  rwa [← show realGain (totals π s x) = totals π s (realGain x) from funext (totals_cast π s x)]

private theorem presents {U : Matrix (Fin k) (Fin m) ℤ} (pres : D.Presents U univ) :
    (D.pull π s).Presents (signedCols (U.submatrix id π) s) univ := by
  intro x _
  have eq : realMatrix (signedCols (U.submatrix id π) s) *ᵥ x =
      realMatrix U *ᵥ totals π s x := funext fun i ↦ dot π s (U.row i) x
  rw [eq,pres _ (fun i hi ↦ (hi (mem_univ _)).elim)]
  exact exists_congr fun p ↦ (D.realizes π s x p).symm

end Atlas

private theorem pull_none {m k q : ℕ} {U : Matrix (Fin k) (Fin m) ℤ}
    (fit : Fits (views q none) U) (π : Fin n → Fin m) (s : Fin n → ℤ)
    (unit : ∀ i, |s i| = 1) : Fits (views q none) (signedCols (U.submatrix id π) s) := by
  obtain ⟨D,ok,pres,pack,_⟩ := view_of_fit fit
  exact ⟨_,_,D.pull π s,rfl,D.valid π s unit ok,D.presents π s pres,pack,by simp⟩

theorem copies :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ q, CopyClosed (views q none) := by
  intro q m k n U fit s unit π _
  exact pull_none fit π (s ∘ π) (fun i ↦ unit _)

theorem restriction :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ q, RestrictClosed (views q none) := by
  intro q m k U fit F
  have h := pull_none fit (F.orderEmbOfFin rfl) 1 (by simp)
  rwa [show signedCols (U.submatrix id (F.orderEmbOfFin rfl)) 1 = restrictCols F U by
    ext; simp [signedCols,restrictCols]] at h

theorem sign :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ q H, SignedClosed (views q (some H)) := by
  intro q H n k U fit s unit
  obtain ⟨D,ok,pres,pack,bound⟩ := view_of_fit fit
  refine ⟨_,_,D.pull id s,rfl,D.valid id s unit ok,D.presents id s pres,pack,?_⟩
  intro h eq x p _ box real
  refine bound h eq _ p (fun i hi ↦ (hi (mem_univ _)).elim) ?_ ((D.realizes id s x p).mp real)
  intro i
  have hs : |(s i : ℝ)| = 1 := by exact_mod_cast unit i
  simpa [totals,abs_mul,hs] using box i

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # From a bounded packing to conformal splitting

Apply the transfer on the unsigned union support, then use sign closure
of its target. For private wings, pinning a display reaches cap one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Gain GroupOptimization.DeltaModularIP.Shared.Flow
open Gain.Wiring.Orientation
open private regular from GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide

private theorem signedTU : SignedClosed TUFamily := by
  intro N h T fit s signs
  exact regular fit signs

theorem wings :
    open Matrix Module Function in
    open scoped Classical in
    ∀ q, Admits (WingFamily q) := by
  intro q
  exact ⟨wingCopies q,wingRestriction q,fun c ↦
    ⟨TUFamily,signedTU,pin_display wingPin q c,fun a d _ ↦ regularPart a d⟩⟩

theorem pinParts :
    open Matrix Module Function in
    open scoped Classical in
    ∀ (P Q : Gain.Family) c, RestrictClosed P → SignedClosed Q →
     Pass P Q c → Pinned P Q c := by
  rintro P Q c restrict sign ⟨K,transfer⟩
  refine ⟨K,?_⟩
  intro N h m T fit z hz f part A size
  let F := unionSupport f A
  obtain ⟨one,lim⟩ := union_restricted hz part A size
  obtain ⟨Z,small,remaining⟩ := transfer _ (restrict _ fit F) one lim
  let S := Z.image (F.orderEmbOfFin rfl)
  have keep : Fits Q (restrictCols (F \ S) T) := (fits_sdiff F Z).mp remaining
  refine ⟨S,card_image_le.trans small,?_⟩
  intro σ hs
  exact sign _ keep (σ ∘ (F \ S).orderEmbOfFin rfl) (fun i ↦ hs _)

theorem splitting :
    open Matrix Module Function in
    open scoped Classical in
    ∀ (P : Gain.Family), Admits P →
     ∀ a d : ℕ, 0 < d → ClassSplitting P a d := by
  intro P adm a d hd
  refine pinnedReduction P a d adm.copies ?_
  intro c
  obtain ⟨Q,sign,pass,flex⟩ := adm.transfer c
  exact ⟨Q,pinParts P Q c adm.restrict sign pass,flexLift Q a d hd (flex a d hd)⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain
