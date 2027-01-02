import TrimodularIP.SearchCode.Compose
import TrimodularIP.Toolkit.BoxCode
import TrimodularIP.Reduction.Rank

/-!
# Integer LP calls returning a vertex and nonnegative dual prices

The vertex condition in Paper II concerns rational kernel directions.
Pass to the reals on precisely the active submatrix, preserving rank.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.SearchLP

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {b : Vec ℤ m} {c : Vec ℤ n}
    {x : Vec ℚ n} {y : Vec ℚ m}

def bounded (A : Mat ℤ m n) := ∀ d, realMat A *ᵥ d ≤ 0 → d = 0

theorem full (h : bounded A) : Full A := by
  apply Matrix.mulVec_injective_iff.mp
  intro u v huv
  apply sub_eq_zero.mp
  apply h
  rw [mulVec_sub,huv,sub_self]

theorem vertex_real (h : GroupConstrainedIP.Vertex A (intVec ℚ b) x)
    (d : Point n) (hd : ∀ i, (realMat A *ᵥ liftQ x) i = (b i : ℝ) →
      (realMat A *ᵥ d) i = 0) : d = 0 := by
  let S := {i : Fin m // (overQ A *ᵥ x) i = intVec ℚ b i}
  let M := A.submatrix (fun i : S ↦ i.1) id
  have hi : Function.Injective (overQ M).mulVec := by
    intro u v e
    apply sub_eq_zero.mp
    apply h.2
    intro i hi
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun e (⟨i,hi⟩ : S)
  have hr : Full M := (Distance.integer_independent ℚ M).mp (mulVec_injective_iff.mp hi)
  apply mulVec_injective_iff.mpr hr
  rw [mulVec_zero]
  ext i
  apply hd i.1
  change (realMat A *ᵥ LP.toReal x) i.val = _
  rw [LP.cast_mul]
  exact congrArg (fun q : ℚ ↦ (q : ℝ)) i.2 |>.trans (Rat.cast_intCast _)

structure Optimal (A : Mat ℤ m n) (b : Vec ℤ m) (c : Vec ℤ n)
    (x : Vec ℚ n) (y : Vec ℚ m) : Prop where
  feasible : realMat A *ᵥ liftQ x ≤ realVec b
  nonneg : 0 ≤ liftQ y
  dual : (realMat A)ᵀ *ᵥ liftQ y = realVec c
  value : realVec c ⬝ᵥ liftQ x = realVec b ⬝ᵥ liftQ y
  vertex : ∀ d, realMat A *ᵥ (liftQ x + d) ≤ realVec b →
    realMat A *ᵥ (liftQ x - d) ≤ realVec b → d = 0

theorem Optimal.max (h : Optimal A b c x y) (z : Point n) (hz : realMat A *ᵥ z ≤ realVec b) :
    realVec c ⬝ᵥ z ≤ realVec c ⬝ᵥ liftQ x := by
  rw [h.value,← h.dual,mulVec_transpose,← dotProduct_mulVec,dotProduct_comm (realVec b)]
  exact dotProduct_le_dotProduct_of_nonneg_left hz h.nonneg

theorem Optimal.slack (h : Optimal A b c x y) (z : Point n) :
    liftQ y ⬝ᵥ (realVec b - realMat A *ᵥ z) = realVec c ⬝ᵥ liftQ x - realVec c ⬝ᵥ z := by
  rw [dotProduct_sub,dotProduct_mulVec,← mulVec_transpose,h.dual,h.value,dotProduct_comm (realVec b)]

theorem Optimal.complement (h : Optimal A b c x y) (i : Fin m) :
    liftQ y i * (realVec b i - (realMat A *ᵥ liftQ x) i) = 0 := by
  have hs := h.slack (liftQ x)
  rw [sub_self,dotProduct] at hs
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (show 0 ≤ liftQ y i from h.nonneg i)
      (show 0 ≤ (realVec b - realMat A *ᵥ liftQ x) i from sub_nonneg.mpr (h.feasible i)))).mp hs i
    (Finset.mem_univ i)

theorem optimal (ha : bounded A) (hx : overQ A *ᵥ x ≤ intVec ℚ b)
    (hy : 0 ≤ y) (he : (overQ A)ᵀ *ᵥ y = intVec ℚ c)
    (hv : intVec ℚ c ⬝ᵥ x = intVec ℚ b ⬝ᵥ y)
    (hr : (overQ A).rank = n → GroupConstrainedIP.Vertex A (intVec ℚ b) x) :
    Optimal A b c x y := by
  constructor
  · have h := LP.real_feasible (A := A) hx
    rw [LP.cast_int] at h
    exact h
  · exact fun i ↦ Rat.cast_nonneg.mpr (hy i)
  · change realMat Aᵀ *ᵥ LP.toReal y = _
    rw [LP.cast_mul]
    exact (congrArg LP.toReal he).trans (LP.cast_int c)
  · rw [← LP.cast_int c,← LP.cast_int b]
    exact (LP.cast_dot _ x).trans ((congrArg Rat.cast hv).trans (LP.cast_dot _ y).symm)
  · intro d a b'
    apply vertex_real (hr (Short.rank_of_full (full ha)))
    intro i hi
    rw [mulVec_add] at a
    rw [mulVec_sub] at b'
    have ha := a i
    have hb := b' i
    rw [Pi.add_apply] at ha
    rw [Pi.sub_apply] at hb
    change (realMat A *ᵥ liftQ x) i = realVec b i at hi
    linarith

def exec (A : Mat ℤ m n) (b : Vec ℤ m) (c : Vec ℤ n) :=
  result Toolkit.engine A (Toolkit.integralCost b) (Toolkit.integralCost c)

def Solved (A : Mat ℤ m n) (b : Vec ℤ m) (c : Vec ℤ n) (v : Value) :=
  (∃ y : Fractions m, v = .pair (.pair (.bit false) (.bit false)) (.fractions y) ∧
    ∀ x, ¬realMat A *ᵥ x ≤ realVec b) ∨
  ∃ (x : Fractions n) (y : Fractions m),
    v = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions x) (.fractions y)) ∧
    Optimal A b c x.val y.val

theorem solved (ha : bounded A) (b : Vec ℤ m) (c : Vec ℤ n) : Solved A b c (exec A b c) := by
  have reply := correct Toolkit.certified.1 A (Toolkit.integralCost b) (Toolkit.integralCost c)
  rw [Toolkit.integral_value,Toolkit.integral_value] at reply
  rcases reply with ⟨v,he,hn,hd,hb⟩ | ⟨x,d,_,_,hd,hc⟩ | ⟨x,y,ho,hx,hy,he,hv,hr⟩
  · refine .inl ⟨v,he,fun z hz ↦ ?_⟩
    apply LP.farkas (A := A) hn hd hb (z := z)
    rwa [LP.cast_int]
  · have h := ha _ (LP.real_direction (A := A) hd)
    have e : d.val = 0 := by
      ext i
      exact Rat.cast_eq_zero.mp (show (d.val i : ℝ) = 0 from congrFun h i)
    rw [e,dotProduct_zero] at hc
    exact (lt_irrefl _ hc).elim
  exact .inr ⟨x,y,ho,optimal ha hx hy he hv hr⟩

theorem execCode {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Mat ℤ (m i) (n i)} {b : ∀ i, Vec ℤ (m i)} {c : ∀ i, Vec ℤ (n i)}
    (ha : SP E (fun i ↦ .integerMatrix (A i))) (hb : SP E (fun i ↦ .integerVector (b i)))
    (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ exec (A i) (b i) (c i)) :=
  resultProgram Toolkit.certified.2 ha (Toolkit.integralProgram hb) (Toolkit.integralProgram hc)

end GroupOptimization.TrimodularIP.SearchLP
