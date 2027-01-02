import TrimodularIP.RepresentativeCode.Kernel

/-! # Proposition 4.1 on arbitrary rational signed decompositions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates Program Function

structure SplitInput extends Instance where
  y : Fractions n
  z : Fractions n
  a : Fractions n
  b : Fractions n
  W : ℝ
  split : SignedSplit (null T) (realVec h) (LP.toReal x.val) (LP.toReal y.val)
    (LP.toReal z.val) (LP.toReal a.val) (LP.toReal b.val)
  cover : Covers (null T) p h (LP.toReal b.val) 30
  budget : exteriorCost (LP.toReal b.val) (LP.toReal x.val)
    (LP.toReal y.val) (LP.toReal z.val) ≤ 30 * W

namespace SplitInput
variable (I : SplitInput)

def scale := (factor I.x : ℝ)

theorem pos : 0 < I.scale := by unfold scale;exact_mod_cast positive I.x

theorem eq : realVec (clearVec I.x) = I.scale • LP.toReal I.x.val := Toolkit.clear_real I.x

theorem nonneg : 0 ≤ I.W := by
  have hn : 0 ≤ LP.toReal I.x.val := by rw [← LP.real_zero,LP.cast_le];exact I.nn
  have he : 0 ≤ exteriorCost (LP.toReal I.b.val) (LP.toReal I.x.val)
      (LP.toReal I.y.val) (LP.toReal I.z.val) :=
    sum_nonneg fun i _ ↦ by split <;> first | exact mul_nonneg (I.split.b_nonneg i) (hn i) | exact le_rfl
  linarith [I.budget]

theorem scaled : SignedSplit (columns I.C) (realVec I.h) (realVec (clearVec I.x))
    (I.scale • LP.toReal I.y.val) (I.scale • LP.toReal I.z.val)
    (LP.toReal I.a.val) (LP.toReal I.b.val) := by
  rw [I.space,I.eq]
  have s := I.split
  refine ⟨(null I.T).smul_mem _ s.y_mem,(null I.T).smul_mem _ s.z_mem,
    smul_nonneg I.pos.le s.y_nonneg,smul_nonneg I.pos.le s.z_nonneg,?_,
    s.b_nonneg,s.dominates,s.represents,?_,?_⟩
  · rw [← smul_add]
    exact smul_le_smul_of_nonneg_left s.le I.pos.le
  · intro i hi
    exact s.pos i (right_ne_zero_of_mul hi)
  intro i hi
  exact s.neg i (right_ne_zero_of_mul hi)

theorem scaled_budget :
    exteriorCost (LP.toReal I.b.val) (realVec (clearVec I.x))
      (I.scale • LP.toReal I.y.val) (I.scale • LP.toReal I.z.val) ≤ 30 * (I.scale * I.W) := by
  rw [I.eq,mul_left_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left I.budget I.pos.le)
  rw [exteriorCost,exteriorCost,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_eq_zero,I.pos.ne',false_or,mul_ite,mul_zero]
  rw [mul_left_comm (LP.toReal I.b.val i)]

abbrev data : SplitData where
  n := I.n
  m := (Resign.project (overQ I.T)).rank
  p := I.p
  C := I.C
  h := I.h
  x := clearVec I.x
  y := I.scale • LP.toReal I.y.val
  z := I.scale • LP.toReal I.z.val
  a := LP.toReal I.a.val
  b := I.b.val
  W := I.scale * I.W
  tu := I.tuC
  modulus := I.modulus
  bound := I.column_bound
  member := by rw [I.eq];exact (columns I.C).smul_mem _ I.in_space
  nn := by
    have h : 0 ≤ realVec (clearVec I.x) := by
      rw [I.eq]
      exact smul_nonneg I.pos.le (by rw [← LP.real_zero,LP.cast_le];exact I.nn)
    exact fun i ↦ by simpa using h i
  split := I.scaled
  cover := by rw [I.space];exact I.cover
  budget := I.scaled_budget

theorem D_eq : I.data.D =
    (support (LP.toReal I.y.val) ∪ support (LP.toReal I.z.val)).toFinset := by
  ext j
  simp [SplitData.D,data,I.pos.ne']

theorem unscale {g : Vec ℤ I.n} (hg : I.data.Result g) :
    I.Returns I.W (.integerVector g) := by
  refine ⟨g,rfl,?_,?_⟩
  · rw [← I.space]
    exact hg.1
  have h : (fun i ↦ |realVec g i|) ⬝ᵥ realVec (clearVec I.x) ≤ 1170 * (I.scale * I.W) := hg.2
  rw [I.eq,dotProduct_smul,smul_eq_mul,mul_left_comm (1170:ℝ)] at h
  exact le_of_mul_le_mul_left h I.pos

def aux := Value.pair (.fractions I.y) (.pair (.fractions I.z)
  (.pair (.fractions I.a) (.fractions I.b)))

theorem program {Ω : Type} {E : Env Ω} {R : Ω → SplitInput}
    (h : SP E (fun i ↦ (R i).input (R i).aux)) :
    ∃ y, SP E y ∧ ∀ i, (R i).Returns (R i).W (y i) := by
  obtain ⟨ha,hn⟩ := Instance.basisCode h
  have a := h.snd.snd.snd.snd
  obtain ⟨hp,hm⟩ := SignedLP.signsCode a.snd.snd.fst.fractionValues
  have hd := SignedLP.unionCode a.fst.fractionValues a.snd.fst.fractionValues
  have H : SplitAvailable E (fun i ↦ (R i).data) :=
    ⟨hn,h.snd.fst,ha,h.snd.snd.fst,clearProgram h.snd.snd.snd.fst,
      a.snd.snd.snd.fractionValues,hp,hm,hd.congr fun i ↦ congrArg Value.mask (R i).D_eq.symm⟩
  obtain ⟨g,hg,he⟩ := splitCode H
  exact ⟨_,hg,fun i ↦ (R i).unscale (he i)⟩

theorem words : Time (Instance.size ∘ toInstance) (fun i ↦ i.aux.words) := by
  have w := @Instance.fractionWords SplitInput toInstance
  exact ((w y).add (((w z).add (((w a).add (w b)).add (.const 1))).add (.const 1))).add (.const 1)

end SplitInput

theorem timedRepresentativeFromSplit :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (p : ℕ) (h : Vec ℤ n)
      (x y z a b : Fractions n) (W : ℝ),
      T.IsTotallyUnimodular → (p = 2 ∨ p = 3) →
      (∀ v, Circuits.Circuit (null T) v → |h ⬝ᵥ v| ≤ 3) →
      LP.toReal x.val ∈ null T → 0 ≤ x.val →
      SignedSplit (null T) (realVec h) (LP.toReal x.val) (LP.toReal y.val) (LP.toReal z.val)
        (LP.toReal a.val) (LP.toReal b.val) →
      Covers (null T) p h (LP.toReal b.val) 30 →
      exteriorCost (LP.toReal b.val) (LP.toReal x.val)
        (LP.toReal y.val) (LP.toReal z.val) ≤ 30 * W →
      Runs q d e (m+n) (.pair (.integerMatrix T) (.pair (.idx p) (.pair (.integerVector h)
        (.pair (.fractions x) (.pair (.fractions y) (.pair (.fractions z)
          (.pair (.fractions a) (.fractions b))))))))
        (fun out ↦ ∃ g : Vec ℤ n, out = .integerVector g ∧
          (∀ v, realVec v ∈ null T → g ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
          cost (realVec g) (LP.toReal x.val) ≤ 1170 * W) := by
  obtain ⟨q,d,e,run⟩ := Instance.finish (R := SplitInput.toInstance)
    (aux := SplitInput.aux) SplitInput.words SplitInput.nonneg
    (fun π _ h ↦ SplitInput.program (R := π) h)
  refine ⟨q,d,e,?_⟩
  intro m n T p h x y z a b W ht hp hb hm hn hs hc hw
  exact run ⟨⟨m,n,T,p,h,x,ht,hp,hb,hm,hn⟩,y,z,a,b,W,hs,hc,hw⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
