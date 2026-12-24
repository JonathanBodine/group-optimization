import TrimodularIP.Positive.Padded

/-!
# Moving the origin in the physical lattice

The tight lattice consists of directions whose image under T is integral.
Equality of physical readings at v gives an integral difference form on
that lattice. A loose row detects the target lattice.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable [Fintype ι] [Fintype κ] {p : ℤ}

def LatticeStep (w : ι → ℝ) : Prop := ∃ q, realVec q = w

structure Chart (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (v : Fin n → ℝ) (p : ℤ) : Prop where
  prime : p = 2 ∨ p = 3
  feasible : InQ3 D F v
  unit : UnitSpace (T D F v).range
  injective : Injective (T D F v)
  grid : ∀ i, ∃ a : ℤ, (p:ℝ) * read D F v i = a
  steps : ∀ d, LatticeStep (T D F v d) → ∀ i,
    ∃ a : ℤ, (p:ℝ) * (stacked D F *ᵥ d) i = a
  diff : ∀ d, LatticeStep (T D F v d) → ∀ i j, read D F v i = read D F v j →
    ∃ a : ℤ, (stacked D F *ᵥ d) i - (stacked D F *ᵥ d) j = a
  bound : ∀ q, Circuit (T D F v).range q → ∀ d, T D F v d = realVec q →
    ∀ i, |(stacked D F *ᵥ d) i| ≤ 3/(p:ℝ)
  test : ∀ d, LatticeStep (T D F v d) → ∀ i,
    0 < read D F v i → read D F v i < 1 → (∃ a : ℤ, read D F (v+d) i = a) →
    ∃ u, realVec u = v+d ∧ TargetResidue γ u

namespace Physical

variable {X : UnitBox (ι ⊕ κ) n} {B A : Matrix (Fin n) (Fin n) ℤ}
  {r u : Fin n → ℤ} {x : Fin n → ℝ}
  {M : Matrix (X.Tight x) (Fin n) ℤ}
  (g : Physical D F γ X B r) (he : realVec r + realMat B *ᵥ x = v)
  (hf : X.Frame x A M u p)
include g he hf

omit [Fintype ι] [Fintype κ] in
theorem realize (d : Fin n → ℝ) (hd : LatticeStep (T D F v d)) :
    ∃ z : Fin n → ℤ, d = realMat B *ᵥ ((realMat A)⁻¹ *ᵥ realVec z) ∧
      realVec (Pad.matrix M *ᵥ z) = T D F v d := by
  let y := (realMat B)⁻¹ *ᵥ d
  have hd' : realMat B *ᵥ y = d := by
    unfold y; rw [mulVec_mulVec,mul_nonsing_inv _ g.unit,one_mulVec]
  have e := g.transport he hf y
  rw [hd'] at e
  obtain ⟨q,hq⟩ := hd
  have hi := Pad.identity hf.identity
  choose I hI using hi
  have hz : realVec (q ∘ I) = realMat A *ᵥ y := by
    ext j
    exact (congrFun (hq.trans e) (I j)).trans (hI j _)
  refine ⟨q ∘ I,?_,?_⟩
  · rw [hz,mulVec_mulVec y,nonsing_inv_mul _ (det_isUnit hf.nonsing),one_mulVec,hd']
  rw [realVec_mulVec,hz,e]

omit [Fintype ι] [Fintype κ] in
theorem same_range : (T D F v).range = columns (Pad.matrix M) := by
  ext w
  constructor
  · rintro ⟨d,rfl⟩
    refine ⟨realMat A *ᵥ ((realMat B)⁻¹ *ᵥ d),?_⟩
    rw [mulVecLin_apply,← g.transport he hf,mulVec_mulVec,mul_nonsing_inv _ g.unit,one_mulVec]
  rintro ⟨d,rfl⟩
  refine ⟨realMat B *ᵥ ((realMat A)⁻¹ *ᵥ d),?_⟩
  rw [g.transport he hf,mulVec_mulVec d, mul_nonsing_inv _ (det_isUnit hf.nonsing),
    one_mulVec]
  rfl

theorem chart (hv : InQ3 D F v) (hn : ¬IntegralPoint x) : Chart D F γ v p := by
  have hm := g.same_range he hf
  have hread (i) : read D F v i = X.slack x i := by rw [g.slack,he]
  have slope (y) : stacked D F *ᵥ (realMat B *ᵥ y) = realMat X.Q *ᵥ y := by
    rw [mulVec_mulVec,g.slopes]
  refine ⟨hf.prime,hv,by rw [hm];exact UnitSpace.of_columns (Pad.tu hf.tu),?_,?_,?_,?_,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    obtain ⟨z,hz,hz'⟩ := g.realize he hf d ⟨0,by simp [hd]⟩
    have he' : Pad.matrix M *ᵥ z = 0 := realVec_eq_zero.mp (hz'.trans hd)
    have hz0 : z = 0 := (Pad.identity hf.identity).int_injective (he'.trans (mulVec_zero _).symm)
    simp [hz,hz0]
  · intro i
    obtain ⟨w,hw⟩ := hf.denominator.2.1
    refine ⟨p * X.a i + (X.Q *ᵥ w) i,?_⟩
    rw [hread, UnitBox.slack,mul_add,Int.cast_add,Int.cast_mul]
    change _ = _ + realVec (X.Q *ᵥ w) i
    rw [realVec_mulVec,hw,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  · intro d hd i
    obtain ⟨z,rfl,_⟩ := g.realize he hf d hd
    obtain ⟨C,_,hC⟩ := scaledInverse hf.nonsing hf.det
    refine ⟨(X.Q *ᵥ (C *ᵥ z)) i,?_⟩
    change _ = realVec (X.Q *ᵥ (C *ᵥ z)) i
    rw [slope,realVec_mulVec,realVec_mulVec,hC,smul_mulVec,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  · intro d hd i j h
    obtain ⟨z,rfl,_⟩ := g.realize he hf d hd
    rw [hread,hread,UnitBox.slack,UnitBox.slack] at h
    let a := X.Q i - X.Q j
    have ha : realVec a = realMat X.Q i - realMat X.Q j := by ext; simp [a,realMat]
    have hv' : realVec a ⬝ᵥ x = ((X.a j - X.a i : ℤ):ℝ) := by
      rw [ha,sub_dotProduct,Int.cast_sub]
      change (realMat X.Q *ᵥ x) i - (realMat X.Q *ᵥ x) j = _
      linarith
    obtain ⟨w,hw⟩ := tight_row_integral hf.prime hf.det hn hf.origin a _ hv'
    refine ⟨w ⬝ᵥ z,?_⟩
    rw [slope,cast_dot_chart,hw,← dotProduct_mulVec,ha,sub_dotProduct]
    rfl
  · intro q hq d hd i
    obtain ⟨z,hz,hz'⟩ := g.realize he hf d ⟨q,hd.symm⟩
    have e : Pad.matrix M *ᵥ z = q := realVec_injective (hz'.trans hd)
    rw [← e,hm] at hq
    have hp : (0:ℝ) < p := by exact_mod_cast hf.denominator.1
    have hb : FullMinorBound (stacked M (realMat X.Q * (realMat A)⁻¹)) (3/(p:ℝ)) :=
      fun I ↦ hf.mixed (SignedRows.refl _) n I id
    rw [hz,slope,mulVec_mulVec]
    exact signed_circuit_row (Pad.identity hf.identity) (Pad.tu hf.tu)
      (Pad.bound (by positivity) hb) hq i
  · intro d hd i hl hu hi
    obtain ⟨z,hz,_⟩ := g.realize he hf d hd
    rw [hread] at hl hu
    let k : X.Loose x := ⟨i,hl,hu⟩
    obtain ⟨H,hH,ht,_⟩ := hf.looseTest k 1 abs_one
    let y := x + (realMat A)⁻¹ *ᵥ realVec z
    have hy : realVec r + realMat B *ᵥ y = v + d := by
      unfold y
      rw [mulVec_add,← add_assoc,he,hz]
    apply g.target hy
    apply (ht.test z).mpr
    obtain ⟨b,hb⟩ := hi
    rw [← hy,← g.slack,UnitBox.slack] at hb
    have eh : realVec H ⬝ᵥ realVec (u+z) = (p:ℝ) * (realMat X.Q *ᵥ y) i := by
      rw [hH,Int.cast_one,mul_one,smul_dotProduct,smul_eq_mul]
      have h' : (realMat A)⁻¹ *ᵥ realVec (u+z) = y := by
        rw [realVecAdd,← hf.origin,mulVec_add,mulVec_mulVec,
          nonsing_inv_mul _ (det_isUnit hf.nonsing),one_mulVec]
      rw [← h',mulVec_mulVec]
      rfl
    have e : H ⬝ᵥ (u+z) = p * (b-X.a i) := by
      apply Int.cast_injective (α := ℝ)
      rw [cast_dot_chart,eh,Int.cast_mul,Int.cast_sub]
      congr 1
      linarith
    rw [Int.modEq_iff_dvd]
    rw [dotProduct_add] at e
    exact ⟨-(b-X.a i),by linarith⟩

end Physical

theorem chart_exists (hM : MassRows D F γ) (hv : Vertex D F v)
    (hn : ¬∃ u, realVec u = v ∧ TargetResidue γ u) :
    ∃ p, Chart D F γ v p := by
  obtain ⟨X,B,r,g⟩ := physical_exists hM
  obtain ⟨x,hx,he⟩ := g.vertex hv
  have hn' : ¬ IntegralPoint x := fun h ↦ hn (g.target he h)
  obtain ⟨b,hb⟩ := hx.basis_exists
  obtain ⟨M,u,p,hf⟩ := UnitBox.frame_of_basis (g.minor hM) hn' hb
  exact ⟨p,g.chart he hf hv.1 hn'⟩

end GroupOptimization.TrimodularIP.Positive
