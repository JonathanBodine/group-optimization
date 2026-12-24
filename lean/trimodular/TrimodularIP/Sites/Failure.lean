import TrimodularIP.Sites.TangentRay

/-! # Full-support tangent ray of a minimal failure -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

structure Failure (h : LocalData D F γ I) (p l : ι) (U : Finset ι) : Prop where
  leaves : Leaves I p l U
  miss : ¬ Covered h (anchors p l U)
  proper : ∀ R, R ⊂ U → Covered h (anchors p l R)

def spread (p l : ι) (U : Finset ι) (a c : ℝ) :=
  a • Pi.single p (1:ℝ) + c • Pi.single l (1:ℝ) + bit U

theorem spread_dot (u : ι → ℝ) (p l : ι) (U : Finset ι) (a c : ℝ) :
    u ⬝ᵥ spread p l U a c = a * u p + c * u l + ∑ i ∈ U, u i := by
  simp [spread,dotProduct_add,dotProduct_smul,bit_dot]

omit [Fintype ι] in
theorem spread_sum (hp : p ∈ I) (hl : l ∈ I) (hs : S ⊆ I) (a c : ℝ) :
    ∑ i ∈ I, spread p l S a c i = a+c+S.card := by
  simp [spread,Pi.single_apply,bit,mul_ite,sum_add_distrib,hp,hl,inter_eq_right.mpr hs]

theorem extract_support (L : Leaves I p l U)
    (hc : Chart D F γ v 3) (he : Over D I v (Positive.pair p l))
    (hr : TangentRay D F v y) {k : ℝ}
    (hz : ∀ i ∈ I, Positive.pair p l i = 0 → movement p l U k i = 0 →
      (realMat D *ᵥ y) i = 0) :
    ∃ R ⊆ U, ∃ a c : ℝ, |a| ≤ 1 ∧ |c| ≤ 1 ∧ Over D I y (spread p l R a c) := by
  let R := U.filter fun i ↦ (realMat D *ᵥ y) i = 1
  have hsub : R ⊆ U := filter_subset _ _
  have hp : p ∉ R := fun e ↦ L.left (hsub e)
  have hl : l ∉ R := fun e ↦ L.right (hsub e)
  refine ⟨R,hsub,(realMat D *ᵥ y) p,if p = l then 0 else (realMat D *ᵥ y) l,
    hr.bound hc _,?_,?_⟩
  · split
    · norm_num
    exact hr.bound hc _
  intro i hi
  by_cases h1 : i = p
  · subst i
    by_cases hpl : p = l <;> simp [spread,bit,hp,hl,hpl]
  by_cases h2 : i = l
  · subst i
    simp [spread,bit,hl,h1,Ne.symm h1]
  rw [spread,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.single_eq_of_ne h1,Pi.single_eq_of_ne h2,smul_zero,smul_zero,zero_add,zero_add]
  have hi0 := point_at p l h1 h2
  have hy : (realMat D *ᵥ v) i = 0 := (he i hi).trans hi0
  by_cases hu : i ∈ U
  · rcases hr.binary hc hy with e|e <;> simp [bit,R,e,hu]
  · have e := hz i hi hi0 (by rw [movement_leaf _ h1 h2];simp [bit,hu])
    simp [bit,R,e]

structure Boundary (h : LocalData D F γ I) (p l : ι) (U : Finset ι)
    (v y : Fin n → ℝ) (b c : ℝ) : Prop where
  chart : Chart D F γ v 3
  vertex : Over D I v (Positive.pair p l)
  tangent : TangentRay D F v y
  sites : Over D I y (spread p l U b c)
  left : |b| ≤ 1
  right : |c| ≤ 1
  height : 2 ≤ wt D I y

variable {b c : ℝ}

theorem Boundary.cover (B : Boundary h p l U v y b c) (hq : Cancellation D F I q)
    (hb : beta q = 1) (hp : normal h q p = 1) (hl : normal h q l = 1) :
    b + c + ∑ i ∈ U, normal h q i ≤ 0 := by
  have he : normal h q ⬝ᵥ Positive.pair p l = beta q := by
    rw [dot_point,hp,hl,hb];norm_num
  have ha := B.tangent.admitted h B.chart B.vertex q hq he
  rw [over_dot h B.sites,spread_dot,hp,hl,mul_one,mul_one] at ha
  exact ha

theorem Boundary.total (B : Boundary h p l U v y b c) (A : Anchors h p l) (hs : U ⊆ I) :
    wt D I y = b+c+U.card :=
  (over_wt B.sites).trans (spread_sum A.left A.right hs _ _)

theorem Boundary.uncovered (B : Boundary h p l U v y b c) (A : Anchors h p l)
    (hs : U ⊆ I) : ¬ Covered h (anchors p l U) := by
  intro hu
  obtain ⟨_,q,hq,hb,he⟩ := (covered_def _ _).mp hu
  have hz := B.cover hq hb (he p (by simp [anchors])) (he l (by simp [anchors]))
  rw [sum_congr rfl (fun i hi ↦ he i (by simp [anchors,hi])),sum_const,nsmul_eq_mul,mul_one] at hz
  linarith [B.total A hs,B.height]

theorem Anchors.vertex (A : Anchors h p l) (hex : Excludes D F γ) :
    ∃ v, Vertex D F v ∧ Over D I v (Positive.pair p l) ∧ wt D I v = 1 ∧ Chart D F γ v 3 := by
  obtain ⟨v,hv,he⟩ := project_vertex h A.feasible (A.projected hex)
  have hw := (over_wt he).trans (weight_point A.left A.right)
  exact ⟨v,hv,he,hw,anchor_chart h hv hw⟩

theorem Failure.boundary (H : Failure h p l U) (A : Anchors h p l) (hex : Excludes D F γ)
    {k : ℝ} (hk : k = U.card ∨ (k = 0 ∧ Misses h p U)) :
    ∃ v y b c, Boundary h p l U v y b c ∧
      ∀ q, Cancellation D F I q → normal h q ⬝ᵥ Positive.pair p l = beta q →
        normal h q ⬝ᵥ movement p l U k = 0 → normal h q ⬝ᵥ spread p l U b c = 0 := by
  obtain ⟨v,hv,he,hw,hc⟩ := A.vertex hex
  have hu := movement_admitted A H.leaves.sub H.miss hk
  have hp := movement_sum A H.leaves.sub k
  obtain ⟨y,hr,hy,hz,hq⟩ := positive_summand h hc he hu (by rw [hp];norm_num)
  obtain ⟨R,hs,b,c,hb,hl,hd⟩ := extract_support H.leaves hc he hr hz
  have B : Boundary h p l R v y b c :=
    ⟨hc,he,hr,hd,hb,hl,hr.weight_lower h hex hc hw hy⟩
  have eq : R = U := Subset.antisymm hs (by
    by_contra hn
    exact B.uncovered A (hs.trans H.leaves.sub) (H.proper R ⟨hs,hn⟩))
  subst R
  exact ⟨v,y,b,c,B,fun q hq' he hz ↦ (over_dot h hd q).symm.trans (hq q hq' he hz)⟩

end Projection
end GroupOptimization.TrimodularIP.Sites
