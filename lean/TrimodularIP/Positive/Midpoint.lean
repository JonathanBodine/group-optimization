import TrimodularIP.Positive.ChangeBasis
import TrimodularIP.Sites.Tangent

/-! # Doubling the midpoint fibers in §10, Step 4

The prescribed site vector is the average of two pair indicators.
Their integral sections both have target residue, so subtracting the
two sections leaves integral bounds on the doubled free coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {I : Finset ι} {S : Set ι} {p j k : ι} {v d : Fin n → ℝ} {a : ι → ℝ}

open Sites.Projection in
theorem Corner.zero_of_tight (hc : Corner D F S I a v)
    (hd : d ∈ kernel D I)
    (hz : ∀ i, (rows D F *ᵥ v) i = rhs i → (rows D F *ᵥ d) i = 0) : d = 0 := by
  obtain ⟨t,ht,hs⟩ := short (Set.finite_univ : (Set.univ : Set (Index ι κ)).Finite)
    (fun i ↦ rhs i - (rows D F *ᵥ v) i) (fun i ↦ |(rows D F *ᵥ d) i|)
    (fun i _ ↦ sub_nonneg.mpr ((slab_iff D F v).mp hc.1.slab i))
    (fun i _ hi ↦ by rw [hz i (sub_eq_zero.mp hi).symm,abs_zero])
  have hb (i) := hs i (Set.mem_univ _)
  have hp : InQ3 D F (v + t • d) := by
    apply (slab_iff ..).mpr
    intro i
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [(mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans (hb i)]
  have hm : InQ3 D F (v - t • d) := by
    apply (slab_iff ..).mpr
    intro i
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [(mul_le_mul_of_nonneg_left (neg_le_abs _) ht.le).trans (hb i)]
  obtain ⟨op,om⟩ := segment_on hc.1.onFace hp hm
  have he : t • d = 0 := by
    refine hc.2 _ ⟨op,hp,?_⟩ ⟨om,hm,?_⟩ <;> intro i hi <;>
      simp [mulVec_add,mulVec_sub,mulVec_smul,mem_kernel.mp hd i hi,hc.1.readings i hi]
  exact (smul_eq_zero.mp he).resolve_left ht.ne'

namespace Midpoint
open Sites.Projection

omit [Fintype κ] in
theorem section_pair (h : LocalData D F γ I) (hp : p ∈ I) (hj : j ∈ I) (hne : p ≠ j) :
    ∃ r : Fin n → ℤ, TargetResidue γ r ∧
      ∀ i ∈ I, (realMat D *ᵥ realVec r) i = single p i + single j i := by
  obtain ⟨r,hr,he⟩ := section_exists h (insert_subset hp (singleton_subset_iff.mpr hj))
  refine ⟨r,?_,fun i hi ↦ ?_⟩
  · have hw := h.character r
    rw [he] at hw
    simp [hne] at hw
    unfold TargetResidue
    omega
  rw [hr i hi]
  by_cases e : i = p
  · simp [bit,single,e,hne]
  simp [bit,single,e]

theorem doubled (h : LocalData D F γ I) (hc : Corner D F S I (midpointAt p j k) v)
    (hp : p ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hpj : p ≠ j) (hpk : p ≠ k) :
    ∃ r : ι → ℤ, ∀ i, 2 * (realMat D *ᵥ v) i = (r i : ℝ) := by
  obtain ⟨r,hr,er⟩ := section_pair h hp hj hpj
  obtain ⟨s,hs,es⟩ := section_pair h hp hk hpk
  let x := (2:ℝ) • v - realVec r - realVec s
  have hx : x ∈ kernel D I := by
    apply mem_kernel.mpr
    intro i hi
    simp only [x,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      er i hi,es i hi,hc.1.readings i hi,midpointAt]
    ring
  let A := rows D F
  obtain ⟨z,⟨u,hu,he⟩,hz,_⟩ := (free_unit h).round
    (show A *ᵥ x ∈ freeSpace D F I from ⟨_,hx,rfl⟩) 0
  change A *ᵥ u = realVec z at he
  have eq : u = x := by
    apply sub_eq_zero.mp
    apply hc.zero_of_tight ((kernel D I).sub_mem hu hx)
    intro i hi
    obtain ⟨a,ha⟩ := integral_slack h hr i
    obtain ⟨b,hb⟩ := integral_slack h hs i
    have hx' : (A *ᵥ x) i = ((a+b:ℤ):ℝ) := by
      simp only [A,x,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        Int.cast_add]
      linarith
    have hz' := hz i
    rw [hx',Int.floor_intCast,Int.ceil_intCast] at hz'
    change (A *ᵥ (u - x)) i = 0
    rw [mulVec_sub,Pi.sub_apply,he,realVec_apply,hx',le_antisymm hz'.2 hz'.1,sub_self]
  rw [eq] at he
  refine ⟨fun i ↦ z (.inl i,true) + (D *ᵥ r) i + (D *ᵥ s) i,fun i ↦ ?_⟩
  have he' : (realMat D *ᵥ x) i = (z (.inl i,true) : ℝ) := congrFun he (.inl i,true)
  simp only [x,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ← realVec_mulVec,realVec_apply] at he'
  push_cast
  linarith

end Midpoint
variable {j₀ : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {ℓ : ι → ℝ} {b : ℝ}

/-- Full-face version of the doubled position assertion in §10. The
two pairs sharing p must be distinct-site pairs. The argument even
allows the two half-weight sites to coincide. -/
theorem Corner.midpoint_integral (h : Local D F γ j₀ S I)
    (hc : Corner D F S I (midpointAt p j k) v)
    (hp : p ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hpj : p ≠ j) (hpk : p ≠ k) :
    ∃ r : ι → ℤ, ∀ i, 2 * (realMat D *ᵥ v) i = (r i : ℝ) := by
  obtain ⟨s,P,u,c⟩ := h.restriction ⟨p,hp⟩
  let x := fun i ↦ (realMat D *ᵥ v) (u i)
  have hx : realMat P *ᵥ x = v := c.chart.inverse _ hc.1.onFace
  have lift (z : Fin s → ℝ)
      (hz : Fiber (D * P) (F * realMat P) Set.univ I (midpointAt p j k) z) :
      Fiber D F S I (midpointAt p j k) (realMat P *ᵥ z) :=
    ⟨c.chart.supported z,(restrict_slab ..).mp hz.slab,by
      rw [← restrict_eval]; exact hz.readings⟩
  have hv : Corner (D * P) (F * realMat P) Set.univ I (midpointAt p j k) x := by
    refine ⟨⟨Set.subset_univ _,?_,?_⟩,?_⟩
    · rw [restrict_slab,hx]
      exact hc.1.slab
    · rw [restrict_eval,hx]
      exact hc.1.readings
    intro y hy hz
    have e := lift _ hy
    have f := lift _ hz
    rw [mulVec_add,hx] at e
    rw [mulVec_sub,hx] at f
    exact c.chart.injective ((hc.2 _ e f).trans (mulVec_zero _).symm)
  obtain ⟨r,hr⟩ := Midpoint.doubled c.data hv hp hj hk hpj hpk
  rw [restrict_eval,hx] at hr
  exact ⟨r,hr⟩

omit [Fintype ι] [Fintype κ] in
theorem Fiber.cheapest_corner (hm : MassRows D F γ) (hv : Fiber D F S I a v)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ x, Corner D F S I a x ∧ ∀ y, Fiber D F S I a y → L x ≤ L y := by
  obtain ⟨y,hy,hmin⟩ := (fiber_compact hm S I a).exists_isMinOn ⟨v,hv⟩
    (L.continuous_of_finiteDimensional.continuousOn)
  obtain ⟨x,hx,hxy⟩ := Fiber.corner hm hy L
  exact ⟨x,hx,fun _ hz ↦ hxy.trans (hmin hz)⟩

omit [Fintype ι] [Fintype κ] in
theorem Corner.enlarge {Q : Set ι} (hc : Corner D F Q I a v) (hs : Q ⊆ S) :
    Corner D F S I a v := by
  refine ⟨⟨hc.1.onFace.mono hs,hc.1.slab,hc.1.readings⟩,?_⟩
  intro d hp hn
  obtain ⟨op,om⟩ := segment_on hc.1.onFace hp.slab hn.slab
  exact hc.2 d ⟨op,hp.slab,hp.readings⟩ ⟨om,hn.slab,hn.readings⟩

/-- Minimize on the witness support. This preserves its fee bound and the
result remains a corner of the original fiber. -/
theorem TriplePoint.support_corner (h : Local D F γ j₀ S I)
    (ht : TriplePoint D F S I ℓ b p j k) (hl : Loss D L ℓ)
    (hp : p ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hpj : p ≠ j) (hpk : p ≠ k) :
    ∃ v, Corner D F S I (midpointAt p j k) v ∧ fee ℓ (supp D v) ≤ b ∧
      L v ≤ b ∧ (∀ y, Fiber D F (supp D v) I (midpointAt p j k) y → L v ≤ L y) ∧
      ∃ r : ι → ℤ, ∀ i, 2 * (realMat D *ᵥ v) i = (r i : ℝ) := by
  obtain ⟨x,hx,hb⟩ := ht
  have hf : Fiber D F (supp D x) I (midpointAt p j k) x :=
    ⟨Set.Subset.rfl,hx.slab,hx.readings⟩
  obtain ⟨v,hv,hmin⟩ := hf.cheapest_corner h.rows L
  have he := hv.enlarge hx.onFace
  have hfee := (fee_mono hl.nonneg (show supp D v ⊆ supp D x from hv.1.onFace)).trans hb
  exact ⟨v,he,hfee,(hl.price hv.1.onFace hv.1.slab).trans hb,
    fun y hy ↦ hmin y ⟨hy.onFace.mono hv.1.onFace,hy.slab,hy.readings⟩,
    he.midpoint_integral h hp hj hk hpj hpk⟩

/-- Minimize instead on the entire fiber, as in the paper. Every
positive position of the cheapest corner reads at least one half,
so the fee of its support is at most twice its loss. -/
theorem TriplePoint.cheapest_corner (h : Local D F γ j₀ S I)
    (ht : TriplePoint D F S I ℓ b p j k) (hl : Loss D L ℓ)
    (hp : p ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hpj : p ≠ j) (hpk : p ≠ k) :
    ∃ v, Corner D F S I (midpointAt p j k) v ∧
      (∀ y, Fiber D F S I (midpointAt p j k) y → L v ≤ L y) ∧
      L v ≤ b ∧ fee ℓ (supp D v) ≤ 2 * L v ∧
      ∃ r : ι → ℤ, ∀ i, 2 * (realMat D *ᵥ v) i = (r i : ℝ) := by
  obtain ⟨x,hx,hb⟩ := ht
  obtain ⟨v,hv,hmin⟩ := hx.cheapest_corner h.rows L
  obtain ⟨r,hr⟩ := hv.midpoint_integral h hp hj hk hpj hpk
  refine ⟨v,hv,hmin,(hmin x hx).trans ((hl.price (P := supp D x)
    Set.Subset.rfl hx.slab).trans hb),?_,r,hr⟩
  rw [← hl.eval,dotProduct,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hn : 0 ≤ ℓ i := hl.nonneg i
  have he := (hv.1.slab.1 i).1
  split
  · next hi =>
    have ht := he.lt_of_ne (Ne.symm (show (realMat D *ᵥ v) i ≠ 0 from hi))
    have hi' : 0 < r i := by
      exact_mod_cast (show (0:ℝ) < r i by rw [← hr]; positivity)
    have h₁ : (1:ℝ) ≤ 2 * (realMat D *ᵥ v) i := by
      rw [hr]
      exact_mod_cast (show 1 ≤ r i by omega)
    linarith [mul_le_mul_of_nonneg_left h₁ hn]
  exact mul_nonneg (by norm_num) (mul_nonneg hn he)

end GroupOptimization.TrimodularIP.Positive
