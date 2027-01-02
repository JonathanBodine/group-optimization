import TrimodularIP.Sites.Select
import TrimodularIP.Sites.Transport
import TrimodularIP.Structure.CircuitRow

/-!
# Lemma 5.6, nearly minimizing forms

We give an explicit bound for each of the three assertions. The lift
for the signed circuit bound is constructed from an arbitrary loose row
and the identity positions, using the full minor bound.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

open Selection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

theorem loose_character (h : MassRows D F γ) :
    ∃ b : ι → ℤ, (∀ r : Fin n → ℤ, (3:ℤ) ∣ b ⬝ᵥ (D *ᵥ r) - γ ⬝ᵥ r) ∧
      ∀ q, Circuit (columns D) q → |b ⬝ᵥ q| ≤ 3 := by
  obtain ⟨i⟩ := h.loose
  choose t ht using h.residue i
  obtain ⟨b,hb⟩ := position_form h.rounding (γ + (3:ℤ) • t)
  have he (r : Fin n → ℤ) : b ⬝ᵥ (D *ᵥ r) = γ ⬝ᵥ r + 3 * (t ⬝ᵥ r) := by
    rw [dotProduct_mulVec,hb,add_dotProduct,smul_dotProduct,smul_eq_mul]
  refine ⟨b,fun r ↦ by rw [he];omega,fun q hq ↦ ?_⟩
  obtain ⟨r,rfl⟩ := h.rounding.lift hq.elementary.mem
  have hl := signed_circuit_row h.identityRows h.tu
    (show FullMinorBound (stacked D F) 1 from h.rounding.minor) hq i
  have hl' : 3 * (F *ᵥ realVec r) i = ((b ⬝ᵥ (D *ᵥ r) : ℤ) : ℝ) := by
    rw [he]
    simp only [mulVec,dotProduct,realVec_apply,Int.cast_add,Int.cast_sum,Int.cast_mul,
      Int.cast_ofNat,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc,ht]
    ring
  have : |((b ⬝ᵥ (D *ᵥ r) : ℤ) : ℝ)| ≤ 3 := by
    rw [← hl',abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith
  exact_mod_cast this

theorem near_data (h : MassRows D F γ)
    (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r) (hf : AdmissibleHeight D γ f)
    (hone : ∀ r, PositionRay D r → 0 < ∑ i ∈ J, (D *ᵥ r) i → f ⬝ᵥ r ≠ 1) :
    ∃ a b, a ᵥ* D = f ∧ Data (columns D) J a b := by
  obtain ⟨a,ha⟩ := position_form h.rounding f
  obtain ⟨b,hc,hs⟩ := loose_character h
  refine ⟨a,b,ha,UnitSpace.of_columns h.tu,?_,?_,?_,?_,hs⟩
  · rintro _ ⟨x,rfl⟩ hp
    rw [mulVecLin_apply,← pullback_eval,ha]
    exact hf.1 x hp
  · intro q hq hp
    obtain ⟨r,rfl⟩ := h.rounding.lift hq.elementary.mem
    rw [dotProduct_mulVec,ha]
    have ht := hex r ⟨hq,hp⟩
    unfold TargetResidue at ht
    have := hf.2 r
    omega
  · intro q hq hp hj
    obtain ⟨r,rfl⟩ := h.rounding.lift hq.elementary.mem
    rw [dotProduct_mulVec,ha]
    exact hone r ⟨hq,hp⟩ hj
  · intro q hq
    obtain ⟨r,rfl⟩ := h.rounding.lift hq
    rw [dotProduct_mulVec,ha]
    have := hc r
    have := hf.2 r
    omega

theorem near_dom (h : MassRows D F γ) (hf : AdmissibleHeight D γ f)
    (hcost : ∀ r, PositionRay D r → 0 < ∑ i ∈ J, (D *ᵥ r) i →
      η * (∑ i ∈ J, ((D *ᵥ r) i : ℝ)) ≤ (f ⬝ᵥ r : ℤ))
    {a : ι → ℤ} (ha : a ᵥ* D = f) : Dom (columns D) a (min η 1) J := by
  let b := realVec a - min η 1 • marks J
  have hr (q) (hq : Circuit (columns D) q) (hp : 0 ≤ q) : 0 ≤ row b (realVec q) := by
    obtain ⟨r,rfl⟩ := h.rounding.lift hq.elementary.mem
    have hh : PositionRay D r := ⟨hq,hp⟩
    change 0 ≤ (realVec a - min η 1 • marks J) ⬝ᵥ _
    rw [sub_dotProduct,realVec_dot,dotProduct_mulVec,ha,sub_nonneg,
      smul_dotProduct,smul_eq_mul,marks_dot]
    simp only [realVec_apply]
    have hn : 0 ≤ ∑ i ∈ J, (D *ᵥ r) i := sum_nonneg fun i _ ↦ hp i
    have hn' : 0 ≤ ∑ i ∈ J, ((D *ᵥ r) i : ℝ) := by exact_mod_cast hn
    rcases hn.eq_or_lt with hz | ht
    · have he : (0:ℝ) = ∑ i ∈ J, ((D *ᵥ r) i : ℝ) := by exact_mod_cast hz
      rw [← he,mul_zero,← realVec_dot]
      exact hf.1 _ hh.nonneg
    · exact (mul_le_mul_of_nonneg_right (min_le_left η 1) hn').trans (hcost r hh ht)
  intro x hx hp
  have hc := cone_nonneg (UnitSpace.of_columns h.tu).stable _ hr x hx hp
  change 0 ≤ b ⬝ᵥ x at hc
  rwa [sub_dotProduct,smul_dotProduct,smul_eq_mul,marks_dot,sub_nonneg] at hc

theorem subtract_marks (hf : AdmissibleHeight D γ f)
    (hm : ∀ c, AdmissibleHeight D γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y)
    (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    (hM : ((f ⬝ᵥ Y : ℤ) : ℝ) - (H ⬝ᵥ Y : ℤ) ≤ M)
    {a : ι → ℤ} (ha : a ᵥ* D = f) (hd : Dom (columns D) a 3 J) :
    (3:ℝ) * J.card ≤ M := by
  let b := a - (3:ℤ) • countRow J
  have hb (r : Fin n → ℤ) : (b ᵥ* D) ⬝ᵥ r = f ⬝ᵥ r - 3 * ∑ i ∈ J, (D *ᵥ r) i := by
    rw [← dotProduct_mulVec,sub_dotProduct,smul_dotProduct,smul_eq_mul,count_dot,
      dotProduct_mulVec,ha]
  have he := hm (b ᵥ* D) (by
    constructor
    · intro x hx
      rw [pullback_eval,real_sub,real_zsmul,count_real,sub_dotProduct,smul_dotProduct,
        smul_eq_mul,marks_dot,sub_nonneg]
      exact_mod_cast hd _ ⟨x,rfl⟩ hx
    · intro r
      rw [hb]
      have := hf.2 r
      omega)
  rw [hb] at he
  have hsize : (J.card : ℤ) ≤ ∑ i ∈ J, (D *ᵥ Y) i := by
    simpa using (sum_le_sum (s := J) (f := fun _ ↦ (1:ℤ)) (g := D *ᵥ Y) fun i _ ↦ hy i)
  exact le_trans (by exact_mod_cast (show (3:ℤ) * J.card ≤ f ⬝ᵥ Y - H ⬝ᵥ Y by omega)) hM

/-- A quantitative bound depending only on the gap and the domination ratio. -/
def thinBound (M η : ℝ) := 90 * (30 * M + 1)^3 / min η 1

/-- **Positions used by a nearly minimizing form (Lemma 5.6)**. -/
theorem thin (h : MassRows D F γ) (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hf : AdmissibleHeight D γ f) (hm : ∀ c, AdmissibleHeight D γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y)
    (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    (hM : ((f ⬝ᵥ Y : ℤ) : ℝ) - (H ⬝ᵥ Y : ℤ) ≤ M)
    (heta : 0 < η)
    (hcost : ∀ r, PositionRay D r → 0 < ∑ i ∈ J, (D *ᵥ r) i →
      η * (∑ i ∈ J, ((D *ᵥ r) i : ℝ)) ≤ (f ⬝ᵥ r : ℤ))
    (hone : ∀ r, PositionRay D r → 0 < ∑ i ∈ J, (D *ᵥ r) i → f ⬝ᵥ r ≠ 1) :
    (J.card : ℝ) < thinBound M η := by
  obtain ⟨a,b,ha,hd⟩ := near_data h hex hf hone
  have hp : 0 < min η 1 := lt_min heta zero_lt_one
  obtain ⟨P,hP,hsize,hdom⟩ := hd.select hp (min_le_right _ _) (near_dom h hf hcost ha)
  have hcount := subtract_marks hf hm hy hM ha hdom
  have hle : (cubeRoot (min η 1 * J.card / 90) : ℝ) ≤ 90 * P.card := by exact_mod_cast hsize
  have hx := (cube_bounds (by positivity : (0:ℝ) ≤ min η 1 * J.card / 90)).2
  have hs := pow_le_pow_left₀ (by positivity)
    (show (cubeRoot (min η 1 * J.card / 90) : ℝ) + 1 ≤ 30 * M + 1 by linarith) 3
  rw [thinBound,lt_div_iff₀ hp]
  linarith


omit [Fintype ι] in
theorem display_eval (hI : H = ∑ i ∈ I, D.row i) (r : Fin n → ℤ) :
    H ⬝ᵥ r = ∑ i ∈ I, (D *ᵥ r) i := by
  rw [hI,dotProduct_comm,dotProduct_sum]
  exact sum_congr rfl fun i _ ↦ dotProduct_comm r (D.row i)

/-- The site version needs only the quarter-height estimate. -/
theorem thin_sites (h : MassRows D F γ) (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hf : AdmissibleHeight D γ f) (hm : ∀ c, AdmissibleHeight D γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y)
    (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    (hM : ((f ⬝ᵥ Y : ℤ) : ℝ) - (H ⬝ᵥ Y : ℤ) ≤ M)
    (hI : H = ∑ i ∈ I, D.row i) (hJ : J ⊆ I)
    (hcost : ∀ r, PositionRay D r → 0 < ∑ i ∈ J, (D *ᵥ r) i → H ⬝ᵥ r ≤ 4 * (f ⬝ᵥ r))
    (hone : ∀ r, PositionRay D r → 0 < ∑ i ∈ J, (D *ᵥ r) i → f ⬝ᵥ r ≠ 1) :
    (J.card : ℝ) < thinBound M (1/4) := by
  refine thin h hex hf hm hy hM (by norm_num) (fun r hr hp ↦ ?_) hone
  have hc := hcost r hr hp
  rw [display_eval hI] at hc
  have hs := (sum_le_sum_of_subset_of_nonneg (f := D *ᵥ r) hJ (fun i _ _ ↦ hr.2 i)).trans hc
  have hle : ∑ i ∈ J, ((D *ᵥ r) i : ℝ) ≤ 4 * ((f ⬝ᵥ r : ℤ) : ℝ) := by exact_mod_cast hs
  linarith

/-- All sites whose lifts must pass through one fixed position.
The cardinal bound depends on B alone, uniformly in the choice of d. -/
theorem thin_lifts (h : MassRows D F γ) (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hH : AdmissibleHeight D γ H) (hm : ∀ c, AdmissibleHeight D γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y)
    {B : ℤ} (hy : ∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ B)
    (hI : H = ∑ i ∈ I, D.row i) (hJ : J ⊆ I) (d : ι)
    (hlift : ∀ i ∈ J, ∀ r, PositionRay D r → (D *ᵥ r) i = 1 →
      (∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0) → (D *ᵥ r) d ≠ 0) :
    (J.card : ℝ) < thinBound (3 * B) (1/4) := by
  let f := H + (3:ℤ) • D.row d
  have he (r : Fin n → ℤ) : f ⬝ᵥ r = H ⬝ᵥ r + 3 * (D *ᵥ r) d := by
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul];rfl
  have hf : AdmissibleHeight D γ f := by
    constructor
    · intro x hx
      rw [real_add,real_zsmul,add_dotProduct,smul_dotProduct,smul_eq_mul]
      exact add_nonneg (hH.1 x hx) (mul_nonneg (by norm_num) (hx d))
    · intro r
      rw [he]
      have := hH.2 r
      omega
  refine thin_sites h hex hf hm (fun i ↦ (hy i).1) ?_ hI hJ ?_ ?_
  · have := (hy d).2
    exact_mod_cast (show f ⬝ᵥ Y - H ⬝ᵥ Y ≤ 3 * B by rw [he];omega)
  · intro r hr _
    have h0 := hH.1 _ hr.nonneg
    rw [realVec_dot] at h0
    have : 0 ≤ H ⬝ᵥ r := by exact_mod_cast h0
    have : 0 ≤ (D *ᵥ r) d := hr.2 d
    rw [he]
    omega
  intro r hr hp hf1
  rw [he,display_eval hI] at hf1
  have hle := sum_le_sum_of_subset_of_nonneg (f := D *ᵥ r) hJ (fun i _ _ ↦ hr.2 i)
  have hd : 0 ≤ (D *ᵥ r) d := hr.2 _
  obtain ⟨i,hi,hne⟩ : ∃ i ∈ J, (D *ᵥ r) i ≠ 0 := by
    by_contra! hn
    rw [sum_eq_zero hn] at hp
    omega
  have hone := (hr.binary h.tu i).resolve_left hne
  apply hlift i hi r hr hone _ (by omega)
  intro j hj hji
  have hs := sum_le_sum_of_subset_of_nonneg (f := D *ᵥ r)
    (insert_subset hj (singleton_subset_iff.mpr (hJ hi))) (fun k _ _ ↦ hr.2 k)
  rw [sum_pair hji] at hs
  have : 0 ≤ (D *ᵥ r) j := hr.2 _
  omega

end GroupOptimization.TrimodularIP.Sites
