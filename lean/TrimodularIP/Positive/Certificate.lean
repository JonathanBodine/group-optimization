import TrimodularIP.Positive.Bridge

/-!
# An integral tangent certificate on the surviving support
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ]

theorem price_integral {V : Submodule ℝ (ι → ℝ)} {f : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hv : UnitSpace V) (ht : LatticeForm V f) (hn : Price V f) :
    ∃ b : ι → ℤ, 0 ≤ b ∧ ∀ x ∈ V, realVec b ⬝ᵥ x = f x := by
  obtain ⟨a,ha⟩ := row_of_form f
  have hi : IntegralOn V a := fun q hq ↦ by rw [ha]; exact ht _ hq
  obtain ⟨k,_,hk,_⟩ := integralSignedMinimum hv hi (x := 0) le_rfl
  have hke (x) (hx : x ∈ V) : pay k x = f x := (hk x hx).trans (ha x)
  obtain ⟨b,hb,hbe⟩ := pay_nonneg_row hv (a := k)
    (fun x hx hp ↦ by rw [hke x hx]; exact hn _ hx hp)
  exact ⟨b,hb,fun x hx ↦ (hbe x hx).trans (hke x hx)⟩

/-- Union of old positions used by a batch of units. -/
def used (D : Matrix ι (Fin n) ℤ) (r : τ → Fin n → ℤ) (B : Finset τ) :=
  {i | ∃ k ∈ B, (realMat D *ᵥ realVec (r k)) i ≠ 0}

variable {r : τ → Fin n → ℤ} {B : Finset τ}

omit [Fintype ι] in
theorem used_mono {C : Finset τ} (h : C ⊆ B) : used D r C ⊆ used D r B := by
  rintro i ⟨k,hk,he⟩
  exact ⟨k,h hk,he⟩

omit [Fintype ι] in
theorem on_used {k : τ} (hk : k ∈ B) : On D (used D r B) (realVec (r k)) :=
  fun _ hi ↦ ⟨k,hk,hi⟩

omit [Fintype ι] in
theorem used_subset (h : ∀ k, On D S (realVec (r k))) : used D r B ⊆ S := by
  rintro i ⟨k,_,hi⟩
  exact h k hi

/-- Certificate on the span of surviving units together with the vertex. -/
structure Certificate (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (j : κ) (v : Fin n → ℝ) (S : Set ι) (b : ι ⊕ κ → ℤ) : Prop where
  nonneg : 0 ≤ b
  origin : realVec b ⬝ᵥ T D F v (-v) = 1
  eval : ∀ x, On D S x → realVec b ⬝ᵥ T D F v x = -gain F j x

theorem Certificate.upper {b : ι ⊕ κ → ℤ} (h : Certificate D F j v S b)
    (hy : On D S y) (hf : InQ3 D F y) : gain F j y ≤ 1 := by
  have hp : 0 ≤ realVec b ⬝ᵥ T D F v (y-v) := sum_nonneg fun i _ ↦
    mul_nonneg (by change (0:ℝ) ≤ b i; exact_mod_cast (show 0 ≤ b i from h.nonneg i)) (T_slab hf i)
  rw [sub_eq_add_neg,map_add,dotProduct_add,h.origin,h.eval y hy] at hp
  linarith


def retained (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v : Fin n → ℝ) (r : τ → Fin n → ℤ) (B : Finset τ) :=
  kept (old D κ v) (fun i ↦ T D F v (realVec (r i))) B

omit [Fintype ι] [Fintype κ] in
theorem origin_retained : support (T D F v (-v)) ⊆ retained D F v r B := by
  intro i hi ho
  obtain ⟨k,rfl,hk⟩ := old_cases ho
  exact False.elim (hi (by rw [T_old hk,mulVec_neg,Pi.neg_apply,hk,neg_zero]))

omit [Fintype ι] [Fintype κ] in
theorem used_retained (hy : On D (used D r B) y) :
    support (T D F v y) ⊆ retained D F v r B := by
  intro i hi ho
  obtain ⟨k,rfl,hk⟩ := old_cases ho
  rw [mem_support,T_old hk] at hi
  obtain ⟨l,hl,he⟩ := hy hi
  exact ⟨l,hl,by dsimp only; rw [T_old hk]; exact he⟩

theorem HeightData.certificate [Fintype τ] [Nonempty τ] (h : HeightData D F j v S A J L)
    (hsw : ColoringSwitchMarks) (hm : MassData D F γ L z)
    (hr : ∀ i, PositionRay D (r i)) (hon : ∀ i, On D S (realVec (r i)))
    (hcheap : ∀ i, L (realVec (r i)) ≤ Negative.epsilon)
    (f : τ → J)
    (hf : ∀ i (k : J), (realMat D *ᵥ realVec (r i)) k.val = if k = f i then 1 else 0) :
    ∃ B : Finset τ, 0 < B.card ∧
      Batching.batchSize (1 / 288) (Fintype.card τ) ≤ B.card ∧
      ∃ b, Certificate D F j v (used D r B) b := by
  have hc := height_chart hm h.vertex (by linarith [h.cheap]) h.height
  obtain ⟨ℓ,hl,he⟩ := loss_row hm.rows hm.price
  obtain ⟨g,hg⟩ := hc.form j
  have ht := h.toHeight hm hc hl he hg
  have hv : UnitSpace (space D F v S) := unit_inside hc.unit _
  let d := fun i ↦ T D F v (realVec (r i))
  have ho (i) (k) (hk : k ∈ old D κ v) : d i k = 0 ∨ 1 ≤ d i k := by
    obtain ⟨a,rfl,ha⟩ := old_cases hk
    unfold d
    rw [T_old ha,← realVec_mulVec]
    have hn : 0 ≤ (D *ᵥ r i) a := (hr i).2 a
    change ((D *ᵥ r i) a:ℝ) = 0 ∨ 1 ≤ ((D *ᵥ r i) a:ℝ)
    exact_mod_cast (show (D *ᵥ r i) a = 0 ∨ 1 ≤ (D *ᵥ r i) a by omega)
  obtain ⟨B,hB,hsz,hh⟩ := ht.batch hsw hv (old_loss hl) (fun k ↦ h.leaf _ k.property)
    d ho (fun i ↦ (old_le hl (hr i).nonneg).trans ((he _).le.trans (hcheap i))) f
    (fun i k ↦ by
      unfold d leafMap
      rw [T_old (h.leaf _ k.property)]
      by_cases ek : k = f i <;> simpa [ek] using (hf i k))
  let W := inside (space D F v S) (retained D F v r B)
  have hi : LatticeForm W (-g) := by
    intro q hq
    obtain ⟨a,ha⟩ := hc.form_integral hg q (mem_inside.mp (mem_inside.mp hq).1).1
    exact ⟨-a,by rw [LinearMap.neg_apply,ha,Int.cast_neg]⟩
  have hp : Price W (-g) := by
    intro x hx hn
    have hh' := hh x hx hn
    change _ ≤ leaves (leafMap κ J) ⬝ᵥ x - g x at hh'
    rw [LinearMap.neg_apply]
    linarith
  obtain ⟨b,hb,hbe⟩ := price_integral (unit_inside hv _) hi hp
  refine ⟨B,hB,hsz,b,hb,?_,?_⟩
  · rw [hbe _ (mem_inside.mpr ⟨in_space h.base.neg,origin_retained⟩),
      LinearMap.neg_apply,map_neg,map_neg,neg_neg,hg,h.height]
  intro x hx
  rw [hbe _ (mem_inside.mpr ⟨in_space (hx.mono (used_subset hon)),used_retained hx⟩),
    LinearMap.neg_apply,hg]

end GroupOptimization.TrimodularIP.Positive
