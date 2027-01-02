import TrimodularIP.Positive.PairSlope

/-!
# The price inequality at the two-anchor vertex
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {P : Set ι} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ b : ℝ} {p k l : ι}


theorem Trial.unique_leaf (h : Trial D F γ j v 3 S I {p,k} J)
    (hs : Step D F v (region S I {p,k} J) y u)
    (hv : Fiber D F S I (pair p k) v) (hg : gain F j v = 1)
    (hne : p ≠ k) (hh : gain F j y = 2) (hc : sumAt D J y = 1) :
    ∃ l ∈ J, Fiber D F S I (midpointAt p k l) (v + (1/2:ℝ) • y) := by
  have hcard : (active D J y).card = 1 := by rw [h.count hs] at hc; exact_mod_cast hc
  obtain ⟨l,hl⟩ := card_eq_one.mp hcard
  have hl' : l ∈ active D J y := by simp [hl]
  have hJ := (mem_filter.mp hl').1
  have hp : p ∈ I := h.anchor (by simp)
  have hk : k ∈ I := h.anchor (by simp)
  have h₁ := (hv.readings p hp).trans (pair_p hne)
  have h₂ := (hv.readings k hk).trans (pair_k hne)
  have hlp : l ≠ p := fun e ↦ disjoint_left.mp h.disjoint (by simp [e]) hJ
  have hlk : l ≠ k := fun e ↦ disjoint_left.mp h.disjoint (by simp [e]) hJ
  have he := h.display.eq y hs.onFace
  rw [show sumAt D {p,k} y = (realMat D *ᵥ y) p + (realMat D *ᵥ y) k by simp [sumAt,hne]] at he
  have h₃ : (realMat D *ᵥ y) p = 2/3 ∧ (realMat D *ᵥ y) k = 1/3 := by
    have e₁ : (realMat D *ᵥ y) p = 2/3 ∨ (realMat D *ᵥ y) p = 2/3 - 1 := by
      have e := h.chart.loose_change h.data.rows hs.circuit hs.eq hg hh (.inl p)
        (by rw [read_old,h₁];norm_num) (by rw [read_old,h₁];norm_num)
      rw [read_old,h₁] at e;exact e
    have e₂ : (realMat D *ᵥ y) k = 1/3 ∨ (realMat D *ᵥ y) k = 1/3 - 1 := by
      have e := h.chart.loose_change h.data.rows hs.circuit hs.eq hg hh (.inl k)
        (by rw [read_old,h₂];norm_num) (by rw [read_old,h₂];norm_num)
      rw [read_old,h₂] at e;exact e
    rcases e₁ with e|e <;> rcases e₂ with f|f <;> constructor <;> linarith
  refine ⟨l,hJ,(h.base.add_smul hs.onFace _).mono (fun _ hi ↦ hi.1),
    h.chart.half h.data.rows hs.circuit hs.eq hs.nonneg hg hh,?_⟩
  intro i hi
  rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases e : i = p
  · subst i;norm_num [h₁,h₃.1,midpointAt,single,hne,Ne.symm hlp]
  by_cases e' : i = k
  · subst i;norm_num [h₂,h₃.2,midpointAt,single,Ne.symm hne,Ne.symm hlk]
  rw [hv.readings _ hi,pair_out e e']
  by_cases e'' : i = l
  · subst i;norm_num [h.reads hs hl',midpointAt,single,e,e']
  have hz : (realMat D *ᵥ y) i = 0 := by
    by_contra hn
    have hm := (hs.onFace hn).2 hi
    have hi' : i ∈ J := (mem_union.mp hm).resolve_left (by simp [e,e'])
    have hh' : i ∈ active D J y := mem_filter.mpr ⟨hi',hn⟩
    simp [hl,e''] at hh'
  simp [hz,midpointAt,single,e,e',e'']

theorem Trial.triple_slope (h : Trial D F γ j v 3 S I {p,k} J)
    (hc : Context D F γ j S I L ℓ δ) (ha : Anchors)
    (hv : Fiber D F S I (pair p k) v) (hne : p ≠ k)
    (hf : fee ℓ (supp D v) ≤ b/4)
    (hd : 0 ≤ δ) (hb : 0 < b) (hb' : b < 1/12) (hδ : 12 * δ ≤ b)
    (hbad : ∀ l ∈ J, ¬ TriplePoint D F S I ℓ b p k l)
    (hs : Step D F v (region S I {p,k} J) y u) :
    gain F j y ≤ 3/2 * sumAt D J y + (6/b) * (oldLoss D κ v ℓ ⬝ᵥ T D F v y) := by
  let c := oldLoss D κ v ℓ ⬝ᵥ T D F v y
  have hc₀ : 0 ≤ c := hs.old_nn hc.loss.nonneg
  have hp : p ∈ I := h.anchor (by simp)
  have hk : k ∈ I := h.anchor (by simp)
  have hg := (h.data.eq v hv.onFace).trans (hv.pair_height hp hk)
  have hs₀ : 0 ≤ sumAt D J y := by rw [h.count hs]; positivity
  have h₁ : |(F *ᵥ y) j| ≤ 1 := h.chart.one_bound hs.circuit hs.eq (.inr j)
  have hb₁ : gain F j y ≤ 3 := by unfold gain;linarith [abs_le.mp h₁]
  have hc' : 0 ≤ 6/b * c := by positivity
  change _ ≤ _ + 6/b * c
  by_contra! hfail
  have hsmall : c < b/2 := by
    have hcc : 6/b * c < 3 := by linarith
    rw [div_mul_eq_mul_div,div_lt_iff₀ hb] at hcc;linarith
  have hsz : sumAt D J y < 2 := by linarith
  let U := ({p,k} : Finset ι) ∪ active D J y
  have hu : U ⊆ I := union_subset h.anchor ((filter_subset _ _).trans h.leaves)
  have hcard : (U.card:ℝ) ≤ 3 := by
    have hA : (active D J y).card < 2 := by rw [h.count hs] at hsz;exact_mod_cast hsz
    have hB := card_union_le ({p,k} : Finset ι) (active D J y)
    rw [show ({p,k} : Finset ι).card = 2 by simp [hne]] at hB
    exact_mod_cast (show U.card ≤ 3 by unfold U;omega)
  have hfee : fee ℓ (supp D v) + c + U.card * δ ≤ b := by
    linarith [mul_le_mul_of_nonneg_right hcard hd]
  obtain ⟨P,hv',hy',hw,hb'',hP⟩ := h.patch hc hs hb' hfee
  have hp' : p ∈ U := mem_union_left _ (by simp)
  have hk' : k ∈ U := mem_union_left _ (by simp)
  have hvP : Fiber D F P U (pair p k) v :=
    ⟨hv',hv.slab,fun i hi ↦ hv.readings i (hu hi)⟩
  have ht := hv'.add_smul hy' (1/3)
  have ht' := h.chart.third hs.circuit hs.eq hs.nonneg
  have hit := ha.unit hP p hp' k hk' hne (hvP.no_link hp' hk' hne) _ ht ht'
  rw [← hP.data.eq _ ht,gain_step,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv.readings p hp,hv.readings k hk,
    pair_p hne,pair_k hne] at hit
  have he := h.display.eq y hs.onFace
  rw [show sumAt D {p,k} y = (realMat D *ᵥ y) p + (realMat D *ᵥ y) k by simp [sumAt,hne]] at he
  have hpos : 0 < sumAt D J y := by linarith
  have hs₁ : sumAt D J y = 1 := by
    rw [h.count hs] at hpos hsz ⊢
    norm_cast at hpos hsz ⊢
    omega
  obtain ⟨a,ha'⟩ := h.chart.steps y ⟨u,hs.eq.symm⟩ (.inr j)
  norm_num at ha'
  have ha'' : gain F j y = (a:ℝ) := ha'
  have hh : gain F j y = 2 := by
    have ha₀ : 1 < a := by exact_mod_cast (show (1:ℝ) < a by linarith)
    have ha₁ : a ≤ 2 := by exact_mod_cast (show (a:ℝ) ≤ 2 by linarith)
    rw [ha'',show a = 2 by omega];norm_num
  obtain ⟨l,hl,hl'⟩ := h.unique_leaf hs hv hg hne hh hs₁
  exact hbad l hl ⟨_,hl',(fee_mono hc.loss.nonneg (hv'.add_smul hy' (1/2))).trans hb''⟩

end GroupOptimization.TrimodularIP.Positive
