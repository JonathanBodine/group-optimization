import TrimodularIP.Positive.GoodBound

/-!
# Quantitative pair and triple tails on arbitrary lists
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ} {B C : Finset τ} {f : τ → ι}

variable {P : Set ι} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ b M : ℝ} {d : ℤ} {p k l : ι}

variable {R : ℕ}

theorem Trial.triple_bound (h : Trial D F γ j v 3 S I {p,k} J)
    (hc : Context D F γ j S I L ℓ δ) (ha : Anchors)
    (hm : MassData D F γ L z) (hM : Controls D F j L z M)
    (hvert : Vertex D F v) (hv : Fiber D F S I (pair p k) v) (hne : p ≠ k)
    (hf : fee ℓ (supp D v) ≤ b/4)
    (hd : 0 ≤ δ) (hb : 0 < b) (hb' : b < 1/12) (hδ : 12 * δ ≤ b)
    (hbad : ∀ l ∈ J, ¬ TriplePoint D F S I ℓ b p k l)
    (hp : Packing D z r w)
    (hr : Listed D F j (region S I {p,k} J \ (({p,k}:Finset ι) : Set ι)) r w) :
    ∑ i, w i ≤ 2 * (M + 12/b) := by
  obtain ⟨g,hg'⟩ := h.chart.form j
  let t := row (Positive.leaves (leafMap κ J)) - g
  have he (x) : t (T D F v x) = sumAt D J x - gain F j x :=
    congrArg₂ (· - ·) (h.display.leaves x) (hg' x)
  have ht : LatticeForm (T D F v).range t :=
    (leaves_form _ _).sub (h.chart.form_integral hg')
  obtain ⟨P,hP,hvP,hgood,w',hp',hr',hsz⟩ := h.reduce hm hc.loss hp hr ht
    (show 0 ≤ 6/b by positivity) (show (1:ℝ)/2 ≤ 1 by norm_num) (by
      intro y u hu
      rw [he]
      linarith [h.triple_slope hc ha hv hne hf hd hb hb' hδ hbad hu])
  have hgain := (h.data.eq _ hv.onFace).trans (hv.pair_height (h.anchor (by simp)) (h.anchor (by simp)))
  have hL : L v < 1/12 := by
    have hcst := hc.loss.price (P := supp D v) (fun _ hi ↦ hi) hv.slab
    linarith
  have hh : HeightData D F j v P {p,k} J L := by
    refine ⟨⟨hvP,h.zero,fun y hy ↦ h.display.eq y (hy.mono hP)⟩,hvert,hgain,hL,by simp [hne],?_⟩
    intro y hy hn
    have hhy := hgood y hy hn
    rw [he,h.display.eq y (hy.mono hP)] at hhy
    linarith
  rw [show (12:ℝ)/b = 6/b * 2 by ring]
  linarith [hM hh hp' hr']

omit [Fintype κ] [Fintype τ] in
theorem Family.listed_on (h : Family D F γ j r B S I f)
    (ha : A ⊆ I) (hd : Disjoint A J) (w : τ → ℝ) :
    Listed D F j (region S I A J \ (A : Set ι)) r
      (fun i ↦ if i ∈ B ∧ f i ∈ J then w i else 0) := by
  intro i hi
  by_cases e : i ∈ B ∧ f i ∈ J
  · refine ⟨?_,h.gain_one e.1⟩
    intro k hk
    have ho := h.unit i e.1
    have he (hi : k ∈ I) : k = f i := by
      by_contra hne
      exact hk ((ho.2.2 k hi).trans (ite_eq_right hne))
    refine ⟨⟨ho.2.1 hk,fun hi ↦ mem_union_right _ ((he hi).symm ▸ e.2)⟩,?_⟩
    intro ha'
    exact disjoint_left.mp hd ha' ((he (ha ha')).symm ▸ e.2)
  simp [e] at hi

def mass (w : τ → ℝ) (B : Finset τ) (f : τ → ι) (J : Finset ι) :=
  ∑ i, if i ∈ B ∧ f i ∈ J then w i else 0

theorem Family.pair_tail (h : Family D F γ j r B S I f)
    (hc : Context D F γ j S I L ℓ δ) (ha : Anchors)
    (hm : MassData D F γ L z) (hI : IntegralWeightBound D F γ R)
    (hd : 0 ≤ δ) (hb : 0 < b) (hb' : b < 1/12) (hδ : 12 * δ ≤ b)
    (hp : Packing D z r w) (hi : p ∈ I)
    (hJ : J ⊆ I) (hn : p ∉ J) (hbad : ∀ k ∈ J, ¬PairPoint D F S I ℓ b p k) :
    mass w B f J ≤ 6 * (Batching.formBound R + 12/b) := by
  obtain ⟨v,hv,hf,hfee⟩ := hc.half_vertex ha hi (by linarith)
  have he : (realMat D *ᵥ v) p = 1/2 := by rw [hf.readings p hi]; simp [single]
  have hzero (i) (hi' : i ∈ I) (hne : i ≠ p) : (realMat D *ᵥ v) i = 0 := by
    rw [hf.readings i hi']; simp [single,hne]
  obtain ⟨d,hc'⟩ := chart_exists hm.rows hv (by
    rintro ⟨u,rfl,hu⟩
    linarith [hm.excluded u hv.1 hu,hc.loss.price (P := supp D (realVec u))
      (fun _ hi ↦ hi) hv.1])
  have hd' : d = 2 := by
    rcases hc'.prime with e|e
    · exact e
    obtain ⟨a,ha'⟩ := hc'.grid (.inl p)
    rw [read_old,he,e] at ha'
    norm_num at ha'
    have h₁ : 1 < a := by exact_mod_cast (show (1:ℝ) < a by linarith)
    have h₂ : a < 2 := by exact_mod_cast (show (a:ℝ) < 2 by linarith)
    omega
  subst d
  have ht : Trial D F γ j v 2 S I {p} J := by
    refine ⟨h.data,singleton_subset_iff.mpr hi,hJ,disjoint_singleton_left.mpr hn,?_,?_,hc'⟩
    · intro i hi'
      refine ⟨hf.onFace hi',fun he ↦ mem_union_left _ (mem_singleton.mpr ?_)⟩
      by_contra e
      exact hi' (hzero i he e)
    exact fun i hi' ↦ hzero _ (hJ hi') (fun e ↦ hn (e ▸ hi'))
  have hg : gain F j v = 1/2 := by
    rw [h.data.eq _ hf.onFace,sumAt,sum_eq_single_of_mem p hi (fun i hi' e ↦ hzero _ hi' e),he]
  exact ht.pair_bound hc ha hm hI he hg hfee hd hb hb' hδ hbad
    (hp.restrict _) (h.listed_on ht.anchor ht.disjoint w)


theorem Family.triple_tail (h : Family D F γ j r B S I f)
    (hc : Context D F γ j S I L ℓ δ) (ha : Anchors)
    (hm : MassData D F γ L z) (hM : Controls D F j L z M)
    (hd : 0 ≤ δ) (hb : 0 < b) (hb' : b < 1/12) (hδ : 12 * δ ≤ b)
    (hp : Packing D z r w) (hi : p ∈ I) (hk : k ∈ I) (hne : p ≠ k)
    (hf : PairPoint D F S I ℓ (b/4) p k)
    (hJ : J ⊆ I) (hn : p ∉ J) (hn' : k ∉ J)
    (hbad : ∀ l ∈ J, ¬TriplePoint D F S I ℓ b p k l) :
    mass w B f J ≤ 2 * (M + 12/b) := by
  obtain ⟨v,hv,hv',hfee⟩ := hf
  have hg := (h.data.eq _ hv'.onFace).trans (hv'.pair_height hi hk)
  have ht : Trial D F γ j v 3 S I {p,k} J := by
    refine ⟨h.data,insert_subset hi (singleton_subset_iff.mpr hk),hJ,by simp [hn,hn'],?_,?_,height_chart hm hv ?_ hg⟩
    · intro i hi'
      refine ⟨hv'.onFace hi',fun he ↦ mem_union_left _ ?_⟩
      by_contra e
      simp only [mem_insert,mem_singleton,not_or] at e
      exact hi' ((hv'.readings _ he).trans (pair_out e.1 e.2))
    · intro i hi'
      exact (hv'.readings i (hJ hi')).trans
        (pair_out (fun e ↦ hn (e ▸ hi')) (fun e ↦ hn' (e ▸ hi')))
    linarith [hc.loss.price (P := supp D v) (fun _ hi ↦ hi) hv.1]
  exact ht.triple_bound hc ha hm hM hv hv' hne hfee hd hb hb' hδ hbad
    (hp.restrict _) (h.listed_on ht.anchor ht.disjoint w)

end GroupOptimization.TrimodularIP.Positive
