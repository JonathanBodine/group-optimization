import TrimodularIP.Positive.Localize

/-!
# Lemma 10.3, quantitative form

An absolute weight bound replaces the sequence formulation. The three
explicit inputs are earlier results, independent of the packing data.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

open Batching

def H (F : Matrix κ (Fin n) ℝ) (j : κ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (3:ℝ) • (LinearMap.proj j).comp F.mulVecLin

omit [Fintype κ] in
theorem H_eval : H F j y = gain F j y := rfl

omit [Fintype ι] in
theorem on_iff_fixed : On D S y ↔ Fixed D Sᶜ y :=
  ⟨fun h _ hi ↦ h.off hi,fun h i hi ↦ by by_contra hn; exact hi (h i hn)⟩

theorem HeightData.extracts (h : HeightData D F j v S A J L)
    (hs : SiteFacts) (hsw : ColoringSwitchMarks) (hm : MassData D F γ L z) :
    Extracts D (S \ (A : Set ι))ᶜ L (H F j) 1 Negative.epsilon (1/1728) := by
  intro s hlist hpos
  let r := s.toList.get
  let _ : Nonempty (Fin s.toList.length) := ⟨⟨0,by simpa using hpos⟩⟩
  have hr (i) : Eligible D (S \ (A : Set ι))ᶜ L (H F j) 1 Negative.epsilon (r i) :=
    hlist (r i) (Multiset.mem_toList.mp (s.toList.get_mem i))
  obtain ⟨B,hp,hsz,hgood⟩ := h.group hs hsw hm (r := r)
    (fun i ↦ (hr i).1) (fun i ↦ on_iff_fixed.mpr (hr i).2.1)
    (fun i ↦ (hr i).2.2.1) (fun i ↦ (hr i).2.2.2)
  let b := B.val.map r
  have hbsub : b ≤ s := by
    have h' : b ≤ univ.val.map r := Multiset.map_le_map (val_le_iff.mpr (subset_univ _))
    rwa [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList] at h'
  have hcard : b.card = B.card := Multiset.card_map _ _
  refine ⟨b,hbsub,hcard ▸ hp,?_,?_⟩
  · rw [hcard]; simpa using hsz
  intro q hq hf
  apply hgood q hq
  intro i hi
  by_contra hn
  apply hi
  apply hf.2 i
  rw [sum_positions D r B,Finset.sum_apply]
  apply sum_eq_zero
  intro k hk
  rw [realVec_mulVec]
  exact (on_used hk).off hn

/-- A single constant handles every size, slab, vertex, display and packing. -/
def HeightOne : Prop :=
  ∃ C : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
    {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {z v : Fin n → ℝ} {j : κ}
    {S : Set ι} {A J : Finset ι} {τ : Type} [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ},
    MassData D F γ L z → HeightData D F j v S A J L → Packing D z r w →
    (∀ i, 0 < w i → On D (S \ (A : Set ι)) (realVec (r i)) ∧ gain F j (realVec (r i)) = 1) →
    ∑ i, w i ≤ C

theorem heightOne (hI : IntegralDecompositions) (hsw : ColoringSwitchMarks)
    (hs : SiteFacts) : HeightOne := by
  obtain ⟨R,hR⟩ := hI
  obtain ⟨B,hB⟩ := dyadicBatchedRounding R (by norm_num : (0:ℝ) < 1/1728)
    (show 0 < Negative.epsilon by unfold Negative.epsilon; positivity)
  refine ⟨B,?_⟩
  intro ι κ _ _ n D F γ L z v j S A J τ _ r w hm hv hp hr
  apply hB D F γ L z hm (hR _ _ _ hm.rows) j _ (H F j) 1
    (Or.inl ⟨rfl,fun _ ↦ rfl⟩) (hv.extracts hs hsw hm) r w hp
  exact fun i hi ↦ ⟨on_iff_fixed.mp (hr i hi).1,(hr i hi).2⟩

end GroupOptimization.TrimodularIP.Positive
