import TrimodularIP.Positive.TripleSlope

/-!
# Restricting the old packing after tangent price rounding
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


def Listed (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (j : κ) (S : Set ι) (r : τ → Fin n → ℤ) (w : τ → ℝ) : Prop :=
  ∀ i, 0 < w i → On D S (realVec (r i)) ∧ gain F j (realVec (r i)) = 1

theorem Trial.reduce (h : Trial D F γ j v d S I A J)
    (hm : MassData D F γ L z) (hl : Loss D L ℓ) (hp : Packing D z r w)
    (hr : Listed D F j (region S I A J \ (A : Set ι)) r w)
    {g : (ι ⊕ κ → ℝ) →ₗ[ℝ] ℝ} (hg : LatticeForm (T D F v).range g)
    {c e : ℝ} (hc : 0 ≤ c) (he : e ≤ 1)
    (hineq : ∀ y u, Step D F v (region S I A J) y u →
      -(1-e) * sumAt D J y ≤ g (T D F v y) + c * (oldLoss D κ v ℓ ⬝ᵥ T D F v y)) :
    ∃ P ⊆ region S I A J, On D P v ∧
      (∀ y, On D P y → 0 ≤ T D F v y → 0 ≤ g (T D F v y)) ∧
      ∃ w' : τ → ℝ, Packing D z r w' ∧ Listed D F j (P \ (A : Set ι)) r w' ∧
      e * (∑ i, w i) - c * 2 ≤ ∑ i, w' i := by
  let W := space D F v (region S I A J)
  let s := Positive.leaves (leafMap κ J)
  let a := oldLoss D κ v ℓ
  let t := fun i ↦ T D F v (realVec (r i))
  have hv : UnitSpace W := unit_inside h.chart.unit _
  have hso : Old (old D κ v) s := leaves_old fun i ↦ h.zero _ i.property
  have hcost : ∑ i, w i * (a ⬝ᵥ t i) ≤ 2 := by
    apply le_trans _ (hp.loss_bound hm)
    apply sum_le_sum
    intro i _
    rcases (show 0 ≤ w i from hp.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    exact mul_le_mul_of_nonneg_left
      ((old_le hl.nonneg (hp.rays i hi).nonneg).trans (hl.eval _).le) hi.le
  have htest (i) (hi : 0 < w i) : s ⬝ᵥ t i = 1 := by
    obtain ⟨ho,he⟩ := hr i hi
    rw [h.display.eq _ (ho.mono Set.sdiff_subset),sumAt_away ho,add_zero] at he
    exact (h.display.leaves _).trans he
  have ho (i) (hi : 0 < w i) (m) (hm' : m ∈ old D κ v) :
      t i m = 0 ∨ 1 ≤ t i m := by
    obtain ⟨k,rfl,hk⟩ := old_cases hm'
    unfold t
    rw [T_old hk,← realVec_mulVec]
    rcases (hp.rays i hi).binary hm.rows.tu k with h'|h' <;> simp [h']
  have hprice : Price W (g + c • row a + (1-e) • row s) := by
    apply price_of_circuits hv
    intro u hu hn
    obtain ⟨y,hy,hy'⟩ := lift_space h.base hu.elementary.mem
    have hs : Step D F v (region S I A J) y u := ⟨hy',circuit_inside hu,hy,hn⟩
    change 0 ≤ g (realVec u) + c * (a ⬝ᵥ realVec u) + (1-e) * (s ⬝ᵥ realVec u)
    rw [← hy]
    unfold s a
    rw [h.display.leaves]
    linarith [hineq y u hs]


  have hv' (x) (hx : x ∈ W) (hn : 0 ≤ x) :
      -(1-e) * (s ⬝ᵥ x) ≤ g x + c * (a ⬝ᵥ x) := by
    have hh := hprice x hx hn
    change 0 ≤ g x + c * (a ⬝ᵥ x) + (1-e) * (s ⬝ᵥ x) at hh
    linarith
  obtain ⟨E,hE,hgood,hsize⟩ := tangent hv (hg.restrict _) hso (old_loss hl.nonneg)
    hc he hv' hp.nonneg ho htest hcost
  let P := {i | i ∈ region S I A J ∧ (Sum.inl i : ι ⊕ κ) ∉ E}
  refine ⟨P,fun _ hi ↦ hi.1,?_,?_,_,hp.restrict (fun i ↦ survives E (t i)),?_,hsize⟩
  · exact fun i hi ↦ ⟨h.base hi,fun he ↦ hi (hE he)⟩
  · intro y hy hn
    apply hgood _ (in_space (hy.mono (fun _ hi ↦ hi.1))) hn
    intro m hm'
    obtain ⟨i,rfl,hi⟩ := old_cases (hE hm')
    rw [T_old hi]
    exact hy.off fun h' ↦ h'.2 hm'
  intro i hi
  by_cases h' : survives E (t i)
  · simp only [h',ite_true] at hi
    obtain ⟨h1,h2⟩ := hr i hi
    refine ⟨fun k hk ↦ ⟨⟨(h1 hk).1,?_⟩,(h1 hk).2⟩,h2⟩
    intro he
    exact hk ((T_old (F := F) (show (realMat D *ᵥ v) k = 0 from hE he)).symm.trans (h' _ he))
  simp [h'] at hi

end GroupOptimization.TrimodularIP.Positive
