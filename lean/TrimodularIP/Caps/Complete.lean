import TrimodularIP.Caps.FourLeaves
import TrimodularIP.Caps.Marking
import TrimodularIP.Caps.Five

/-! # Excluding divergent completely linked systems (Theorem 7.1) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable [Fintype κ] {h : LocalData D F γ I} {μ : Fin n → ℝ}

/-- Claim 7.G with an explicit uniform threshold. -/
theorem existsFive (G : Global h μ) (hc : Complete h)
    (hw : (fiveThreshold (overlapBound 234) : ℝ) < wt D I μ) : HasFive h :=
  fiveOfFourLeaves G hc (fourLeaves h G.excludes hc) hw

theorem chooseMaximum (hf : HasFive h) :
    ∃ S, Cap h S ∧ 5 ≤ S.card ∧ S.card ≤ 7 ∧ ∀ T, Cap h T → T.card ≤ S.card := by
  obtain ⟨V,hv,h5⟩ := hf
  let C := I.powerset.filter (Cap h)
  have mem (V) (hv : Cap h V) : V ∈ C := mem_filter.mpr ⟨mem_powerset.mpr hv.inside,hv⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image C Finset.card ⟨_,mem _ hv⟩
  have A := (mem_filter.mp hs).2
  exact ⟨S,A,h5 ▸ hmax V (mem _ hv),capBound A,fun _ ht ↦ hmax _ (mem _ ht)⟩

/-- At each shift the site labels and row types can change. The measure
decreases across those changes and the weight stays exactly the same. -/
theorem maximumBound {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I S : Finset ι}
    {h : LocalData D F γ I} {μ : Fin n → ℝ} (G : Global h μ) (hc : Complete h) (A : Cap h S)
    (hs : 5 ≤ S.card) (hmax : ∀ T, Cap h T → T.card ≤ S.card) :
    wt D I μ ≤ 7/2 := by
  by_cases ht : TripleFree D I S
  · exact Core.bound ⟨⟨A,ht⟩,hs,hmax⟩ G hc
  unfold TripleFree at ht
  push Not at ht
  obtain ⟨T,ht,hm⟩ := ht
  obtain ⟨l,L⟩ := A.spokes G.excludes hc hs ht hm
  obtain ⟨q,ι',κ',fi,fk,D',F',γ',I',m,h',R⟩ := remove L G.excludes hc hm
  obtain ⟨S',hS',hcard⟩ := corresponding m A.inside
  obtain ⟨x,_,G',hw⟩ := R.global μ G
  have hmax' (U : Finset ι') (hU : Cap h' U) : U.card ≤ S'.card := by
    obtain ⟨V,hV,he⟩ := corresponding m.inverse hU.inside
    rw [he,← hcard]
    exact hmax V (hU.transfer h hV)
  rw [← hw]
  exact maximumBound G' (hc.transfer h' m) (A.transfer h' hS') (hs.trans_eq hcard) hmax'
termination_by (marks D I S).card
decreasing_by exact R.fewer A G.excludes hc ht hm hS'

def capThreshold : ℝ := max (fiveThreshold (overlapBound 234) : ℝ) (7/2)

theorem completeBound (G : Global h μ) (hc : Complete h) : wt D I μ ≤ capThreshold := by
  by_contra! hw
  obtain ⟨h5,hhi⟩ := max_lt_iff.mp hw
  obtain ⟨_,A,hs,_,hmax⟩ := chooseMaximum (existsFive G hc h5)
  exact hhi.not_ge (maximumBound G hc A hs hmax)

open Filter

/-- Theorem 7.1 with no constancy assumed on dimensions or index sets. -/
theorem cap {α β : ℕ → Type} [∀ t, Fintype (α t)] [∀ t, Fintype (β t)]
    {m : ℕ → ℕ} {A : ∀ t, Matrix (α t) (Fin (m t)) ℤ}
    {B : ∀ t, Matrix (β t) (Fin (m t)) ℝ} {c : ∀ t, Fin (m t) → ℤ}
    {J : ∀ t, Finset (α t)} {u : ∀ t, Fin (m t) → ℝ}
    (H : ∀ t, LocalData (A t) (B t) (c t) (J t))
    (G : ∀ t, Global (H t) (u t))
    (hc : ∀ t, Complete (H t)) :
    ¬ Tendsto (fun t ↦ wt (A t) (J t) (u t)) atTop atTop := by
  intro hw
  obtain ⟨t,ht⟩ := (hw.eventually (eventually_gt_atTop capThreshold)).exists
  exact ht.not_ge (completeBound (G t) (hc t))

end GroupOptimization.TrimodularIP.Caps
