import TrimodularIP.Representatives.EvenGraph

/-! # Consistency on any balanced union, Lemma 4.6, Step 2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {s t u z : ℤ}
  {E : κ → κ → ℤ → Prop} {m n l k : ℕ} {v : ℕ → κ} {w : ℕ → ℤ}

omit [Fintype κ] in
theorem Shortest.conflict (hh : Shortest E n v w) {σ : κ → ℤ} (hs : ∀ j, IsSign (σ j))
    (he : ∀ i < n, σ (v i) * σ (v (i+1)) = w i * w (i+1)) : False := by
  let R := fun i j z ↦ σ i * σ j = z
  have hwalk : Walk R n (v 0) (w 0) (v n) (w n) := ⟨v,w,⟨hh.sign, he⟩,rfl,rfl,rfl,rfl⟩
  have h := hwalk.follows (σ := σ) ⟨hs,fun _ _ _ e ↦ e⟩
  rw [hh.closed, hh.opposite, neg_mul] at h
  have := ((hh.sign 0 (by omega)).mul (hs (v 0))).ne
  omega

theorem balancedSigns (hv : UnitSpace V) (hw : Working V p h)
    (hc : ExchangeControl V F p h) (hb : Balanced V p h B) :
    ∃ σ, SolvesSigns (PairEdge (inside V B) F) σ := by
  let U := inside V B
  have hu := unit_inside hv B
  have hg := unit_graph_inside hc.graphTU B
  have hm (q) (hq : Circuit U q) : markCount F q ≤ 2 :=
    hc.neutral_bound (circuit_inside hq) (hb _ (circuit_inside hq).elementary.mem
      (by simpa using (mem_inside.mp hq.elementary.mem).2))
  by_contra hbad
  obtain ⟨n,v,w,hh⟩ := (pair_signed hg).shortest hbad
  have edge (i : ℕ) : ∃ q, i < n →
      Witness U F (v i) (v (i+1)) (w i * w (i+1)) q := by
    by_cases hi : i < n
    · obtain ⟨q,hq⟩ := hh.step _ hi
      exact ⟨q,fun _ ↦ hq⟩
    exact ⟨0,fun h ↦ (hi h).elim⟩
  choose Q hQ using edge
  let A := (range n).image Q
  have circ (q) (hq : q ∈ A) : Circuit U q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (hQ i (mem_range.mp hi)).circ
  have ha : Apart U A := by
    intro q hq r hr hne i hi j hj hji
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hq
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
    have hl' := mem_range.mp hl
    have hk' := mem_range.mp hk
    have eq := piece_eq hu hji
    have e1 := (hQ l hl').restrict (circuit_piece (hQ l hl').circ hi)
    have e2 := (hQ k hk').restrict (circuit_piece (hQ k hk').circ hj)
    rw [← eq] at e2
    rcases lt_or_gt_of_ne (show l ≠ k from fun h ↦ hne (congrArg Q h)) with h|h
    · exact hh.separate hg (hw.clique hv hc hb i) h hk' ⟨_,e1⟩ ⟨_,e2⟩
    exact hh.separate hg (hw.clique hv hc hb i) h hl' ⟨_,e2⟩ ⟨_,e1⟩
  have he (q) (hq : q ∈ A) : (2 : ℤ) ∣ ∑ j, F j ⬝ᵥ q := by
    have hq' := circ q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (hQ i (mem_range.mp hi)).even hg (hm _ hq')
  obtain ⟨σ, hs, hzero⟩ := evenGraph (unit_graph_inside hg (blocks A)) (ha.even hu circ he)
  apply hh.conflict hs
  intro i hi
  have hq := hQ i hi
  apply (hq.signed hg (hm _ hq.circ) hs).mp
  exact hzero _ (circuit_restrict hq.circ
    (block_subset (show Q i ∈ A from mem_image_of_mem Q (mem_range.mpr hi)))).elementary.mem

end GroupOptimization.TrimodularIP.Representatives
