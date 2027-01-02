import TrimodularIP.Representatives.BlockPivot
import TrimodularIP.Representatives.CycleWalk

/-! # Global sign consistency, Lemma 4.6 -/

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

theorem ExchangeControl.max_marks (hc : ExchangeControl V F p h) (hq : Circuit V q) :
    markCount F q ≤ 3 := by
  rcases hc.modulus with hp|hp
  · exact (hc.two hp _ hq).1
  have := (hc.three hp _ hq).2.1
  have := abs_nonneg (h ⬝ᵥ q)
  omega

theorem SeparatedMarks.count (hf : SeparatedMarks F A) (hs : ∀ r ∈ A, Sees F q r) :
    (A.card : ℤ) ≤ markCount F q := by
  by_cases h : A.Nonempty
  · obtain ⟨r,hr⟩ := h
    obtain ⟨a,_⟩ := hs r hr
    let _ : Nonempty κ := ⟨a⟩
    choose! g hg hg' using hs
    have hinj : Set.InjOn g A := by
      intro x hx y hy he
      by_contra hne
      have he' := hf x hx y hy hne _ (hg x hx)
      rw [he] at he'
      exact hg y hy he'
    calc
      _ = ∑ _j ∈ A.image g, (1 : ℤ) := by simp [card_image_of_injOn hinj]
      _ ≤ ∑ j ∈ A.image g, |F j ⬝ᵥ q| := by
        apply sum_le_sum
        intro j hj
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
        exact Int.add_one_le_of_lt (abs_pos.mpr (hg' x hx))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  exact sum_nonneg fun _ _ ↦ abs_nonneg _

theorem noFour {T : Finset (ι → ℤ)} (hv : UnitSpace V)
    (hc : ExchangeControl V F p h) (hpr : Prices V p h c δ β)
    (ht : ¬ Balanced V p h (blocks T))
    (hmin : ∀ r ∈ T, Balanced V p h (blocks (T.erase r)))
    (hat : A ⊆ T) (hs : Small V F c δ A) (hcard : A.card = 4)
    (ha : Apart (inside V (blocks A)) A) (hf : SeparatedMarks F A) : False := by
  let U := inside V (blocks T)
  have hsub := blocks_mono hat
  have ha' : Apart (inside U (blocks A)) A := by rw [inside_nested _ hsub]; exact ha
  have hne : ∃ v : ι → ℤ, realVec v ∈ U ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v := by
    unfold Balanced at ht
    push Not at ht
    obtain ⟨v,hm,hv',hn⟩ := ht
    exact ⟨v,mem_inside.mpr ⟨hm,by simpa using hv'⟩,hn⟩
  have hb := hpr.balanced hv (A := A) (fun q hq ↦ (hs.2 _ hq).1) (by omega)
  have hp : 0 < p := by have := hc.modulus; omega
  have hits (q) (hq : Circuit U q) (hn : ¬ (p : ℤ) ∣ h ⬝ᵥ q) (r) (hr : r ∈ A) :
      ∃ i, q i ≠ 0 ∧ r i ≠ 0 := by
    by_contra! hz
    apply hn
    apply hmin r (hat hr) q (circuit_inside hq).elementary.mem
    have hs' : support q ⊆ blocks T := by simpa using (mem_inside.mp hq.elementary.mem).2
    intro i hi
    obtain ⟨x,hx,hxi⟩ := hs' hi
    exact ⟨x,mem_erase.mpr ⟨by rintro rfl; exact hxi (hz i hi),hx⟩,hxi⟩
  obtain ⟨q,hq,hsee⟩ := manyMarks (unit_inside hv _) hp ha' hf
    (fun r hr ↦ circuit_restrict (hs.2 r hr).1.circuit (block_subset (hat hr)))
    (fun r hr ↦ (hs.2 r hr).1.nonneg) (fun r hr ↦ (hs.2 r hr).active)
    (fun v hm ↦ hb v (mem_inside.mp hm).1) hne hits
  have := hf.count hsee
  have := hc.max_marks (circuit_inside hq)
  omega

theorem gamma_consistent (hv : UnitSpace V) (hw : Working V p h)
    (hc : ExchangeControl V F p h) (hpr : Prices V p h c δ β) :
    ∃ σ, SolvesSigns (Gamma V F c δ) σ := by
  by_contra hbad
  obtain ⟨n,v,w,hh⟩ := (gamma_signed hc.graphTU).shortest hbad
  have edge (i) (hi : i < n) := (hh.step i hi).trim hv
  choose! M hM hed hn using edge
  let T := (range n).biUnion M
  have sub (i) (hi : i < n) : M i ⊆ T := fun _ hq ↦ mem_biUnion.mpr ⟨i,mem_range.mpr hi,hq⟩
  have hall (q) (hq : q ∈ T) : Block V F c δ q := by
    obtain ⟨i,hi,hq'⟩ := mem_biUnion.mp hq
    exact (hM i (mem_range.mp hi)).2 q hq'
  have hu : ¬ Balanced V p h (blocks T) := by
    intro h
    obtain ⟨σ,hs,he⟩ := balancedSignsByMinor hv hw hc h
    apply hh.conflict hs
    intro i hi
    obtain ⟨q,hq⟩ := hed i hi
    exact he _ _ _ ⟨q,hq.out.restrict (hq.supported.trans (blocks_mono (sub i hi)))⟩
  let bad := T.powerset.filter fun B ↦ ¬ Balanced V p h (blocks B)
  have hT : T ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),hu⟩
  obtain ⟨U,hU,hmin⟩ := bad.exists_min_image Finset.card ⟨T,hT⟩
  obtain ⟨hUT,hbad'⟩ := mem_filter.mp hU
  replace hUT := mem_powerset.mp hUT
  have hsmall (r) (hr : r ∈ U) : Balanced V p h (blocks (U.erase r)) := by
    by_contra hh'
    have le := hmin (U.erase r)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset r U).trans hUT),hh'⟩)
    exact (card_erase_lt_of_mem hr).not_ge le
  have hcard : 108 < U.card := lt_of_not_ge fun he ↦
    hbad' (hpr.balanced hv (fun q hq ↦ (hall q (hUT hq)).1) he)
  have chooseIdx (q) (hq : q ∈ U) : ∃ i, i < n ∧ q ∈ M i := by
    obtain ⟨i,hi,hq'⟩ := mem_biUnion.mp (hUT hq)
    exact ⟨i,mem_range.mp hi,hq'⟩
  choose! f hf hmem using chooseIdx
  obtain ⟨A,ha,h4,hd⟩ := distant_indices (k := 4) (T := U) M f (fun i hi ↦ (hM i hi).1)
    (fun q hq ↦ ⟨hf q hq,hmem q hq⟩) (by omega)
  have hs : Small V F c δ A := ⟨h4.le,fun q hq ↦ hall _ (hUT (ha hq))⟩
  obtain ⟨ha',hf'⟩ := hh.separated hv hc.graphTU hs f (fun q hq ↦ hf q (ha hq)) hd
    (fun q hq ↦ hn _ (hf q (ha hq)) q (hmem q (ha hq)))
  exact noFour hv hc hpr hbad' hsmall ha hs h4 ha' hf'

theorem markedPair (hg : UnitSpace (graph V F)) (hq : Circuit V q)
    (hm : markCount F q = 2) :
    ∃ a b, a ≠ b ∧ F a ⬝ᵥ q ≠ 0 ∧ F b ⬝ᵥ q ≠ 0 := by
  have hex : ∃ a, F a ⬝ᵥ q ≠ 0 := by by_contra! hh; simp [markCount,hh] at hm
  obtain ⟨a,ha⟩ := hex
  by_contra! h
  have he : markCount F q = |F a ⬝ᵥ q| := by
    rw [markCount,sum_eq_single_of_mem a (mem_univ _)]
    intro j _ hj
    rw [h a j hj.symm ha, abs_zero]
  have := form_bound hg hq a
  omega

/-- Lemma 4.6, simultaneous signs for *all* cheap two-mark circuits. -/
theorem consistentSigns (hv : UnitSpace V) (hw : Working V p h)
    (hc : ExchangeControl V F p h) (hpr : Prices V p h c δ β) :
    ∃ σ : κ → ℤ, (∀ j, IsSign (σ j)) ∧
      ∀ q, Cheap V c δ q → markCount F q = 2 → ∑ j, σ j * (F j ⬝ᵥ q) = 0 := by
  obtain ⟨σ,hs,he⟩ := gamma_consistent hv hw hc hpr
  refine ⟨σ,hs,fun q hq hm ↦ ?_⟩
  obtain ⟨a,b,hab,ha,hb⟩ := markedPair hc.graphTU hq.circuit hm
  have hw' : Witness V F a b (-((F a ⬝ᵥ q) * (F b ⬝ᵥ q))) q :=
    ⟨hq.circuit,hab,ha,hb,rfl⟩
  apply (hw'.signed hc.graphTU hm.le hs).mpr
  exact he _ _ _ ⟨{q},⟨by simp, by simpa using (show Block V F c δ q from ⟨hq,hm⟩)⟩,
    q,hw'.restrict (block_subset (mem_singleton_self _))⟩

end GroupOptimization.TrimodularIP.Representatives
