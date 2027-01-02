import TrimodularIP.Caps.Quota

/-! # Three-row estimates on rays of heights 1 modulo 3 (Lemma 7.2) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {i j : ι} {r : Fin n → ℤ} {a : κ} {R : Fin 3 → κ}

def Through (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (a : κ) (i : ι) := Universal D I (centered F a) i

/-- The row indices need not be distinct. -/
structure ThreeCover (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (R : Fin 3 → κ) : Prop where
  free : ∀ t, Free D I (centered F (R t))
  cover : ∀ i ∈ I, ∃ t, Through D F I (R t) i

def doubleSites (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (R : Fin 3 → κ) :=
  I.filter fun i ↦ ∃ s t, s ≠ t ∧ Through D F I (R s) i ∧ Through D F I (R t) i

def phi (F : Matrix κ (Fin n) ℝ) (R : Fin 3 → κ) := ∑ t, centered F (R t)

theorem ThreeCover.phiFree (hc : ThreeCover D F I R) : Free D I (phi F R) := by
  intro x hx
  rw [phi,LinearMap.sum_apply]
  exact sum_nonneg fun t _ ↦ hc.free t x hx

theorem unitQuota (h : LocalData D F γ I) (hc : ThreeCover D F I R)
    (hi : i ∈ I) (hr : IsLift D I i r) :
    (quota (doubleSites D F I R) {i} : ℝ) ≤ phi F R (realVec r) := by
  let T := univ.filter fun t ↦ Through D F I (R t) i
  have hlo : (T.card : ℝ) - 1 ≤ phi F R (realVec r) := by
    have hb (t : Fin 3) (_ : t ∈ univ) :
        (if Through D F I (R t) i then (1:ℝ) else 0) - 1/3 ≤ centered F (R t) (realVec r) := by
      split
      · next ht => rw [ht r hr];norm_num
      rcases centered_lift h hr (R t) with e|e <;> linarith
    have he := sum_le_sum hb
    rw [sum_sub_distrib,← sum_filter,sum_const,sum_const] at he
    simpa [phi,LinearMap.sum_apply,T] using he
  have hn : 0 < T.card := by
    obtain ⟨t,ht⟩ := hc.cover i hi
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  by_cases hm : i ∈ doubleSites D F I R
  · obtain ⟨s,t,hst,hs,ht⟩ := (mem_filter.mp hm).2
    have h2 : 1 < T.card := one_lt_card.mpr
      ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,t,mem_filter.mpr ⟨mem_univ _,ht⟩,hst⟩
    norm_num [quota,meets,hm]
    linarith [show 2 ≤ (T.card : ℝ) by exact_mod_cast (show 2 ≤ T.card by omega)]
  norm_num [quota,meets,hm]
  linarith [show 1 ≤ (T.card : ℝ) by exact_mod_cast (show 1 ≤ T.card by omega)]

/-- Pair dual lower bound using only absence of height-two rays. The
stronger exclusion of residue-two points in the slab is not needed. -/
theorem pairDominant (h : LocalData D F γ I) (hn : NoTwo D I)
    (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) (hf : Free D I (centered F a))
    (hu : Through D F I a i) (hv : Through D F I a j) :
    Dominant D I (centered F a) {i,j} := by
  let S := ({i,j} : Finset ι)
  have hs : S ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
  have hcard : S.card = 2 := by simp [S,hij]
  obtain ⟨y,T,hnn,ho,ht,hd,he⟩ := dominant h hf (a := bit S)
    (fun k _ ↦ by simp [bit];split <;> norm_num)
  obtain ⟨v,hv',u,hu',rfl⟩ := (small_fibers h hn hs (by omega)
    (fun m ↦ by have := m.1;omega)).mp ⟨hnn,ho⟩
  have hmin (k) (hk : k ∈ S) : 2/3 ≤ centered F a (u k) := by
    have hu'' : Through D F I a k := by
      simp [S] at hk
      rcases hk with rfl|rfl <;> assumption
    exact ((universal_iff h (hs hk) hf).mp hu'').1 _ (hull_subset h k (hu' k hk))
  have hle := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul] at hle
  rw [map_add,map_sum,score_bit hs] at he
  have hcard' : S.card ≤ (T ∩ S).card := by
    exact_mod_cast (show (S.card:ℝ) ≤ ((T ∩ S).card:ℝ) by linarith [hf _ hv'])
  have hsub : S ⊆ T := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right hcard')
  intro z hz
  apply le_trans _ (hd z hz)
  exact sub_le_sub (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ hz k)) le_rfl

theorem rayLower (h : LocalData D F γ I) (hr : PositionRay D r)
    (hm : (footprint D I r).card % 3 = 1) (k : κ) :
    -1/3 ≤ centered F k (realVec r) := by
  obtain ⟨t,ht⟩ := h.rows.gain_eq r k
  have hh := h.character r
  rw [height h hr] at hh
  have hb := (abs_le.mp (h.rows.loose_le hr k)).2
  unfold gain at ht
  have hle : γ ⬝ᵥ r + 3*t ≤ (3:ℤ) := by
    exact_mod_cast (show ((γ ⬝ᵥ r + 3*t : ℤ) : ℝ) ≤ 3 by linarith)
  have hle' : ((γ ⬝ᵥ r + 3*t : ℤ) : ℝ) ≤ 1 := by
    exact_mod_cast (show γ ⬝ᵥ r + 3*t ≤ (1:ℤ) by omega)
  change -1/3 ≤ -(F *ᵥ realVec r) k
  linarith

theorem heightFour (h : LocalData D F γ I) (hn : NoTwo D I)
    (hc : ThreeCover D F I R) (hr : PositionRay D r)
    (hm : (footprint D I r).card = 4) : 0 ≤ phi F R (realVec r) := by
  have hs : footprint D I r ⊆ I := filter_subset _ _
  choose! t ht using hc.cover
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (univ : Finset (Fin 3)).card < (footprint D I r).card by simp [hm])
    (f := t) (fun _ _ ↦ mem_univ _)
  have hd := pairDominant h hn (hs hi) (hs hj) hij (hc.free (t i)) (ht i (hs hi))
    (by rw [he];exact ht j (hs hj)) _ hr.nonneg
  have hsub := insert_subset hi (singleton_subset_iff.mpr hj)
  rw [score_over (a := bit (footprint D I r)) ((ray_fiber h hr hs).mpr rfl).2 (hsub.trans hs),
    score_bit hs,inter_eq_left.mpr hsub,hm] at hd
  norm_num [hij] at hd
  have hl (k) := rayLower h hr (by omega) (R k)
  rw [phi,LinearMap.sum_apply,Fin.sum_univ_three]
  generalize t i = l at hd
  fin_cases l <;> simp at hd <;> linarith [hl 0,hl 1,hl 2]

theorem noHeightTwo (h : LocalData D F γ I) (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hr : PositionRay D r) : (footprint D I r).card % 3 ≠ 2 := by
  have hh := h.character r
  rw [height h hr] at hh
  have hn := hex _ hr
  unfold TargetResidue at hn
  omega

theorem phiBound (h : LocalData D F γ I) (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hc : ThreeCover D F I R) (hs : S ⊆ I) (hx : x ∈ fiber D I S) :
    (quota (doubleSites D F I R) S : ℝ) ≤ phi F R x := by
  refine fiberBound h hc.phiFree ?_ ?_ hs hx
  · intro i hi r hr he
    have hl := columnLower h hr hi he
    rw [phi,LinearMap.sum_apply,Fin.sum_univ_three]
    linarith [hl (R 0),hl (R 1),hl (R 2)]
  intro r hr hm
  have hh := noHeightTwo h hex hr
  have hn : NoTwo D I := fun s hs he ↦ noHeightTwo h hex hs (by rw [he])
  have h1 : (footprint D I r).card % 3 = 1 := by omega
  have hq : meets (doubleSites D F I R) (footprint D I r) ≤ 1 := by
    unfold meets;split <;> omega
  by_cases hsmall : (footprint D I r).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp hsmall
    have hi' := (mem_footprint.mp (show i ∈ footprint D I r by simp [hi])).1
    rw [hi]
    exact unitQuota h hc hi' ⟨hr,hi⟩
  by_cases h4 : (footprint D I r).card = 4
  · exact le_trans (by exact_mod_cast (show quota (doubleSites D F I R)
      (footprint D I r) ≤ 0 by unfold quota; omega)) (heightFour h hn hc hr h4)
  have hl := rayLower h hr h1
  have hz : quota (doubleSites D F I R) (footprint D I r) ≤ -1 := by
    unfold quota;omega
  refine le_trans (show (quota (doubleSites D F I R) (footprint D I r) : ℝ) ≤ -1 by
    exact_mod_cast hz) ?_
  rw [phi,LinearMap.sum_apply,Fin.sum_univ_three]
  linarith [hl (R 0),hl (R 1),hl (R 2)]

end GroupOptimization.TrimodularIP.Caps
