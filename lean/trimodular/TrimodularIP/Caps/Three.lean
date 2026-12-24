import TrimodularIP.Caps.ThreeRay

/-! # Three free rows covering the sites, Lemma 7.2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {H Y r : Fin n → ℤ} {R : Fin 3 → κ} {B : ℝ}

/-- Integer bound with no dependence on the dimensions or the matrix. -/
def overlapBound (B : ℝ) : ℕ := ⌈thinBound (9*B) (1/4)⌉₊

theorem phiIntegral (h : LocalData D F γ I) (R : Fin 3 → κ) (r : Fin n → ℤ) :
    ∃ z : ℤ, phi F R (realVec r) = (z:ℝ) := by
  rw [phi,Fin.sum_univ_three]
  exact unit_integral h (.inr (.inr ⟨_,_,_,rfl⟩)) r

theorem phiHeight (h : LocalData D F γ I) (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hc : ThreeCover D F I R) (hI : H = ∑ i ∈ I, D.row i)
    (hr : PositionRay D r) :
    3 * (meets (doubleSites D F I R) (footprint D I r) : ℝ) ≤
      ((H ⬝ᵥ r : ℤ) : ℝ) + 3 * phi F R (realVec r) := by
  have hs : footprint D I r ⊆ I := filter_subset _ _
  have hq := phiBound h hex hc hs ((ray_fiber h hr hs).mpr rfl)
  rw [quota,Int.cast_sub] at hq
  rw [display_eval hI,height h hr]
  have hl : (3:ℝ) * (((footprint D I r).card : ℤ) / 3 : ℤ) ≤
      (((footprint D I r).card : ℤ) : ℝ) := by
    exact_mod_cast (show (3:ℤ) * (((footprint D I r).card : ℤ) / 3) ≤
      ((footprint D I r).card : ℤ) by omega)
  linarith

theorem phiAdmissible (h : LocalData D F γ I)
    (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hc : ThreeCover D F I R) (hI : H = ∑ i ∈ I, D.row i) :
    ∃ f, AdmissibleHeight D γ f ∧ ∀ r, ((f ⬝ᵥ r : ℤ) : ℝ) =
      ((H ⬝ᵥ r : ℤ) : ℝ) + 3 * phi F R (realVec r) := by
  let g := row (realVec H) + (3:ℝ) • phi F R
  have ge (r : Fin n → ℤ) :
      g (realVec r) = ((H ⬝ᵥ r : ℤ) : ℝ) + 3 * phi F R (realVec r) := by
    change realVec H ⬝ᵥ realVec r + _ = _
    rw [realVec_dot];rfl
  have gi (r : Fin n → ℤ) (_ : footprint D I r ⊆ I) : ∃ z : ℤ, g (realVec r) = (z:ℝ) := by
    obtain ⟨z,hz⟩ := phiIntegral h R r
    exact ⟨H ⬝ᵥ r + 3*z,by rw [ge,hz]; push_cast; rfl⟩
  have gn (r) (hr : PositionRay D r) (_ : footprint D I r ⊆ I) : 0 ≤ g (realVec r) := by
    rw [ge]
    refine le_trans ?_ (phiHeight h hex hc hI hr)
    unfold meets;split <;> norm_num
  obtain ⟨b,hb,he⟩ := dual_face h gi gn
  have ev (r : Fin n → ℤ) : ((b ᵥ* D ⬝ᵥ r : ℤ) : ℝ) =
      ((H ⬝ᵥ r : ℤ) : ℝ) + 3 * phi F R (realVec r) := by
    rw [← realVec_dot,pullback_eval,he _ (by simp [mem_kernel]),ge]
  refine ⟨b ᵥ* D,⟨fun z hz ↦ ?_,fun r ↦ ?_⟩,ev⟩
  · rw [pullback_eval]
    exact sum_nonneg fun i _ ↦ mul_nonneg (by rw [realVec_apply];exact_mod_cast (show (0:ℤ) ≤ b i from hb i)) (hz i)
  obtain ⟨z,hz⟩ := phiIntegral h R r
  have he' := ev r
  rw [hz] at he'
  have eq : b ᵥ* D ⬝ᵥ r = H ⬝ᵥ r + 3*z := by exact_mod_cast he'
  rw [eq,display_eval hI]
  have := h.character r
  omega

theorem overlap (h : LocalData D F γ I)
    (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hI : H = ∑ i ∈ I, D.row i)
    (hm : ∀ c, AdmissibleHeight D γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y)
    (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    (hB : ∀ a, |(F *ᵥ realVec Y) a| ≤ B)
    (hc : ThreeCover D F I R) :
    (doubleSites D F I R).card ≤ overlapBound B := by
  obtain ⟨f,hf,he⟩ := phiAdmissible h hex hc hI
  have ht (r) (hr : PositionRay D r) (hp : 0 < ∑ i ∈ doubleSites D F I R, (D *ᵥ r) i) :
      3 ≤ f ⬝ᵥ r := by
    have ex : ∃ i ∈ footprint D I r, i ∈ doubleSites D F I R := by
      by_contra! hn
      have hz (i) (hi : i ∈ doubleSites D F I R) : (D *ᵥ r) i = 0 := by
        by_contra hne
        exact hn i (mem_footprint.mpr ⟨(mem_filter.mp hi).1,hne⟩) hi
      rw [sum_eq_zero hz] at hp
      exact lt_irrefl _ hp
    have hl := phiHeight h hex hc hI hr
    rw [meets,ite_eq_left ex,← he] at hl
    norm_num at hl
    exact_mod_cast hl
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans (le_of_lt
    (thin_sites h.rows hex hf hm hy (M := 9*B) ?_ hI (filter_subset _ _) ?_
      (fun r hr hp ↦ by have := ht r hr hp;omega))) (Nat.le_ceil _))
  · have hl (k) : centered F k (realVec Y) ≤ B := neg_le.mp (abs_le.mp (hB k)).1
    rw [he,phi,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.add_apply]
    linarith [hl (R 0),hl (R 1),hl (R 2)]
  intro r hr hp
  have hlo (k) : -1 ≤ centered F k (realVec r) := neg_le_neg (abs_le.mp (h.rows.loose_le hr k)).2
  have he' := he r
  rw [phi,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.add_apply] at he'
  have h3 : (3:ℝ) ≤ ((f ⬝ᵥ r : ℤ) : ℝ) := by exact_mod_cast ht r hr hp
  exact_mod_cast (show ((H ⬝ᵥ r : ℤ) : ℝ) ≤ 4 * ((f ⬝ᵥ r : ℤ) : ℝ) by
    linarith [hlo (R 0),hlo (R 1),hlo (R 2)])

def PrivateSite (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (R : Fin 3 → κ) (t : Fin 3) (i : ι) :=
  i ∈ I ∧ Through D F I (R t) i ∧ ∀ s, s ≠ t → ¬ Through D F I (R s) i

def NoTwoCover (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι) :=
  ∀ a b, Free D I (centered F a) → Free D I (centered F b) →
    ¬ ∀ i ∈ I, Through D F I a i ∨ Through D F I b i

theorem noTwoCover {m : ℕ}
    (ho : ∀ R, ThreeCover D F I R → (doubleSites D F I R).card ≤ m)
    (hs : 2 * m < I.card) : NoTwoCover D F I := by
  intro a b ha hb hab
  have h₁ : ThreeCover D F I ![a,a,b] := by
    refine ⟨fun t ↦ ?_,fun i hi ↦ ?_⟩
    · fin_cases t <;> first | exact ha | exact hb
    rcases hab _ hi with h|h
    · exact ⟨0,h⟩
    exact ⟨2,h⟩
  have h₂ : ThreeCover D F I ![a,b,b] := by
    refine ⟨fun t ↦ ?_,fun i hi ↦ ?_⟩
    · fin_cases t <;> first | exact ha | exact hb
    rcases hab _ hi with h|h
    · exact ⟨0,h⟩
    exact ⟨2,h⟩
  let U := doubleSites D F I ![a,a,b]
  let V := doubleSites D F I ![a,b,b]
  have hsub : I ⊆ U ∪ V := by
    intro i hi
    apply mem_union.mpr
    rcases hab _ hi with h|h
    · exact .inl (mem_filter.mpr ⟨hi,0,1,by decide,h,h⟩)
    exact .inr (mem_filter.mpr ⟨hi,1,2,by decide,h,h⟩)
  have hl := (card_le_card hsub).trans ((card_union_le U V).trans
    (Nat.add_le_add (ho _ h₁) (ho _ h₂)))
  omega

theorem privateSites (hn : NoTwoCover D F I) (hc : ThreeCover D F I R) (t : Fin 3) :
    ∃ i, PrivateSite D F I R t i := by
  have hnot (a b : Fin 3) := hn (R a) (R b) (hc.free a) (hc.free b)
  have ex (a b : Fin 3) : ∃ i ∈ I, ¬ Through D F I (R a) i ∧ ¬ Through D F I (R b) i := by
    have := hnot a b
    push Not at this
    exact this
  obtain ⟨a,b,he⟩ : ∃ a b : Fin 3, ∀ s : Fin 3, s ≠ t ↔ s = a ∨ s = b := by
    fin_cases t <;> decide
  obtain ⟨i,hi,ha,hb⟩ := ex a b
  have hu (s) (hs : s ≠ t) : ¬ Through D F I (R s) i := by
    rcases (he s).mp hs with rfl|rfl <;> assumption
  obtain ⟨s,hs⟩ := hc.cover i hi
  have hst : s = t := Classical.byContradiction fun h ↦ hu s h hs
  exact ⟨i,hi,hst ▸ hs,hu⟩

/-- **Three covering rows (Lemma 7.2)**. The explicit integer bound
depends only on B. The upper bound on DY can be dropped after obtaining
the displayed minimizer and its lifts. -/
theorem three (h : LocalData D F γ I)
    (hex : ∀ r, PositionRay D r → ¬ TargetResidue γ r)
    (hI : H = ∑ i ∈ I, D.row i)
    (hm : ∀ c, AdmissibleHeight D γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y)
    (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    (hB : ∀ a, |(F *ᵥ realVec Y) a| ≤ B) :
    (∀ R, ThreeCover D F I R → (doubleSites D F I R).card ≤ overlapBound B) ∧
    (2 * overlapBound B < I.card → NoTwoCover D F I ∧
      ∀ R, ThreeCover D F I R → ∀ t, ∃ i, PrivateSite D F I R t i) := by
  have ho := fun R (hc : ThreeCover D F I R) ↦ overlap h hex hI hm hy hB hc
  exact ⟨ho,fun hs ↦ ⟨noTwoCover ho hs, fun _ hc ↦ privateSites (noTwoCover ho hs) hc⟩⟩

end GroupOptimization.TrimodularIP.Caps
