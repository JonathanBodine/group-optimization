import TrimodularChallenges.CapsSpokes
import TrimodularIP.Sites.ProjectionContract

/-! # One private leaf per spoke in Claims 7.C and 7.F

The example tests the local reading allowing a single row through the center
to supply several leaves. The public Spoke predicate rules this out. No
claim here assumes a divergent sequence of globally minimizing systems.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.PrivateLeaves

open Circuits Matrix Finset Function
open scoped Classical

abbrev A : SiteSystem where
  ι := Fin 5
  κ := Unit
  n := 5
  D := 1
  F := Matrix.of fun _ _ ↦ -(2/3:ℝ)
  γ := fun _ ↦ 1
  I := univ
  μ := 0

theorem real_D : realMat A.D = 1 := by
  ext i j
  simp [A,realMat,Matrix.one_apply]

theorem minors : SquareMinorBound (stacked A.D A.F) 1 := by
  intro n f g
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hf : Injective f
    case neg =>
      unfold Injective at hf
      push Not at hf
      obtain ⟨i,j,h,e⟩ := hf
      rw [det_zero_of_row_eq e (by ext; simp [h]),abs_zero]
      exact zero_le_one
    by_cases hg : Injective g
    case neg =>
      unfold Injective at hg
      push Not at hg
      obtain ⟨i,j,h,e⟩ := hg
      rw [det_zero_of_column_eq e (by intro; simp [h]),abs_zero]
      exact zero_le_one
    by_cases h : ∃ i k, f i = .inl k
    case neg =>
      have he (i) : f i = .inr () := by
        rcases hi : f i with k|u
        · exact (h ⟨i,k,hi⟩).elim
        rfl
      have hn : n = 0 := by
        by_contra hn
        have eq := hf ((he 0).trans (he ⟨1,by omega⟩).symm)
        exact zero_ne_one (congrArg Fin.val eq)
      subst n
      rw [det_fin_one,submatrix_apply,he]
      norm_num [stacked,A]
    obtain ⟨i,k,h⟩ := h
    obtain ⟨j,hj⟩ : ∃ j, ∀ l, l ≠ j → g l ≠ k := by
      by_cases hx : ∃ j, g j = k
      · obtain ⟨j,hx⟩ := hx
        exact ⟨j,fun l hl h' ↦ hl (hg (h'.trans hx.symm))⟩
      exact ⟨0,fun l _ h' ↦ hx ⟨l,h'⟩⟩
    rw [det_succ_row _ i, sum_eq_single j]
    · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
        (ih (f ∘ i.succAbove) (g ∘ j.succAbove))
      simp [h,stacked,realMat,Matrix.one_apply]
      split <;> norm_num
    · intro l _ hl
      simp [h,stacked,realMat,Ne.symm (hj l hl)]
    · simp

theorem rows : MassRows A.D A.F A.γ := by
  refine ⟨inferInstance,fun j ↦ ⟨j,fun y ↦ by rw [real_D,one_mulVec]⟩,
    minors,fun _ _ ↦ ⟨-1,by norm_num [A]⟩,⟨0,by norm_num [A]⟩⟩

def e (i : Fin 5) : Fin 5 → ℤ := Pi.single i 1

theorem lift (i : Fin 5) : A.Lift i (e i) := by
  refine ⟨?_,by simp [A,e],fun j _ hn ↦ by simp [A,e,hn]⟩
  refine ⟨fun h ↦ by simpa [e] using congrFun h i, Nat.eq_one_of_dvd_one ?_, ?_, ?_⟩
  · simpa [e] using (Finset.gcd_dvd (f := fun k ↦ ((e i) k).natAbs) (mem_univ i))
  · rw [real_D,one_mulVec]
    intro j
    simp [e,Pi.single_apply]; split <;> norm_num
  intro x y hx hy he
  rw [real_D,one_mulVec] at hx hy
  refine ⟨x i,hx i,?_⟩
  funext j
  by_cases h : j = i
  · simp [h,e]
  have eq := congrFun he j
  simp [h,e] at eq ⊢
  linarith [show 0 ≤ x j from hx j,show 0 ≤ y j from hy j]

theorem h1 : A.Local := by
  refine ⟨rows,fun i _ ↦ ⟨_,lift i⟩,fun r ↦ ?_⟩
  simp [A,dotProduct]

theorem reading (v : Fin 5 → ℝ) : -(A.F *ᵥ v) () = 2/3 * ∑ j, v j := by
  simp [A,mulVec,dotProduct,Finset.mul_sum]

theorem h2 : A.Excludes := by
  intro r h hr
  have hn : 0 ≤ ∑ j, r j := by
    apply sum_nonneg
    intro j _
    have hh := (h.1 j).1
    rw [real_D,one_mulVec,realVec_apply] at hh
    exact_mod_cast hh
  have hb : -(A.F *ᵥ realVec r) () ≤ 1/3 := neg_le.mp (h.2 ()).1
  rw [reading] at hb
  have hx : 2 * ∑ j, r j ≤ 1 := by
    have ht : 2 * ∑ j, realVec r j ≤ 1 := by linarith
    simp only [realVec_apply] at ht
    exact_mod_cast ht
  have hz : (∑ j, r j) = 0 := by omega
  change (3 : ℤ) ∣ (∑ j, 1 * r j) - 2 at hr
  norm_num [hz] at hr

open Sites.Projection

theorem small (r : Fin 5 → ℤ) (hr : PositionRay A.D r) :
    (footprint A.D A.I r).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hpos (k) (hk : k ∈ footprint A.D A.I r) :
      k ∈ support (realVec (A.D *ᵥ r)) := by
    simpa only [mem_support,realVec_apply,Ne,Int.cast_eq_zero] using (mem_footprint.mp hk).2
  let y : Fin 5 → ℝ := Pi.single i 1
  have hy : y ∈ columns A.D := ⟨y,by change realMat A.D *ᵥ y = y; rw [real_D,one_mulVec]⟩
  have he := hr.1.elementary.minimal y hy (by simp [y]) (by
    intro k hk
    by_cases h : k = i
    · exact h ▸ hpos i hi
    simp [y,h] at hk)
  have hm : j ∈ support y := he.symm ▸ hpos j hj
  by_contra h
  exact h (show j = i by simpa [y] using hm).symm

theorem no_marks (S : Finset (Fin 5)) : ¬ A.Marked S := by
  rintro ⟨hc,r,hr,rfl⟩
  have h := small r ((positionRay_iff rows.rounding).mpr hr)
  change (footprint A.D A.I r).card = 3 at hc
  omega

theorem zero_fiber (x : Fin 5 → ℝ) (hx : x ∈ A.fiber ∅) : x = 0 := by
  funext i
  have h := hx.2 i (mem_univ _)
  rw [real_D,one_mulVec] at h
  simpa using h

theorem free : A.FreeRow () := by
  intro x hx
  rw [zero_fiber x hx,mulVec_zero]
  simp

theorem hit_lift (i : Fin 5) (r : Fin 5 → ℤ) (hr : A.Lift i r) :
    -(A.F *ᵥ realVec r) () = 2/3 := by
  rw [reading,sum_eq_single i]
  · have he : r i = 1 := by simpa [A] using hr.2.1
    simp [he]
  · intro j hj hn
    have he : r j = 0 := by simpa [A] using hr.2.2 j hj hn
    simp [he]
  · simp

theorem through (i : Fin 5) : A.Through () i := by
  intro r hr he
  exact hit_lift i r ((h1.lift_iff (mem_univ i) r).mpr
    ⟨(positionRay_iff rows.rounding).mpr hr,he⟩)

theorem linked : A.AllLinked := by
  intro i _ j _ _
  refine ⟨(),fun y hy hz ↦ free y ⟨hy,fun k hk ↦ by simp [hz k hk]⟩,?_⟩
  exact fun k _ r hr ↦ hit_lift k r hr

theorem all_hit (S : Finset (Fin 5)) : A.Hit S := by
  apply (h1.hit_iff _).mpr
  refine single_hit h1.localData (subset_univ _) (fun r hr _ ↦ small r hr) ⟨(),free,?_⟩
  exact fun i hi r hr ↦ hit_lift i r ((h1.lift_iff (mem_univ i) r).mpr hr)

theorem local_example :
    A.Local ∧ A.Excludes ∧ A.AllLinked ∧ (∀ S, ¬ A.Marked S) ∧
    A.FreeRow () ∧ (∀ i ∈ A.I, A.Through () i) ∧ A.Hit A.I :=
  ⟨h1,h2,linked,no_marks,free,fun i _ ↦ through i,all_hit _⟩

/-- Site 4 is the center. For the three-leaf test omit leaf 3. -/
def p : Fin 4 → Fin 5 := ![0,1,2,4]
def u (t : Fin 4) := realVec (e (p t))
def leaves : Finset (Fin 5) := {0,1,2,3}

/-- Each leaf is hit universally by exactly one row of the family through 4.
The unique row is the same for all four leaves. -/
theorem unique_row :
    ∀ i ∈ leaves, ∃! a ∈ ({()} : Finset A.κ),
      A.FreeRow a ∧ A.Through a 4 ∧ A.Through a i := by
  intro i _
  exact ⟨(),⟨mem_singleton_self _,free,through 4,through i⟩,fun _ _ ↦ Subsingleton.elim _ _⟩

theorem simultaneous : A.JointMinima {()} p u := by
  have only (i : Fin 4) (y : Fin 5 → ℝ) (hy : y ∈ A.fiber {p i}) : y = u i := by
    funext j
    have h := hy.2 j (mem_univ _)
    rw [real_D,one_mulVec] at h
    by_cases he : j = p i <;> simpa [u,e,he] using h
  refine ⟨fun _ ↦ mem_univ _,by decide,fun i ↦ ⟨_,lift (p i),rfl⟩,
    ⟨0,fun y hy hn ↦ (hn (zero_fiber y hy)).elim,?_⟩,?_⟩
  · intro i y hy
    rw [only i y hy]
    exact ⟨le_rfl,fun _ ↦ rfl⟩
  intro a _ i y hy
  rw [only i y hy]

/-- Reusing the row violates both conclusions of the local spoke estimate. -/
theorem repeated_three :
    Injective p ∧ ¬ A.Marked {p 0,p 1,p 2} ∧ A.JointMinima {()} p u ∧
    (∀ i : Fin 4, -(A.F *ᵥ u i) () = 2/3) ∧
    |(stacked A.D A.F *ᵥ (u 0 + u 1 + u 2)) (.inr ())| > 3/2 := by
  have hit (i : Fin 4) : -(A.F *ᵥ u i) () = 2/3 := hit_lift _ _ (lift (p i))
  refine ⟨by decide,no_marks _,simultaneous,hit,?_⟩
  change |(A.F *ᵥ (u 0 + u 1 + u 2)) ()| > 3/2
  rw [mulVec_add,mulVec_add,Pi.add_apply,Pi.add_apply]
  exact lt_of_lt_of_le (by linarith [hit 0,hit 1,hit 2]) (neg_le_abs _)

/-- The actual hit graph is complete, so it is neither empty nor a full star. -/
theorem repeated_four :
    leaves ⊆ A.I ∧ (4 : Fin 5) ∉ leaves ∧ leaves.card = 4 ∧
    (∀ i ∈ leaves, ∀ j ∈ leaves, i ≠ j → A.Hit {4,i,j}) ∧
    ¬ ((∀ i ∈ leaves, ∀ j ∈ leaves, i ≠ j → ¬ A.Hit {4,i,j}) ∨
       ∃ i ∈ leaves, ∀ j ∈ leaves, ∀ k ∈ leaves, j ≠ k → (A.Hit {4,j,k} ↔ j = i ∨ k = i)) := by
  refine ⟨subset_univ _,by decide,by decide,fun _ _ _ _ _ ↦ all_hit _,?_⟩
  rintro (h | ⟨i,_,h⟩)
  · exact h 0 (by decide) 1 (by decide) (by decide) (all_hit _)
  have h01 := (h 0 (by decide) 1 (by decide) (by decide)).mp (all_hit _)
  have h23 := (h 2 (by decide) 3 (by decide) (by decide)).mp (all_hit _)
  omega

/-- This is exactly the obstruction to using the example against either
public claim. No row can be a spoke for a leaf set with two distinct leaves. -/
theorem no_private_trace (S : Finset (Fin 5)) (hs : 2 ≤ S.card) :
    ∀ i ∈ S, ¬ ∃ a, A.Spoke S 4 i a := by
  rintro i hi ⟨a,_,_,_,h⟩
  have sub : S ⊆ {i} := by
    intro j hj
    apply mem_singleton.mpr
    by_contra hn
    exact h j hj hn (through j)
  have hc := card_le_card sub
  rw [card_singleton] at hc
  omega

end GroupOptimization.TrimodularIP.Issues.PrivateLeaves
