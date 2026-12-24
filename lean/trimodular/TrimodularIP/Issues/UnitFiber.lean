import TrimodularIP.Sites.UnitMinimum
import TrimodularIP.Structure.Extreme

/-! # A marked triple with a nonconstant free witness

In §7, a universal hit guarantees constancy on lifts. The full cone
fiber also contains displacements in E. In this example the fifth
coordinate is such a displacement and increases the witness strictly.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.UnitFiber

open Circuits Sites Sites.Projection Matrix Finset Function
open scoped Classical

def idx (i : Fin 3) : Fin 5 := ⟨i.val,by omega⟩

theorem idx_ne (i : Fin 3) : idx i ≠ 3 := by fin_cases i <;> decide

def extra (q : ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i with
  | .inl k => (if idx k = j then 1 else 0) + (if j = 3 then 1 else 0)
  | .inr _ => if j = 3 then q else if j = 4 then -1 else -2/3

theorem sparse {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i j : Fin (n+1)) (hz : ∀ k, k ≠ j → A i k = 0)
    (hb : |A i j| ≤ 1)
    (hd : |(A.submatrix i.succAbove j.succAbove).det| ≤ 1) : |A.det| ≤ 1 := by
  rw [det_succ_row _ i, sum_eq_single j]
  · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans hd
  · intro k _ hk
    simp [hz k hk]
  · simp



theorem idx_four (i : Fin 3) : idx i ≠ 4 := by fin_cases i <;> decide

theorem idx_inj : Injective idx :=
  fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin 5 ↦ i.val) h)

/-- Eliminate a site by subtracting its private column from column 3.
The loose entry in column 3 rises by two thirds at most three times. -/
theorem small {n : ℕ} (f : Fin n → Fin 3 ⊕ Unit) (g : Fin n → Fin 5)
    (hf : Injective f) (hg : Injective g) (q : ℝ) (hl : -1 ≤ q)
    (hu : q + 2/3 * n ≤ 5/3) : |((extra q).submatrix f g).det| ≤ 1 := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    push_cast at hu
    let A := (extra q).submatrix f g
    by_cases hs : ∃ i k, f i = .inl k
    case neg =>
      have he (i) : f i = .inr () := by
        cases h : f i with
        | inl k => exact (hs ⟨i,k,h⟩).elim
        | inr u => rfl
      have hn : n = 0 := by
        by_contra hn
        have eq := hf ((he 0).trans (he ⟨1,by omega⟩).symm)
        exact zero_ne_one (congrArg Fin.val eq)
      subst n
      rw [det_fin_one,submatrix_apply,he,abs_le]
      norm_num at hu
      simp only [extra,of_apply]
      split_ifs <;> constructor <;> linarith
    obtain ⟨i,k,hk⟩ := hs
    have sub (j : Fin (n+1)) (t : ℝ) (ht : -1 ≤ t) (ht' : t + 2/3 * n ≤ 5/3) :
        |(((extra t).submatrix f g).submatrix i.succAbove j.succAbove).det| ≤ 1 :=
      ih (f ∘ i.succAbove) (g ∘ j.succAbove)
        (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
        t ht ht'
    by_cases hx : ∃ j, g j = idx k
    case neg =>
      have e (j) : A i j = if g j = 3 then 1 else 0 := by
        have h : idx k ≠ g j := fun h ↦ hx ⟨j,h.symm⟩
        simp [A,extra,hk,h]
      obtain ⟨j,hj⟩ : ∃ j, ∀ l, l ≠ j → g l ≠ 3 := by
        by_cases h : ∃ j, g j = 3
        · obtain ⟨j,h⟩ := h
          exact ⟨j,fun l hl h' ↦ hl (hg (h'.trans h.symm))⟩
        exact ⟨0,fun l _ h' ↦ h ⟨l,h'⟩⟩
      exact sparse A i j (fun l h ↦ by simp [e,hj l h]) (by rw [e]; split <;> norm_num)
        (sub j q hl (by linarith))
    obtain ⟨j,hj⟩ := hx
    by_cases hy : ∃ l, g l = 3
    case neg =>
      have e (l) : A i l = if j = l then 1 else 0 := by
        have h : g l ≠ 3 := fun h ↦ hy ⟨l,h⟩
        simp [A,extra,hk,h,← hj,hg.eq_iff]
      exact sparse A i j (fun l h ↦ by simp [e,Ne.symm h]) (by simp [e])
        (sub j q hl (by linarith))
    obtain ⟨l,hL⟩ := hy
    have hlj : l ≠ j := fun he ↦ idx_ne k (hj.symm.trans (he ▸ hL))
    let B := A.updateCol l fun a ↦ A a l + (-1:ℝ) • A a j
    change |A.det| ≤ _
    rw [← det_updateCol_add_smul_self A hlj (-1:ℝ)]
    refine sparse B i j ?_ ?_ ?_
    · intro a ha
      by_cases e : a = l
      · subst a
        simp [B,A,extra,hk,hL,hj,idx_ne]
      rw [show B i a = A i a from updateCol_ne e]
      have h3 : g a ≠ 3 := fun h ↦ e (hg (h.trans hL.symm))
      have h4 : idx k ≠ g a := fun h ↦ ha (hg (h.symm.trans hj.symm))
      simp [A,extra,hk,h3,h4]
    · rw [show B i j = A i j from updateCol_ne hlj.symm]
      simp [A,extra,hk,hj,idx_ne]
    have eq : B.submatrix i.succAbove j.succAbove =
        ((extra (q+2/3)).submatrix f g).submatrix i.succAbove j.succAbove := by
      ext a b
      simp only [submatrix_apply]
      by_cases e : j.succAbove b = l
      · rw [e]
        cases ha : f (i.succAbove a) with
        | inl m =>
          have hm : idx m ≠ idx k := fun h ↦ Fin.succAbove_ne i a
            (hf (ha.trans ((congrArg Sum.inl (idx_inj h)).trans hk.symm)))
          simp [B,A,extra,ha,hL,hj,idx_ne,hm]
        | inr u =>
          simp [B,A,extra,ha,hL,hj,idx_ne,idx_four]
          ring
      have h3 : g (j.succAbove b) ≠ 3 := fun h ↦ e (hg (h.trans hL.symm))
      rw [show B (i.succAbove a) (j.succAbove b) = A _ _ from updateCol_ne e]
      cases ha : f (i.succAbove a) <;> simp [A,extra,ha,h3]
    rw [eq]
    exact sub j (q+2/3) (by linarith) (by linarith)




abbrev Pos := Fin 5 ⊕ Fin 3

def D : Matrix Pos (Fin 5) ℤ :=
  (1 : Matrix (Fin 5) (Fin 5) ℤ).fromRows (Matrix.of fun i j ↦
    (if idx i = j then 1 else 0) + (if j = 3 then 1 else 0))

def F : Matrix Unit (Fin 5) ℝ := Matrix.of fun _ ↦ ![-2/3,-2/3,-2/3,-1,-1]

def γ : Fin 5 → ℤ := ![1,1,1,0,0]

def I : Finset Pos := {.inr 0,.inr 1,.inr 2}

theorem ident (j k : Fin 5) : stacked D F (.inl (.inl j)) k = if j = k then 1 else 0 := by
  simp [stacked,realMat,D,Matrix.one_apply]

theorem minors : SquareMinorBound (stacked D F) 1 := by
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
    by_cases h : ∃ i k, f i = .inl (.inl k)
    · obtain ⟨i,k,h⟩ := h
      obtain ⟨j,hj⟩ : ∃ j, ∀ l, l ≠ j → g l ≠ k := by
        by_cases hx : ∃ j, g j = k
        · obtain ⟨j,hx⟩ := hx
          exact ⟨j,fun l hl h' ↦ hl (hg (h'.trans hx.symm))⟩
        exact ⟨0,fun l _ h' ↦ hx ⟨l,h'⟩⟩
      exact sparse _ i j (fun l hl ↦ by simp [h,ident,Ne.symm (hj l hl)])
        (by rw [submatrix_apply,h,ident]; split <;> norm_num)
        (ih (f ∘ i.succAbove) (g ∘ j.succAbove))
    let e : Fin 3 ⊕ Unit → Pos ⊕ Unit := Sum.elim (fun i ↦ .inl (.inr i)) Sum.inr
    have hx (i) : ∃ j, f i = e j := by
      rcases hi : f i with (k|k)|u
      · exact (h ⟨i,k,hi⟩).elim
      · exact ⟨.inl k,rfl⟩
      exact ⟨.inr u,rfl⟩
    choose a ha using hx
    have hin : Injective a := fun i j eq ↦ hf (by rw [ha i,ha j,eq])
    have hn := Fintype.card_le_of_injective a hin
    simp at hn
    have eq : (stacked D F).submatrix f g = (extra (-1)).submatrix a g := by
      ext i j
      rw [submatrix_apply,ha,submatrix_apply]
      cases a i with
      | inl k => simp [e,stacked,D,realMat,extra]
      | inr u => generalize g j = t; fin_cases t <;> norm_num [e,stacked,F,extra]
    rw [eq]
    exact small a g hin hg _ le_rfl (by
      have h' : ((n+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hn
      linarith)

theorem id_real (x : Fin 5 → ℝ) (j : Fin 5) : (realMat D *ᵥ x) (.inl j) = x j := by
  change (stacked D F (.inl (.inl j)) ⬝ᵥ x) = _
  simp [dotProduct,ident]

theorem rows : MassRows D F γ := by
  refine ⟨inferInstance,fun j ↦ ⟨.inl j,fun y ↦ id_real y j⟩,minors,?_,⟨0,by norm_num [γ]⟩⟩
  intro i j
  exact ⟨-1,by fin_cases j <;> norm_num [F,γ]⟩


theorem site (x : Fin 5 → ℤ) (i : Fin 3) : (D *ᵥ x) (.inr i) = x (idx i) + x 3 := by
  simp [mulVec,D,dotProduct,add_mul,Finset.sum_add_distrib]

theorem site_real (x : Fin 5 → ℝ) (i : Fin 3) :
    (realMat D *ᵥ x) (.inr i) = x (idx i) + x 3 := by
  simp [mulVec,D,realMat,dotProduct,add_mul,Finset.sum_add_distrib]

theorem cone (x : Fin 5 → ℝ) : 0 ≤ realMat D *ᵥ x ↔ 0 ≤ x := by
  constructor
  · intro h j
    exact (id_real x j) ▸ (show 0 ≤ (realMat D *ᵥ x) (.inl j) from h _)
  rintro h (j|i)
  · simpa only [Pi.zero_apply,id_real] using (show 0 ≤ x j from h j)
  simp only [Pi.zero_apply,site_real]
  exact add_nonneg (h _) (h _)



theorem ray (j : Fin 5) : PositionRay D (Pi.single j 1) := by
  apply (positionRay_iff rows.rounding).mpr
  refine ⟨fun h ↦ by simpa using congrFun h j, Nat.eq_one_of_dvd_one ?_, (cone _).mpr ?_, ?_⟩
  · simpa using (Finset.gcd_dvd (f := fun k ↦ ((Pi.single j 1 : Fin 5 → ℤ) k).natAbs) (mem_univ j))
  · intro i
    simp [Pi.single_apply]; split <;> norm_num
  intro x y hx hy he
  rw [cone] at hx hy
  refine ⟨x j,hx j,?_⟩
  funext i
  by_cases e : i = j
  · simp [e]
  have h := congrFun he i
  simp [e] at h ⊢
  linarith [show 0 ≤ x i from hx i,show 0 ≤ y i from hy i]

theorem memI (i : Pos) : i ∈ I ↔ ∃ k, i = .inr k := by
  rcases i with i|i
  · simp [I]
  fin_cases i <;> simp [I]

theorem h1 : LocalData D F γ I := by
  refine ⟨rows,?_,?_⟩
  · intro i hi
    obtain ⟨k,rfl⟩ := (memI i).mp hi
    refine ⟨_,ray (idx k),by simp [site,(idx_ne k).symm],?_⟩
    intro j hj hn
    obtain ⟨l,rfl⟩ := (memI j).mp hj
    have ne : idx l ≠ idx k := fun e ↦ hn (congrArg Sum.inr (idx_inj e))
    simp [site,(idx_ne k).symm,ne]
  intro r
  refine ⟨r 3,?_⟩
  simp [I,site,idx,γ,dotProduct,Fin.sum_univ_five]
  ring

theorem marked : Marked D I I := by
  refine ⟨by simp [I],_,ray 3,?_⟩
  apply Finset.filter_true_of_mem
  intro i hi
  obtain ⟨k,rfl⟩ := (memI i).mp hi
  simp [site,idx_ne]

theorem price (y : Fin 5 → ℝ) :
    centered F () y = 2/3 * (y 0 + y 1 + y 2) + y 3 + y 4 := by
  change -(F () ⬝ᵥ y) = _
  simp [F,dotProduct,Fin.sum_univ_five]
  ring

theorem nonnegative (y : Fin 5 → ℝ) (h : 0 ≤ y) : 0 ≤ centered F () y := by
  rw [price]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg (h _) (h _)) (h _))) (h _)) (h _)

theorem h2 : Excludes D F γ := by
  intro r h hr
  have hp (j : Fin 5) : 0 ≤ r j := by
    have ht := (h.1 (.inl j)).1
    rw [id_real,realVec_apply] at ht
    exact_mod_cast ht
  have hb : centered F () (realVec r) ≤ 1/3 := neg_le.mp (h.2 ()).1
  simp only [price,realVec_apply] at hb
  have hu : r 0 + r 1 + r 2 ≤ 0 := by
    have he : (2:ℝ) * r 0 + 2 * r 1 + 2 * r 2 ≤ 1 := by
      linarith [Int.cast_nonneg (R := ℝ) (hp 3), Int.cast_nonneg (R := ℝ) (hp 4)]
    have hz : 2 * r 0 + 2 * r 1 + 2 * r 2 ≤ 1 := by exact_mod_cast he
    omega
  simp [TargetResidue,dotProduct,γ,Fin.sum_univ_five] at hr
  have := hp 0
  have := hp 1
  have := hp 2
  omega



theorem free : Free D I (centered F ()) :=
  fun y hy ↦ nonnegative y ((cone _).mp hy.1)

theorem universal (i : Pos) : Universal D I (centered F ()) i := by
  intro r hr
  exact (centered_lift h1 hr ()).resolve_right (by
    have := nonnegative _ ((cone _).mp hr.1.nonneg)
    linarith)

theorem minimum_at_lifts (i : Pos) (hi : i ∈ I) :
    UnitMin D I (centered F ()) i (2/3) :=
  (universal_iff h1 hi free).mp (universal i)

theorem increase (i : Pos) (hi : i ∈ I) :
    ∃ x ∈ fiber D I {i}, ∃ y ∈ fiber D I {i}, centered F () x < centered F () y := by
  obtain ⟨r,hr⟩ := lift_exists h1 hi
  have hx := lift_mem h1 hr
  let z : Fin 5 → ℝ := Pi.single 4 1
  have hz : 0 ≤ z := by intro a; simp [z,Pi.single_apply]; split <;> norm_num
  refine ⟨realVec r,hx,realVec r + z,⟨?_,?_⟩,?_⟩
  · rw [mulVec_add]
    exact add_nonneg hx.1 ((cone _).mpr hz)
  · intro j hj
    rw [mulVec_add,Pi.add_apply,hx.2 j hj]
    obtain ⟨k,rfl⟩ := (memI j).mp hj
    simp [site_real,z,idx_four]
  rw [map_add]
  simp [price,z]

/-- The local hypotheses of §7 hold. A single free row hits all lifts
of the marked triple, but varies on each of its three full fibers. -/
theorem counterexample :
    LocalData D F γ I ∧ Excludes D F γ ∧ Marked D I I ∧
    Free D I (centered F ()) ∧ ∀ i ∈ I,
      Universal D I (centered F ()) i ∧ UnitMin D I (centered F ()) i (2/3) ∧
      ∃ x ∈ fiber D I {i}, ∃ y ∈ fiber D I {i}, centered F () x < centered F () y :=
  ⟨h1,h2,marked,free,fun i hi ↦ ⟨universal i,minimum_at_lifts i hi,increase i hi⟩⟩

end GroupOptimization.TrimodularIP.Issues.UnitFiber

