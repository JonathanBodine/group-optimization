import GroupOptimization.GroupConstrainedIP.Lemmas.DetectingRows

/-!
# Conformal length and activity in a normalized prefix

At each step the previous mass bound controls the extra row on each
atom. The new weight bound then follows by grouping the earlier atoms.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Stages
open Polyhedra Matrix Finset IP OrderedRow Circuits
open scoped Classical

variable {p n k D : ℕ} {T : Mat ℤ p n} {w : Fin k → OrderedRow n}

theorem computable_length : Computable (fun z : ℕ × ℕ ↦ Λ z.1 z.2) := by
  let g := fun (d : ℕ) (p : ℕ × ℕ) ↦ 1 + (p.2 - 1 + 2*d^2*p.2)*(2*d^2*p.2+1)
  have hg : Primrec₂ g := by
    unfold Primrec₂ g
    simp only [sq]
    have ha : Primrec (fun x : ℕ × ℕ × ℕ ↦ x.2.2) := Primrec.snd.comp Primrec.snd
    have hb : Primrec (fun x : ℕ × ℕ × ℕ ↦ 2*(x.1*x.1)*x.2.2) :=
      Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst)) ha
    exact Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_sub.comp ha (Primrec.const 1)) hb)
      (Primrec.nat_add.comp hb (Primrec.const 1)))
  have hp := Primrec.nat_rec (Primrec.const 1) hg
  apply Primrec.to_comp
  apply Primrec.of_eq hp
  rintro ⟨d,j⟩
  change Nat.rec (motive := fun _ ↦ ℕ) 1 (fun i a ↦ g d (i,a)) j = Λ d j
  induction j with
  | zero => rfl
  | succ j ih => simp [Λ,g,ih]

theorem positive_length (D j) : 0 < Λ D j := by
  cases j <;> simp [Λ]

theorem mem_prefix {h : Vec ℤ n} {j : ℕ} {hj : j ≤ k} :
    h ∈ moves (H T w j hj) ↔ T *ᵥ h = 0 ∧ ∀ i : Fin k, i.val < j → (w i).w ⬝ᵥ h = 0 := by
  change H T w j hj *ᵥ h = 0 ↔ _
  constructor
  · intro hh
    exact ⟨funext fun i ↦ congrFun hh (.inl i),fun i hi ↦ congrFun hh (.inr ⟨i.val,hi⟩)⟩
  · rintro ⟨hh,hr⟩
    funext i
    cases i with
    | inl i => exact congrFun hh i
    | inr i => exact hr (i.castLE hj) i.isLt

theorem next_kernel (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (i : Fin k) :
    moves (H T w (i.val+1) i.isLt) =
      moves (H T w i.val i.isLt.le) ⊓ (rowMap (w i).w).ker := by
  ext h
  rw [mem_prefix,AddSubgroup.mem_inf,mem_prefix]
  constructor
  · rintro ⟨hh,hr⟩
    exact ⟨⟨hh,fun a ha ↦ hr a (by omega)⟩,hr i (by omega)⟩
  rintro ⟨⟨hh,hr⟩,hi⟩
  refine ⟨hh,fun a ha ↦ ?_⟩
  by_cases he : a = i
  · subst a; exact hi
  exact hr a (by omega)

theorem length_of_detection (ht : TotallyUnimodular T) {j : ℕ} {hj : j ≤ k}
    (hd : Detection T (moves (H T w j hj)) (Λ D j - 1)) :
    LengthBound (H T w j hj) (Λ D j) := by
  intro h hh l f a he ha
  have hle : moves (H T w j hj) ≤ moves T := fun _ hm ↦ (mem_prefix.mp hm).1
  have hb := hd.mass ht hle (graver_iff.mp hh) (v := f) (fun i ↦
    ⟨moved.mp (he.1 i).1.2.1,(he.1 i).1.1,fun t ↦ ?_⟩) ha he.2.symm
  · rw [Nat.sub_add_cancel (positive_length D j)] at hb
    exact hb
  obtain ⟨hz,hs⟩ := (he.1 i).2 t
  refine ⟨fun ht ↦ ?_,?_⟩
  · exact Int.cast_eq_zero.mpr (hz ht)
  rw [mul_comm]
  exact hs

theorem gain (hw : Normalized T w D) (i : Fin k)
    (hl : LengthBound (H T w i.val i.isLt.le) (Λ D i.val)) :
    Gain (moves (H T w i.val i.isLt.le)) (w i).w (D^2 * Λ D i.val) := by
  intro h hh
  let M := H T w i.val i.isLt.le
  obtain ⟨l,_,f,a,he,ha⟩ := (conformalDecomposition _ _ (of_matrix M).rational).1 (intVec ℝ h) (moved.mpr hh.mem)
  have hm := hl h (graver_iff.mpr hh) l f a he (fun j ↦ (ha j).le)
  let u := (w i).w
  have cast (z : Vec ℤ n) : intVec ℝ u ⬝ᵥ intVec ℝ z = ((u ⬝ᵥ z : ℤ) : ℝ) := by
    simp [intVec,dotProduct]
  have hn : |intVec ℝ u ⬝ᵥ intVec ℝ h| ≤ (↑(D^2) : ℝ) * (Λ D i.val : ℝ) := by
    rw [he.2,dotProduct_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have hb : |u ⬝ᵥ f j| ≤ ((D^2 : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr ((hw.2 i).2.2 _ (he.1 j).1)
    rw [dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg (ha j).le,cast,mul_comm (a j)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (ha j).le
  rw [cast] at hn
  exact_mod_cast hn

theorem detection (hw : Normalized T w D) (j) (hj : j ≤ k) :
    Detection T (moves (H T w j hj)) (Λ D j - 1) := by
  induction j with
  | zero =>
    have eq : moves (H T w 0 hj) = moves T := by
      ext h
      simp only [mem_prefix,not_lt_zero,false_implies,implies_true,and_true]
      rfl
    rw [eq]
    exact detection_zero T
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    have hd := ih i.isLt.le
    have hg := gain hw i (length_of_detection hw.1.1 hd)
    rw [next_kernel T w i]
    convert hd.step hw.1.1 hg using 1
    simp [Λ,spend,i,Nat.add_comm 1,← mul_assoc]

end GroupOptimization.GroupConstrainedIP.Stages
