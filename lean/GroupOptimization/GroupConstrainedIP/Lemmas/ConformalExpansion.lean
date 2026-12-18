import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitRepresentatives

/-!
# Conformal expansions

Eliminating a coordinate strictly reduces the dimension of the subspace
supported on the remaining coordinates. The same recursion keeps integral
coefficients when the starting vector is integral and circuits are ternary.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Decomposition
open Matrix Polyhedra IP Finset
open scoped Classical

variable {n : ℕ} {U : Submodule ℝ (Vec ℝ n)} {x y z : Vec ℝ n}

private def Agrees (x y : Vec ℝ n) := ∀ j, (x j = 0 → y j = 0) ∧ 0 ≤ x j * y j

private theorem Agrees.trans (h : Agrees x y) (h' : Agrees y z) : Agrees x z := by
  intro j
  refine ⟨(h' j).1 ∘ (h j).1, ?_⟩
  by_cases hy : y j = 0
  · simp [(h' j).1 hy]
  apply mul_nonneg_iff.mpr
  rcases mul_nonneg_iff.mp (h j).2 with h₁ | h₁ <;>
    rcases mul_nonneg_iff.mp (h' j).2 with h₂ | h₂ <;> grind

private def face (U : Submodule ℝ (Vec ℝ n)) (x : Vec ℝ n) : Submodule ℝ (Vec ℝ n) where
  carrier := {y | y ∈ U ∧ ∀ j, x j = 0 → y j = 0}
  zero_mem' := ⟨U.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨ha,h₁⟩ ⟨hb,h₂⟩
    exact ⟨U.add_mem ha hb, fun i hi ↦ by simp [h₁ i hi,h₂ i hi]⟩
  smul_mem' := by
    rintro a b ⟨hb,h₂⟩
    exact ⟨U.smul_mem a hb, fun i hi ↦ by simp [h₂ i hi]⟩

private def dim (U : Submodule ℝ (Vec ℝ n)) (x : Vec ℝ n) := Module.finrank ℝ (face U x)

private theorem drop_dim (hx : x ∈ U) (h : Agrees x y) {i} (hi : x i ≠ 0) (he : y i = 0) :
    dim U y < dim U x := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨fun _ hz ↦ ⟨hz.1, fun j hj ↦ hz.2 j ((h j).1 hj)⟩, ?_⟩
  intro ha
  exact hi ((ha (show x ∈ face U x from ⟨hx,fun _ ↦ id⟩)).2 i he)

private theorem peel (hn : y ≠ 0) (hs : Function.support y ⊆ Function.support x) :
    ∃ i, x i ≠ 0 ∧ y i ≠ 0 ∧
      let t := x i / y i
      (x - t • y) i = 0 ∧ Agrees x (x - t • y) := by
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hn
  let S := univ.filter fun j ↦ y j ≠ 0
  obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun i ↦ |x i / y i|)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hy := (mem_filter.mp hi).2
  have hx : x i ≠ 0 := hs (show i ∈ Function.support y from hy)
  refine ⟨i,hx,hy, by simp [div_mul_cancel₀ _ hy], fun k ↦ ?_⟩
  have hb : |x i / y i * y k| ≤ |x k| := by
    by_cases hk : y k = 0
    · simp [hk]
    have hl := hm k (mem_filter.mpr ⟨mem_univ k,hk⟩)
    rw [abs_div (x k)] at hl
    rw [abs_mul]
    exact (le_div_iff₀ (abs_pos.mpr hk)).mp hl
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  rcases le_total 0 (x k) with h | h
  · rw [abs_of_nonneg h] at hl hu
    exact ⟨fun hk ↦ by linarith, mul_nonneg h (by linarith)⟩
  · rw [abs_of_nonpos h] at hl hu
    exact ⟨fun hk ↦ by linarith, mul_nonneg_of_nonpos_of_nonpos h (by linarith)⟩

private theorem aligned_circuit {x : Vec ℝ n} (h : RepresentsSupports U) (hx : x ∈ U) (hn : x ≠ 0) :
    ∃ f, Circuit U f ∧ Agrees x (intVec ℝ f) := by
  by_cases hm : ∀ y ≠ (0 : Vec ℝ n), y ∈ U → Function.support y ⊆ Function.support x →
      Function.support y = Function.support x
  · obtain ⟨f,hf,hu,hg,hs⟩ := primitive h hx hn
    have hs' (j) : intVec ℝ f j ≠ 0 ↔ f j ≠ 0 := by simp [intVec]
    have he : Function.support (intVec ℝ f) = Function.support f := Set.ext fun j ↦ hs' j
    have hn' : intVec ℝ f ≠ 0 := by
      obtain ⟨j,hj⟩ : ∃ j, f j ≠ 0 := Function.ne_iff.mp hf
      exact fun h₀ ↦ (hs' j).mpr hj (congrFun h₀ j)
    have hfull := hm _ hn' hu (he ▸ hs)
    have hfx : Function.support f = Function.support x := he.symm.trans hfull
    obtain ⟨i,hi,hfi,hzero,ha⟩ := peel hn' (he ▸ hs)
    let a := x i / intVec ℝ f i
    have hrep : x = a • intVec ℝ f := by
      apply sub_eq_zero.mp
      by_contra hh
      have hsu := hm _ hh (U.sub_mem hx (U.smul_mem a hu))
        (fun j hj hj' ↦ hj ((ha j).1 hj'))
      exact (hsu.symm ▸ (show i ∈ Function.support x from hi) :
        i ∈ Function.support (x-a • intVec ℝ f)) hzero
    have hc : Circuit U f := ⟨hf,hu,hg,by rw [hfx]; exact hm⟩
    rcases le_total 0 a with hp | hp
    · refine ⟨f,hc,fun j ↦ ⟨fun hj ↦ by
          by_contra hh
          exact (hs ((hs' j).mp hh)) hj, ?_⟩⟩
      rw [hrep,Pi.smul_apply,smul_eq_mul,mul_assoc]
      exact mul_nonneg hp (mul_self_nonneg _)
    · have he' : intVec ℝ (-f) = -(intVec ℝ f) := by ext j; simp [intVec]
      refine ⟨-f, ⟨neg_ne_zero.mpr hf,by rw [he']; exact U.neg_mem hu,by simpa using hg,?_⟩,?_⟩
      · rw [Function.support_neg,hfx]
        exact hm
      · rw [he']
        intro j
        refine ⟨fun hj ↦ ?_, ?_⟩
        · simp only [Pi.neg_apply,neg_eq_zero]
          by_contra hh
          exact (hs ((hs' j).mp hh)) hj
        · rw [hrep,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,mul_neg,mul_assoc]
          exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hp (mul_self_nonneg _))
  · push Not at hm
    obtain ⟨y,hy,hu,hs,hne⟩ := hm
    obtain ⟨i,hi,_,he,ha⟩ := peel hy hs
    let a := x i / y i
    have hz : x - a • y ≠ 0 := by
      intro h₀
      apply hne
      exact hs.antisymm fun j hj hj' ↦ hj (by
        change y j = 0 at hj'
        rw [sub_eq_zero.mp h₀,Pi.smul_apply,hj',smul_zero])
    have hlt := drop_dim hx ha hi he
    obtain ⟨f,hf,hz'⟩ := aligned_circuit h (U.sub_mem hx (U.smul_mem a hu)) hz
    exact ⟨f,hf,ha.trans hz'⟩
termination_by dim U x
decreasing_by exact hlt

private def Small (U : Submodule ℝ (Vec ℝ n)) := ∀ f, Circuit U f → ∀ j, |f j| ≤ 1

private theorem expand {x : Vec ℝ n} (h : RepresentsSupports U) (hx : x ∈ U) :
    ∃ k ≤ dim U x, ∃ (f : Fin k → Vec ℤ n) (a : Vec ℝ k),
      (∀ i, Circuit U (f i) ∧ Agrees x (intVec ℝ (f i))) ∧
      x = ∑ i, a i • intVec ℝ (f i) ∧ (∀ i, 0 < a i) ∧
      (Small U → (∃ z, x = intVec ℝ z) → ∀ i, ∃ m : ℕ, a i = m) := by
  by_cases hn : x = 0
  · exact ⟨0,Nat.zero_le _,Fin.elim0,Fin.elim0,(fun i ↦ Fin.elim0 i),by simp [hn], (fun i ↦ Fin.elim0 i),
      fun _ _ i ↦ Fin.elim0 i⟩
  obtain ⟨v,hv,ha⟩ := aligned_circuit h hx hn
  have hv' : intVec ℝ v ≠ 0 := by
    intro he
    apply hv.1
    ext i
    exact_mod_cast (show (v i : ℝ) = 0 from congrFun he i)
  obtain ⟨i,hi,hvi,hzero,halign⟩ := peel hv' (x := x) (fun j hj he ↦ hj ((ha j).1 he))
  let t := x i / intVec ℝ v i
  have ht : 0 < t := by
    have hp := lt_of_le_of_ne (ha i).2 (Ne.symm (mul_ne_zero hi hvi))
    rcases mul_pos_iff.mp hp with h|h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  have hlt := drop_dim hx halign hi hzero
  obtain ⟨k,hk,f,a,hf,he,hp,hi'⟩ := expand h (U.sub_mem hx (U.smul_mem t hv.2.1))
  refine ⟨k+1,lt_of_le_of_lt hk hlt,Fin.cons v f,Fin.cons t a,?_,?_,?_,?_⟩
  · intro b
    cases b using Fin.cases with
    | zero => exact ⟨hv,ha⟩
    | succ j => exact ⟨(hf j).1,halign.trans (hf j).2⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ, ← he, add_sub_cancel]
  · intro b
    cases b using Fin.cases with
    | zero => exact ht
    | succ j => exact hp j
  · rintro hs ⟨z,rfl⟩
    have hu := abs_le.mp (hs _ hv i)
    have hne : v i ≠ 0 := by simpa [intVec] using hvi
    have ht' : ∃ m : ℕ, t = m := by
      have hpos := ht
      dsimp [t,intVec] at hpos ⊢
      rcases (show v i = 1 ∨ v i = -1 by omega) with h|h
      · rw [h] at hpos ⊢
        norm_num at hpos ⊢
        exact ⟨(z i).toNat,by exact_mod_cast (show z i = ((z i).toNat : ℤ) by omega)⟩
      · rw [h] at hpos ⊢
        simp only [Int.cast_neg, Int.cast_one, div_neg, div_one, neg_pos, Int.cast_lt_zero] at hpos ⊢
        exact ⟨(-z i).toNat,by exact_mod_cast (show -z i = ((-z i).toNat : ℤ) by omega)⟩
    obtain ⟨m,hm⟩ := ht'
    intro b
    cases b using Fin.cases with
    | zero => exact ⟨m,hm⟩
    | succ j =>
      refine hi' hs ⟨z - (m : ℤ) • v, ?_⟩ j
      rw [hm]
      ext j
      simp [intVec]
termination_by dim U x
decreasing_by exact hlt

private theorem actual {k : ℕ} {f : Fin k → Vec ℤ n} {a : Vec ℝ k}
    (hf : ∀ i, Circuit U (f i) ∧ Agrees x (intVec ℝ (f i)))
    (he : x = ∑ i, a i • intVec ℝ (f i)) : Expansion U x f a := by
  refine ⟨fun i ↦ ⟨(hf i).1, fun j ↦ ?_⟩, he⟩
  simpa only [intVec,Int.cast_eq_zero] using (hf i).2 j

private theorem upper (U : Submodule ℝ (Vec ℝ n)) (x : Vec ℝ n) :
    dim U x ≤ Module.finrank ℝ U :=
  Submodule.finrank_mono (show face U x ≤ U from fun _ h ↦ h.1)

theorem real_expansion (h : RepresentsSupports U) (x : Vec ℝ n) (hx : x ∈ U) :
    ∃ k ≤ Module.finrank ℝ U, ∃ (f : Fin k → Vec ℤ n) (a : Vec ℝ k),
      Expansion U x f a ∧ ∀ i, 0 < a i := by
  obtain ⟨k,hk,f,a,hf,he,hp,_⟩ := expand h hx
  exact ⟨k,hk.trans (upper U x),f,a,actual hf he,hp⟩

theorem int_expansion {p : ℕ} {T : Mat ℤ p n} (ht : TotallyUnimodular T)
    (z : Vec ℤ n) (hz : intVec ℝ z ∈ kernel T) :
    ∃ k ≤ Module.finrank ℝ (kernel T), ∃ (f : Fin k → Vec ℤ n) (a : Vec ℕ k),
      Expansion (kernel T) (intVec ℝ z) f (fun i ↦ a i) ∧ ∀ i, 0 < a i := by
  obtain ⟨k,hk,f,a,hf,he,hp,hi⟩ := expand (of_kernel T) hz
  choose m hm using hi (fun _ h ↦ ternary ht h) ⟨z,rfl⟩
  refine ⟨k,hk.trans (upper _ _),f,m,actual hf ?_, fun i ↦ ?_⟩
  · simpa only [hm] using he
  · have := hp i
    rw [hm] at this
    exact_mod_cast this

end GroupOptimization.GroupConstrainedIP.Decomposition

namespace GroupOptimization.GroupConstrainedIP
open Matrix Polyhedra IP

/-- Lemma 2.2 (Conformal decomposition). Every vector in a rational subspace U is a
conformal sum of at most dim U circuits with positive weights. In a TU kernel circuit
entries are zero or ±1 and integral vectors admit integral weights. -/
theorem conformalDecomposition :
    ∀ (n : ℕ) (U : Submodule ℝ (Vec ℝ n)), RationalSpace U →
    (∀ x ∈ U, ∃ k ≤ Module.finrank ℝ U, ∃ (f : Fin k → Vec ℤ n) (a : Vec ℝ k),
      Expansion U x f a ∧ ∀ i, 0 < a i) ∧
    ∀ (p : ℕ) (T : Mat ℤ p n), TotallyUnimodular T → U = kernel T →
      (∀ f, Circuit U f → ∀ j, |f j| ≤ 1) ∧
      ∀ z : Vec ℤ n, intVec ℝ z ∈ U → ∃ k ≤ Module.finrank ℝ U,
        ∃ (f : Fin k → Vec ℤ n) (a : Vec ℕ k),
          Expansion U (intVec ℝ z) f (fun i ↦ a i) ∧ ∀ i, 0 < a i := by
  intro n U hU
  refine ⟨Decomposition.real_expansion (Decomposition.of_columns hU), ?_⟩
  rintro p T ht rfl
  exact ⟨fun _ hc ↦ Decomposition.ternary ht hc, Decomposition.int_expansion ht⟩

end GroupOptimization.GroupConstrainedIP
