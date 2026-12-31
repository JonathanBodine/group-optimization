import GeneralDeltaIP.FlowPrivate.Splitting
import GroupOptimization.TU.Basic

/-! # Total unimodularity after adjoining all three terminal trace rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


open Finset PortSign Polyhedra

variable {n r : ℕ}

private def balance {J : Type} (A : Matrix (Fin r) J ℤ) : Prop :=
  ∀ b : Fin r → ℤ, (∀ i, b i = 0 ∨ b i = 1) →
    ∃ s : Fin r → ℤ, (∀ i, |s i| = b i) ∧ ∀ j, |∑ i, s i * A i j| ≤ 1

private theorem balance_iff {J : Type} [Fintype J] (A : Matrix (Fin r) J ℤ) :
    A.IsTotallyUnimodular ↔ balance A := by
  classical
  let e := (Fintype.equivFin J).symm
  let M := A.submatrix id e
  have eq : A.IsTotallyUnimodular ↔ M.IsTotallyUnimodular := by
    refine ⟨fun h ↦ h.submatrix _ _,fun h ↦ ?_⟩
    rw [show A = M.submatrix id e.symm by ext; simp [M]]
    exact h.submatrix _ _
  rw [eq]
  change TotallyUnimodular M ↔ _
  rw [(ghouilaHouri _ _ M).2]
  have splitSum (P S : Finset (Fin r)) (j : J) (s : Fin r → ℤ)
      (signs : ∀ i, s i = (if i ∈ P then 1 else 0) - (if i ∈ S \ P then 1 else 0)) :
      (∑ i, s i * A i j) = (∑ i ∈ P, A i j) - ∑ i ∈ S \ P, A i j := by
    simp only [signs,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_mem,univ_inter]
  constructor
  · intro gh b bits
    let S := univ.filter (fun i ↦ b i = 1)
    obtain ⟨P,sub,ok⟩ := gh S
    let s := fun i ↦ (if i ∈ P then (1:ℤ) else 0) - (if i ∈ S \ P then 1 else 0)
    refine ⟨s,fun i ↦ ?_,fun j ↦ ?_⟩
    · by_cases h : i ∈ P
      · have v := (mem_filter.mp (sub h)).2
        simp [s,h,v]
      · rcases bits i with w|w <;> simp [s,S,h,w]
    · rw [splitSum P S j s (fun _ ↦ rfl)]
      have h := ok (e.symm j)
      simp only [transpose_apply,M,submatrix_apply,id_eq,Equiv.apply_symm_apply,Ternary] at h
      rw [abs_le]; omega
  intro h S
  obtain ⟨s,b,ok⟩ := h (fun i ↦ if i ∈ S then 1 else 0) (fun i ↦ by split <;> simp)
  let P := S.filter fun i ↦ s i = 1
  refine ⟨P,filter_subset _ _,fun j ↦ ?_⟩
  have hs (i) : s i = (if i ∈ P then 1 else 0) - (if i ∈ S \ P then 1 else 0) := by
    have v := b i
    by_cases w : i ∈ S <;> simp [P,w,abs_eq_max_neg] at v ⊢ <;> (try split_ifs) <;> omega
  have hv := ok (e j)
  rw [splitSum P S _ s hs,abs_le] at hv
  simp only [transpose_apply,M,submatrix_apply,id_eq,Ternary]
  omega

private theorem cons_sum {J : Type} (T : Matrix (Fin r) J ℤ) (a : J → ℤ)
    (s : Fin (r+1) → ℤ) (j) :
    ∑ i, s i * append T a i j = s 0 * a j + ∑ i, s i.succ * T i j := by
  rw [Fin.sum_univ_succ]
  rfl

private def prepend (z : ℤ) (w : Fin r → ℤ) : Fin (r+1) → ℤ := Fin.cons z w

private theorem signs {T : Matrix (Fin r) (Fin n) ℤ} {a b : Fin n → ℤ}
    {t : ℕ} {u v : Fin t → ℚ} (g : PortMinor.Given T a b u v)
    (d : Fin r → ℤ) (bits : ∀ i, d i = 0 ∨ d i = 1)
    (α β : ℤ) (x : |α| ≤ 1) (y : |β| ≤ 1) (z : |α+β| ≤ 1) :
    ∃ s : Fin r → ℤ, (∀ i, |s i| = d i) ∧
      ∀ j, |α * a j + β * b j + ∑ i, s i * T i j| ≤ 1 := by
  cases g with
  | none tu _ =>
    obtain ⟨s,h,b⟩ := (balance_iff T).mp tu d bits
    exact ⟨s,h,fun j ↦ by simpa using b j⟩
  | edge a u tu _ =>
    have w : ∀ i, (prepend |α| d) i = 0 ∨ (prepend |α| d) i = 1 := by
      intro i
      cases i using Fin.cases with
      | zero => change |α| = 0 ∨ |α| = 1; have := abs_nonneg α; have := abs_nonneg β; omega
      | succ i => exact bits i
    obtain ⟨s,h,ok⟩ := (balance_iff _).mp tu _ w
    have h0 : |s 0| = |α| := h 0
    by_cases e : s 0 = α
    · refine ⟨fun i ↦ s i.succ,fun i ↦ h i.succ,fun j ↦ ?_⟩
      simpa [cons_sum,e] using ok j
    · have e' : s 0 = -α := (abs_eq_abs.mp h0).resolve_left e
      refine ⟨fun i ↦ -s i.succ,fun i ↦ by rw [abs_neg]; exact h i.succ,fun j ↦ ?_⟩
      have k := ok j
      rw [cons_sum,e',neg_mul] at k
      simp only [Pi.zero_apply,mul_zero,add_zero,neg_mul,sum_neg_distrib]
      rw [abs_le] at k ⊢
      omega
  | pair a b u v tu _ =>
    let p := prepend |α| (prepend |β| d)
    have w : ∀ i, p i = 0 ∨ p i = 1 := by
      intro i
      cases i using Fin.cases with
      | zero => change |α| = 0 ∨ |α| = 1; have := abs_nonneg α; have := abs_nonneg β; omega
      | succ i =>
        cases i using Fin.cases with
        | zero => change |β| = 0 ∨ |β| = 1; have := abs_nonneg α; have := abs_nonneg β; omega
        | succ i => exact bits i
    obtain ⟨s,h,ok⟩ := (balance_iff _).mp tu _ w
    have h0 : |s 0| = |α| := h 0
    have h1 : |s (Fin.succ 0)| = |β| := h (Fin.succ 0)
    have h2 : |s 0 + s (Fin.succ 0)| ≤ 1 := by
      have b := ok (.inr 2)
      simp [layout,portColumns,Fin.sum_univ_succ] at b
      exact b
    have main (j) : |s 0 * a j + s (Fin.succ 0) * b j +
        ∑ i, s i.succ.succ * T i j| ≤ 1 := by
      simpa only [layout,fromCols_apply_inl,twin,cons_sum,← add_assoc] using ok (.inl j)
    have either : (s 0 = α ∧ s (Fin.succ 0) = β) ∨ (s 0 = -α ∧ s (Fin.succ 0) = -β) := by
      simp only [abs_le,abs_eq_abs] at h0 h1 h2 x y z
      omega
    rcases either with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨fun i ↦ s i.succ.succ,fun i ↦ h i.succ.succ,fun j ↦ by simpa only [e,f] using main j⟩
    · refine ⟨fun i ↦ -s i.succ.succ,fun i ↦ by rw [abs_neg]; exact h i.succ.succ,fun j ↦ ?_⟩
      have k := main j
      rw [e,f,neg_mul,neg_mul] at k
      simp only [neg_mul,sum_neg_distrib]
      rw [abs_le] at k ⊢
      omega

def rows (D : Board (Fin n) r) :=
  append (append (append D.T (-D.b)) (D.b - D.a)) D.a

theorem rows_tu {D : Board (Fin n) r} (valid : D.Valid) :
    (rows D).IsTotallyUnimodular := by
  apply (balance_iff _).mpr
  intro d bits
  let i := (0 : Fin (r+3))
  let j := (Fin.succ 0 : Fin (r+3))
  let k := (Fin.succ (Fin.succ 0) : Fin (r+3))
  have a := bits i
  have b := bits j
  have c := bits k
  obtain ⟨s,h,good⟩ := signs (valid.model (0 : Fin 0 → ℚ) 0 (fun _ ↦ rfl) (fun _ ↦ rfl))
    (fun l ↦ d l.succ.succ.succ) (fun l ↦ bits _) (d i - d j) (d j - d k)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  refine ⟨prepend (d i) (prepend (d j) (prepend (d k) s)),?_,fun x ↦ ?_⟩
  · intro l
    cases l using Fin.cases with
    | zero => exact abs_of_nonneg (show 0 ≤ d i by omega)
    | succ l =>
      cases l using Fin.cases with
      | zero => exact abs_of_nonneg (show 0 ≤ d j by omega)
      | succ l =>
        cases l using Fin.cases with
        | zero => exact abs_of_nonneg (show 0 ≤ d k by omega)
        | succ l => exact h l
  · rw [rows,cons_sum,cons_sum,cons_sum]
    change |d i * D.a x + (d j * (D.b x - D.a x) + (d k * -D.b x +
      ∑ l, s l * D.T l x))| ≤ 1
    convert good x using 2
    ring

end GroupOptimization.GeneralDeltaIP.FlowPrivate
