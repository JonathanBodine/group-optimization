import TrimodularIP.Caps.Bound

/-! # Hit slacks and the one-third point of a cap triple -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

open GroupOptimization.TrimodularIP.Positive

variable [Fintype κ] {h : LocalData D F γ I} {p i j k : ι} {q : Index ι κ → ℤ}
  {μ v : Fin n → ℝ}


/-- A hit certificate gives the exact slack also for a subset of its
hit set. Add the omitted positions as nonnegative physical slacks. -/
theorem hitSlack (hs : Hit h S) :
    ∃ q : Index ι κ → ℤ, 0 ≤ q ∧ ∀ y, slack D F q y = (1 + wt D I y)/3 - wt D S y := by
  obtain ⟨hs,q,hq,hb,he⟩ := (hit_def h S).mp hs
  let b := fun i ↦ if i ∈ I ∧ i ∉ S ∧ normal h q i = 2/3 then (1:ℤ) else 0
  have hn : 0 ≤ b := fun i ↦ by change (0:ℤ) ≤ b i; unfold b; split <;> omega
  refine ⟨q + low κ b,add_nonneg hq.2 (low_nn κ hn),fun y ↦ ?_⟩
  rw [slack,beta_add,low_beta,hb,add_zero,Sites.Projection.read_add,low_read,← normal_read h hq,
    ← sub_eq_add_neg,← sub_dotProduct,wt_eval,wt_eval]
  have ht : (normal h q - realVec b) ⬝ᵥ (realMat D *ᵥ y) =
      (∑ i ∈ S, (realMat D *ᵥ y) i) - (∑ i ∈ I, (realMat D *ᵥ y) i)/3 := by
    have hf : I.filter (· ∈ S) = S := by ext; simp; exact fun h ↦ hs h
    unfold dotProduct
    rw [← sum_subset (subset_univ I) (fun i _ hi ↦ by simp [normal,b,hi]),
      ← hf,sum_filter,Finset.sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    by_cases hm : i ∈ S
    · simp [b,hi,hm,he _ hm];ring
    rcases normal_hit h hq hb hi with e|e <;> norm_num [b,hi,hm,e] <;> ring
  rw [ht]
  ring

theorem hitBound (hs : Hit h S) (hy : InQ3 D F y) : 3 * wt D S y ≤ 1 + wt D I y := by
  obtain ⟨q,hq,he⟩ := hitSlack hs
  have ht := slack_nn hq hy
  rw [he] at ht
  linarith

theorem tripleFeasible (h : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ht : ¬ Hit h {i,j,k}) :
    Feasible D F I ((1/3:ℝ) • bit {i,j,k}) := by
  rw [feasible_iff h]
  intro q hq
  rw [dotProduct_smul,smul_eq_mul,threeDot _ hij hik hjk]
  rcases levels h hq ⟨i,hi⟩ with hb|hb|hb|hb
  · linarith [normal_zero h hq hb i,normal_zero h hq hb j,normal_zero h hq hb k]
  · have he (a) (ha : a ∈ I) : normal h q a ≤ 2/3 := by
      rcases normal_hit h hq hb ha with e|e <;> linarith
    rcases normal_hit h hq hb hi with ei|ei
    · rcases normal_hit h hq hb hj with ej|ej
      · rcases normal_hit h hq hb hk with ek|ek
        · exact (ht ((hitSet_hit h hq hb).mono (insert_subset (mem_filter.mpr ⟨hi,ei⟩)
            (insert_subset (mem_filter.mpr ⟨hj,ej⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hk,ek⟩)))))).elim
        linarith
      linarith [he _ hk]
    linarith [he _ hj,he _ hk]
  · have he (a) (ha : a ∈ I) : normal h q a ≤ 1/3 := by
      rw [normal_in _ _ ha];exact two_thirds h hq hb _
    linarith [he _ hi,he _ hj,he _ hk]
  linarith [(abs_le.mp (normal_bound h hq i)).2,(abs_le.mp (normal_bound h hq j)).2,
    (abs_le.mp (normal_bound h hq k)).2]

omit [Fintype ι] in
theorem wtTriple (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hz : ∀ l ∈ I, l ∉ ({i,j,k} : Finset ι) → (realMat D *ᵥ x) l = 0) :
    wt D I x = (realMat D *ᵥ x) i + ((realMat D *ᵥ x) j + (realMat D *ᵥ x) k) := by
  have hs : ({i,j,k} : Finset ι) ⊆ I := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  rw [wt_eval,← sum_subset hs hz]
  simp [hij,hik,hjk]

theorem tripleProjected (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Hit h {i,j}) (b : Hit h {i,k}) (c : Hit h {j,k}) :
    ProjectedVertex D F Set.univ I ((1/3:ℝ) • bit {i,j,k}) := by
  intro x y hx hy _ _ he
  have hz (l) (hl : l ∈ I) (hn : l ∉ ({i,j,k} : Finset ι)) :
      (realMat D *ᵥ x) l = 0 ∧ (realMat D *ᵥ y) l = 0 := by
    have e := he l hl
    simp only [Pi.smul_apply,bit,ite_eq_right hn,smul_eq_mul,mul_zero] at e
    constructor <;> linarith [(hx.1 l).1,(hy.1 l).1]
  have wx := wtTriple hi hj hk hij hik hjk (fun l hl hn ↦ (hz l hl hn).1)
  have wy := wtTriple hi hj hk hij hik hjk (fun l hl hn ↦ (hz l hl hn).2)
  have e := he i hi
  have f := he j hj
  have g := he k hk
  simp [bit] at e f g
  have bound {s t : ι} (hst : s ≠ t) (hat : Hit h {s,t})
      (es : (realMat D *ᵥ x) s + (realMat D *ᵥ y) s = 2/3)
      (et : (realMat D *ᵥ x) t + (realMat D *ᵥ y) t = 2/3) :
      3 * ((realMat D *ᵥ x) s + (realMat D *ᵥ x) t) = 1 + wt D I x := by
    have ax := hitBound hat hx
    have ay := hitBound hat hy
    rw [wt_eval,sum_pair hst] at ax ay
    linarith
  have u := bound hij a (by linarith) (by linarith)
  have v := bound hik b (by linarith) (by linarith)
  have w := bound hjk c (by linarith) (by linarith)
  intro l hl
  by_cases hn : l ∈ ({i,j,k} : Finset ι)
  · simp at hn
    rcases hn with rfl|rfl|rfl <;> simp [bit] <;> linarith
  simp only [Pi.smul_apply,bit,ite_eq_right hn,smul_eq_mul,mul_zero]
  exact (hz _ hl hn).1

omit [Fintype ι] in
theorem wtOverTriple (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : I ⊆ S) (hv : Over D S v ((1/3:ℝ) • bit {i,j,k})) :
    wt D I v = 1 := by
  rw [wtTriple hi hj hk hij hik hjk (fun l hl hn ↦ by
    rw [hv l (hs hl)]; simp only [Pi.smul_apply,bit,ite_eq_right hn,smul_eq_mul,mul_zero]),
    hv i (hs hi),hv j (hs hj),hv k (hs hk)]
  norm_num [bit]

theorem tripleVertex (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Hit h {i,j}) (b : Hit h {i,k}) (c : Hit h {j,k}) (ht : ¬ Hit h {i,j,k}) :
    ∃ v, Vertex D F v ∧ Over D I v ((1/3:ℝ) • bit {i,j,k}) ∧ wt D I v = 1 ∧
      Chart D F γ v 3 := by
  obtain ⟨v,hv,ho⟩ := project_vertex h (tripleFeasible h hi hj hk hij hik hjk ht)
    (tripleProjected hi hj hk hij hik hjk a b c)
  have hw := wtOverTriple hi hj hk hij hik hjk (Subset.refl _) ho
  exact ⟨_,hv,ho,hw,anchor_chart h hv hw⟩

end GroupOptimization.TrimodularIP.Caps
