import GeneralDeltaIP.AstraWalks.Heavy

/-! # Aggregate load and volume of paired contacts -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairing

open Finset Graphic.Grid GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e t : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G} {C : Fin t → SimpleCycle D}
  {w : Fin t → ℝ} {d : Fin e → ℝ} {a : ℝ} {U : Finset (Fin t)}

theorem coupling (h : Supply C w d a) {p k : ℝ} (link : Linked C w U p)
    {A B : Finset (Fin t)} (au : A ⊆ U) (bu : B ⊆ U) (sep : Disjoint A B)
    (ha : p + k ≤ ∑ i ∈ A, w i) (hb : p + k ≤ ∑ i ∈ B, w i) :
    ∃ (M : Finset (Fin (t*t))) (z : Fin (t*t) → ℝ), k ≤ ∑ l ∈ M, z l ∧
      (∀ l ∈ M, 0 < z l ∧ row l ∈ A ∧ col l ∈ B ∧
        ¬Disjoint (C (row l)).verts (C (col l)).verts) ∧
      ∀ v, (∑ l ∈ M, if v ∈ (C (row l)).verts ∨ v ∈ (C (col l)).verts then z l else 0) ≤ 1 := by
  let R (l : Fin (t*t)) := row l ∈ A ∧ col l ∈ B ∧
    ¬Disjoint (C (row l)).verts (C (col l)).verts
  have valid : Valid w R := by
    refine ⟨fun i ↦ ⟨(h.mass i).le,h.mass_le i⟩,fun l hl e ↦ ?_⟩
    exact disjoint_left.mp sep hl.1 (e.symm ▸ hl.2.1)
  let z := matched w R
  let M := univ.filter fun l ↦ 0 < z l
  have ok (l) (hl : l ∈ M) : 0 < z l ∧ R l := by
    have hz := (mem_filter.mp hl).2
    refine ⟨hz,?_⟩
    by_contra no
    simp [z,matched,amount,no] at hz
  have outside (l) (hl : l ∉ M) : z l = 0 :=
    le_antisymm (le_of_not_gt fun gt ↦ hl (mem_filter.mpr ⟨mem_univ _,gt⟩)) (valid.nonneg l)
  let r := finalMass w R
  have nn (i) : 0 ≤ r i := valid.bounds _ _
  have le (i) : r i ≤ w i := valid.down i (Nat.zero_le _)
  have budget (f : Fin t → ℝ) :
      ∑ l ∈ M, z l * (f (row l) + f (col l)) = ∑ i, (w i - r i) * f i := by
    exact (sum_subset (subset_univ _) (fun l _ hl ↦ by rw [outside l hl,zero_mul])).trans
      (account w R f)
  refine ⟨M,z,?_,ok,?_⟩
  · by_contra! low
    let live (S : Finset (Fin t)) := S.filter fun i ↦ 0 < r i
    have heavy (S : Finset (Fin t)) (big : p + k ≤ ∑ i ∈ S, w i)
        (split : ∀ l, R l → (row l ∈ S ∧ col l ∉ S) ∨ (col l ∈ S ∧ row l ∉ S)) :
        p ≤ ∑ i ∈ live S, w i := by
      have eq : ∑ l ∈ M, z l = ∑ i ∈ S, (w i - r i) := by
        have b := budget (fun i ↦ if i ∈ S then 1 else 0)
        simp only [mul_ite,mul_one,mul_zero,← sum_filter] at b
        rw [show univ.filter (fun i ↦ i ∈ S) = S by ext; simp] at b
        refine Eq.trans (sum_congr rfl fun l hl ↦ ?_) b
        rcases split l (ok l hl).2 with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
      have keep : (∑ i ∈ S, r i) ≤ ∑ i ∈ live S, w i := by
        unfold live
        rw [sum_filter]
        refine sum_le_sum fun i _ ↦ ?_
        split
        · exact le i
        exact le_of_not_gt (by assumption)
      rw [sum_sub_distrib] at eq
      linarith
    apply link (live A) ((filter_subset _ _).trans au) (live B) ((filter_subset _ _).trans bu)
      (heavy A ha (fun _ l ↦ .inl ⟨l.1,disjoint_right.mp sep l.2.1⟩))
      (heavy B hb (fun _ l ↦ .inr ⟨l.2.1,disjoint_left.mp sep l.1⟩))
    intro i hi j hj
    by_contra bad
    have pair : R (pack i j) := by
      simpa [R] using And.intro (mem_filter.mp hi).1 (And.intro (mem_filter.mp hj).1 bad)
    apply valid.exhausted _ pair
    simpa [r] using And.intro (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro v
  let f (i : Fin t) : ℝ := if v ∈ (C i).verts then 1 else 0
  refine le_trans ?_ ((budget f).le.trans ?_)
  · refine sum_le_sum fun l hl ↦ ?_
    have := (ok l hl).1
    unfold f
    split_ifs <;> first | linarith | tauto
  have b := h.load v
  rw [sum_filter] at b
  refine le_trans (sum_le_sum fun i _ ↦ ?_) b
  unfold f
  split <;> simp [nn]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairing
