import GeneralDeltaIP.AstraWalks.Cheap
import GeneralDeltaChallenges.AstraWalksTolls

/-! # Every returned list certifies resistance to vertex deletion -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GainGraphs Paper.S6.Tolls
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e t : ℕ} {D : GainMultidigraph (Fin n) (Fin e) G}
  {C : Fin t → SimpleCycle D} {d : Fin e → ℝ} {a : ℝ} {g c : ℕ}

theorem threshold_pos (g c r : ℕ) : 0 < detourThreshold g c (r+1) := by
  cases r <;> rw [detourThreshold] <;> omega

theorem cycleBudget_pos (g c : ℕ) : 0 < cycleBudget g c := Nat.mul_pos (by decide) (threshold_pos ..)

private theorem manySurvive (non : 0 ≤ d) (pos : 0 < a)
    (cheap : ∀ i, (C i).gain ≠ 0 ∧ ((C i).arcs.map d).sum < a)
    (h : Many C univ (c+1)) : Survives D d a g c := by
  obtain ⟨A,_,sz,sep⟩ := h
  obtain ⟨B,sub,eq⟩ := exists_subset_card_eq sz
  let S (i) := (C i).arcs.toFinset
  refine ⟨B.biUnion S,(costFamily non S B).trans ?_,fun X hx ↦ ?_⟩
  · refine le_trans (sum_le_sum (s := B) fun i _ ↦ (costList non _).trans (cheap i).2.le) ?_
    have le : c+1 ≤ weightBudget g c := by
      unfold weightBudget tolerance
      exact (Nat.le_mul_of_pos_left _ (show 0 < 3*(g*c+1) by positivity)).trans (Nat.le_add_left ..)
    rw [sum_const,nsmul_eq_mul,eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) pos.le
  have dis (i j : B) (ne : i ≠ j) (v) (l : v ∈ (C i).verts) (r : v ∈ (C j).verts) : False :=
    disjoint_left.mp (sep (sub i.property) (sub j.property) (mt Subtype.ext ne)) l r
  obtain ⟨i,m⟩ := survivesOne (fun i : B ↦ fun v ↦ v ∈ (C i).verts) dis X (by simpa [eq] using Nat.lt_succ_of_le hx)
  exact ⟨C i,(cheap i).1,disjoint_left.mpr fun {_} h ↦ m _ h,
    fun j hj ↦ mem_biUnion.mpr ⟨i,i.property,List.mem_toFinset.mpr hj⟩⟩

theorem certifies (i : Job g) (hg : 2 ≤ g) (hc : 1 ≤ c) (hn : 0 < i.n)
    {C : Fin (cycleBudget g c * i.n) → SimpleCycle i.D.D}
    (h : Thin i.D.price.val (i.a.val 0) C) : i.Robust (weightBudget g c) c := by
  let d (j) := (i.D.price.val j : ℝ)
  let a := (i.a.val 0 : ℝ)
  let w (_ : Fin (cycleBudget g c * i.n)) : ℝ := 1 / (3*i.n)
  let _ : Fintype i.G := Fintype.ofEquiv _ i.g
  have card : Fintype.card i.G ≤ g := by rw [← Fintype.card_congr i.g,Fintype.card_fin]; exact i.small
  have pos : 0 < a := by unfold a; exact_mod_cast i.pos
  have non : 0 ≤ d := fun j ↦ by
    change 0 ≤ (i.D.price.val j : ℝ)
    exact_mod_cast (show 0 ≤ i.D.price.val j from i.nonneg j)
  have cheap (j) : (C j).gain ≠ 0 ∧ ((C j).arcs.map d).sum < a := by
    have cast (l : List (Fin i.e)) : (l.map d).sum = ((l.map i.D.price.val).sum : ℝ) := by
      induction l <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,
        Rat.cast_zero,Rat.cast_add,d]
    rw [cast]
    exact ⟨(h.1 j).1,Rat.cast_lt.mpr (h.1 j).2⟩
  have vol : (detourThreshold g c (c+1) : ℝ) ≤ ∑ j, w j := by
    rw [show (∑ j, w j) = (cycleBudget g c * i.n : ℕ) • (1/(3*(i.n : ℝ))) by
      unfold w; rw [sum_const]; congr 1; simp, nsmul_eq_mul,cycleBudget]
    push_cast
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (detourThreshold g c (c+1))) (Nat.cast_nonneg i.n)]
  have cap (v) : (∑ j with v ∈ (C j).verts, w j) ≤ 1 := by
    simp only [w,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast (h.2 v).le)
  have result : Survives i.D.D d a g c := by
    rcases cheapSubgraph i.D.D d a C w g c (c+1) non pos hg card hc (by omega) le_rfl
      (fun j ↦ ⟨(cheap j).1,(cheap j).2,by unfold w; positivity⟩) vol cap with many|done
    · exact manySurvive non pos cheap many
    exact done
  obtain ⟨S,cost,ok⟩ := result
  unfold d a at cost
  exact ⟨S,by exact_mod_cast cost,ok⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
