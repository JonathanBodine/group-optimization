import GeneralDeltaChallenges.AstraWalksConsume
import GeneralDeltaIP.AstraWalks.SelectedHeads

/-! # Advancing the cursors and preserving all budgets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable {P : Family n k C} {A : Config n k} {s : Fin k → ℚ}
    {i j l : Fin k} {v x y : Fin n} {t q : ℕ}

theorem stop_info (u : i ∈ picked P A s j) :
    A.cur i ≤ stop P A s j i ∧ stop P A s j i ≤ P.last i + 1 ∧
      (stop P A s j i ≤ P.last i → P.x i (stop P A s j i) ∉ region P A s j) := by
  let L := {t | A.cur i ≤ t ∧ (P.last i < t ∨ P.x i t ∉ region P A s j)}
  have m : P.last i+1 ∈ L :=
    ⟨Nat.le_succ_of_le (in_picked.mp u).1,Or.inl (Nat.lt_succ_self _)⟩
  have p := Nat.sInf_mem (s := L) ⟨_,m⟩
  exact ⟨p.1,Nat.sInf_le m,fun g ↦ p.2.resolve_left (not_lt_of_ge g)⟩

theorem before_stop (h : Choice P A s j) (p : position P A i t) :
    t < stop P A s j i ↔ P.x i t ∈ region P A s j := by
  constructor
  · intro l
    by_contra m
    exact (not_le_of_gt l) (Nat.sInf_le (s := {t | A.cur i ≤ t ∧
      (P.last i < t ∨ P.x i t ∉ region P A s j)}) ⟨p.1,Or.inr m⟩)
  intro m
  obtain ⟨u,q⟩ := h.initial p m
  have z := stop_info u
  exact lt_of_not_ge fun e ↦ z.2.2 (e.trans p.2) (q _ z.1 e)

theorem updated_head (u : i ∈ picked P A s j) :
    head P (update P A s j) i = newHead P A s j i := by simp [head,newHead,update,u]

theorem retained_head (u : i ∉ picked P A s j) :
    head P (update P A s j) i = head P A i := by simp [head,update,u]

theorem cur_mono (P : Family n k C) (A : Config n k) (s : Fin k → ℚ) (j i : Fin k) :
    A.cur i ≤ (update P A s j).cur i := by
  simp only [update]
  split
  next m => exact (stop_info m).1
  exact le_rfl

theorem outside (u : active P (update P A s j) i) :
    head P (update P A s j) i ∉ region P A s j := by
  have a : active P A i := (cur_mono ..).trans u
  by_cases m : i ∈ picked P A s j
  · have g : stop P A s j i ≤ P.last i := by simpa [active,update,m] using u
    rw [updated_head m,newHead,min_eq_left g]
    exact (stop_info m).2.2 g
  rw [retained_head m]
  exact fun e ↦ m (in_picked.mpr ⟨a,e⟩)

theorem changed (u : active P (update P A s j) i) :
    (update P A s j).budget i = A.budget i -
      rho P (head P A i) (head P (update P A s j) i) := by
  by_cases m : i ∈ picked P A s j
  · have g : stop P A s j i ≤ P.last i := by simpa [active,update,m] using u
    rw [updated_head m]
    simp [update,m,g]
  rw [retained_head m]
  simp [update,m]

theorem enough (g : Invariant P A) (u : active P (update P A s j) i) :
    P.psi i ((update P A s j).cur i) ≤ (update P A s j).budget i := by
  have a : active P A i := (cur_mono ..).trans u
  rw [changed u,current_head a,current_head u]
  linarith [g.enough i a,P.along (i := i) (cur_mono P A s j i) u]

theorem prices (g : Invariant P A) (s : Fin k → ℚ) (j i : Fin k) :
    0 ≤ (update P A s j).budget i ∧ (update P A s j).budget i ≤ a C ∧
    Grid C n ((update P A s j).budget i) := by
  by_cases u : active P (update P A s j) i
  · have z := (P.nonneg _ _ u).trans (enough g u)
    rw [changed u] at z ⊢
    obtain ⟨_,hi,grid⟩ := g.budgets i
    exact ⟨z,(sub_le_self _ (P.nonnegative _ _)).trans hi,
      grid.sub (P.grid (by linarith [P.small.2]))⟩
  by_cases m : i ∈ picked P A s j
  · simp only [active,update,m,ite_true] at u
    simp only [update,m,u,ite_true,ite_false]
    exact ⟨le_rfl,P.small.1.le,grid_zero⟩
  simpa [update,m] using g.budgets i

theorem region_valid (h : Choice P A s j) : ValidBan P (region P A s j) := by
  let B i := ball P A i (s i)
  right
  refine ⟨(profile P A s j).image B,card_image_le.trans (by simpa using card_le_univ (profile P A s j)),?_,fun x ↦ ?_⟩
  · intro Y m
    obtain ⟨i,l,rfl⟩ := mem_image.mp m
    have e := h.good i (in_profile.mp l).1
    exact ⟨_,_,e.grid,e.bounds.1,e.bounds.2,e.exact⟩
  simp only [in_region,forall_mem_image,B]

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
