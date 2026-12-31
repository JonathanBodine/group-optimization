import GeneralDeltaChallenges.PatchworkRow
import GeneralDeltaIP.TrackWall.Results

/-! # A row of separated square neighborhoods and the owners of path ends -/

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Subdivision Tracks Wall PortCut

theorem place : Place := by
  intro r k a b s m fits large
  let n := s / units k m
  have positive : 0 < units k m := by unfold units; positivity
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le positive).mpr
    ((Nat.mul_le_mul_right _ (show 1 ≤ 2 by decide)).trans large)
  have bound : units k m * n ≤ s := Nat.mul_div_le _ _
  have size : s ≤ 2 * units k m * n := by
    have low : units k m ≤ units k m * n := by simpa using Nat.mul_le_mul_left _ hn
    have rem := Nat.mod_lt s positive
    have eq : s % units k m + units k m * n = s := Nat.mod_add_div _ _
    rw [mul_assoc]
    omega
  let w := (4*k+20)*n
  let x (i : Fin m) := a+k+5 + i.val*w
  have budget : (m+1)*w ≤ s := by simpa only [units,mul_assoc] using bound
  have width : n + 3*(k+5) ≤ w := by
    have h := Nat.mul_le_mul_left (4*k+19) hn
    have eq : w = (4*k+19)*n+n := by unfold w; ring
    omega
  have step (i j : Fin m) (lt : i < j) : x i + w ≤ x j := by
    have le := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from lt)
    rw [Nat.add_mul,one_mul] at le
    unfold x
    omega
  refine ⟨x,b+k+5,n,hn,size,?_,?_⟩
  · intro i
    have le := (Nat.mul_le_mul_right w (show i.val+1 ≤ m+1 by omega)).trans budget
    rw [Nat.add_mul,one_mul] at le
    have lower : a+k+5 ≤ x i := Nat.le_add_right _ _
    have upper : x i + w ≤ a+k+5+s := by unfold x; omega
    constructor
    · unfold room at fits ⊢
      omega
    intro P hp
    simp only [square,hood,Set.mem_ofPred_eq] at hp ⊢
    omega
  intro i j P hp Q hq near
  simp only [hood,Set.mem_ofPred_eq,far,within,close] at hp hq near
  rcases lt_trichotomy i j with lt | eq | gt
  · have := step i j lt
    omega
  · exact eq
  have := step j i gt
  omega

theorem pathEnds : PathEnds := by
  rintro r k a b s D ⟨e,j⟩
  have first : owner D (source (lo r) D ⟨e,j⟩) = lo r e := by
    cases j using Fin.cases <;> simp [source,owner]
  have next : far 1 (lo r e) (owner D (target (hi r) D ⟨e,j⟩)) := by
    have step := (wallSteps r (lo r e) (hi r e)).mp ⟨e,rfl,rfl⟩
    cases j using Fin.lastCases <;> simp [target,owner,far,within,close]
    omega
  refine ⟨first,next,?_⟩
  intro hit
  rw [first]
  simp only [square,hood,Set.mem_ofPred_eq,far,within,close] at hit next ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Patchwork
