module

public import GeneralDeltaChallenges.AstraWalksGrid
public import GroupOptimization.Elementary.Bramble
import GeneralDeltaIP.AstraWalks.Growth
import GeneralDeltaIP.AstraWalks.Grid
import GeneralDeltaIP.Paper5.Walls
import all GroupOptimization.EP.QuotientWallBridge

/-! # Section 13.1–2. Wall thresholds with the manuscript's precise tower base. -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open DirectedPaths LinkageWall BrambleWall RootedWall Elementary
open scoped Classical

private theorem compareTower (h q : ℕ) :
    tower h q ≤ tow (h+1) (max 128 q) := by
  induction h with
  | zero =>
    rw [tower,tow,tow]
    exact (show q+2 ≤ max 128 q + max 128 q by omega).trans (twice _)
  | succ h ih =>
    rw [tower,tow]
    exact Nat.pow_le_pow_right (by decide) ih

public theorem exactBound (q : ℕ) :
    hitting q (contactRows q) (contactCols q) ≤ wallBound q :=
  (estimate q).trans (compareTower 499 q)

variable {V : Type} [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem cycleInside (B : Finset V) (h : SimpleIsStronglyConnectedSet D B)
    (big : 2 ≤ B.card) :
    ∃ P : DirPath D, P.start ≠ P.finish ∧ D.Adj P.finish P.start ∧ ∀ v ∈ P.verts, v ∈ B := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp big
  obtain ⟨⟨⟨l,nl,ch⟩,nodup⟩,start,finish,inside⟩ := h.2 x hx y hy
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil =>
      have ax : a = x := start
      have ay : a = y := finish
      exact (ne (ax.symm.trans ay)).elim
    | cons b l =>
      obtain ⟨P,s,e,mem⟩ := h.2 b (inside b (by simp)) a (inside a (by simp))
      refine ⟨P,?_,?_,mem⟩
      · rw [s,e]
        exact fun eq ↦ (List.nodup_cons.mp nodup).1 (by simp [eq])
      rw [s,e]
      exact (List.isChain_cons_cons.mp ch).1

private theorem ringCycle (W : WallSubdivision D q) (hq : 2 ≤ q) (i : Fin q) :
    ∃ P : DirPath D, P.start ≠ P.finish ∧ D.Adj P.finish P.start ∧
      ∀ v ∈ P.verts, v ∈ ringVertices W i := by
  let Y := Finset.univ.filter (fun x ↦ x ∉ ringVertices W i)
  obtain ⟨B,comp,big,_⟩ := ring_component hq W Y i fun v hv m ↦ (Finset.mem_filter.mp m).2 hv
  obtain ⟨P,ne,e,inside⟩ := cycleInside B (scc_strong comp) big
  refine ⟨P,ne,e,?_⟩
  intro v hv
  by_contra bad
  exact (scc_mem comp (inside v hv)).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)

public theorem directedGrid : DirectedGrid := by
  intro q hq V _ _ D B br big
  obtain ⟨W⟩ := wallFromOrder hq br fun X hx ↦ (exactBound q).trans (big X hx)
  choose C ne arc mem using ringCycle W hq
  refine ⟨W,⟨C,?_⟩,fun i ↦ ⟨ne i,arc i,mem i⟩⟩
  intro i j diff x a b
  exact diff (row_unique W (mem i x a) (mem j x b))

private theorem boundLarge (q : ℕ) : q ≤ wallBound q := by
  have h (n : ℕ) : q ≤ tow n (max 128 q) := by
    induction n with
    | zero => exact le_max_right ..
    | succ n ih => exact ih.trans (Nat.lt_two_pow_self.le)
  exact h 500

public theorem rootedGrid : RootedGrid := by
  intro q s hs lt V _ _ D B br big
  have hq : 2 ≤ q := by omega
  have t := boundLarge q
  have pos : 1 ≤ max 1 (s-1) := le_max_left ..
  have cost : s ≤ max 1 (s-1) * wallBound q :=
    (lt.le.trans t).trans (Nat.le_mul_of_pos_left _ pos)
  have lim : max 1 (s-1)*(wallBound q-1)+1 ≤ max 1 (s-1)*wallBound q := by
    refine (Nat.add_le_add_left pos _).trans ?_
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ wallBound q by omega)]
  have enough : Paper.S5.Threshold q (wallBound q) := by
    intro U _ _ G A h k
    exact (directedGrid _ hq _ _ h k).elim fun W _ ↦ ⟨W⟩
  obtain ⟨Q,cent,W,ring⟩ := Paper.S5.rooted q s _ _ hs lt cost (by omega) enough lim V D B br big
  refine ⟨Q,cent,W,?_⟩
  intro X hx
  obtain ⟨i,_,sub⟩ := ring X hx Finset.univ (by simpa using hx.trans lt)
  exact ⟨i,sub⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
