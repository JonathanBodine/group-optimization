import GeneralDeltaIP.PaddedCover.Results

/-! # A padded family with one representative for each sign pair

The two-sheet cover argument uses seven centres for a shortest
negative walk, and one coherently oriented remainder. The same
representatives work for the reversed literals.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Patches

open Gain Gain.Mirror Finset
open scoped Classical
open private orient ball_subset from GeneralDeltaIP.BalancedSheets.Results

variable {V : Type} {G : Mirror V} {S : Finset V} {q t : ℕ}

def Covered (G : Mirror V) (S : Finset V) (t q : ℕ) :=
  ∃ A : Finset (Finset V), A.card ≤ 8*q+1 ∧
    (∀ X ∈ A, G.Coherent X) ∧
    ∀ v ∈ S, ∃ X ∈ A, G.ball S t v ⊆ X ∨ G.ball S t (G.rev v) ⊆ X

private theorem remainder (hs : G.Stable S) (ok : ¬ G.Bad S) : Covered G S t q := by
  obtain ⟨X,_,good,cover,closed⟩ := orient hs ok
  refine ⟨{X},by simp,by simpa using good,fun v hv ↦ ⟨X,mem_singleton_self _,?_⟩⟩
  exact (cover v hv).imp (ball_subset t closed) (ball_subset t closed)

private theorem remove (hs : G.Stable S) (bad : G.Bad S) (long : ¬ G.Short S (8*t+10)) :
    ∃ (b : ℕ) (D C : Finset V), D ⊆ S ∧ G.Stable D ∧ G.Bad D ∧ C.card ≤ 7 ∧
      (∀ w ∈ D, ∃ c ∈ C, G.Near S b c w ∨ G.Near S b c (G.rev w)) ∧
      ¬ G.Short S (2*(b+2*t)+1) := by
  unfold Bad at bad
  let n := Nat.find bad
  have short : G.Short S n := Nat.find_spec bad
  have large : 8*t+10 < n := lt_of_not_ge fun le ↦ long (short.mono Subset.rfl le)
  let b := n / 4
  have enough : n ≤ 6*b := by unfold b; omega
  have small : 2*(b+2*t)+1 < n := by unfold b; omega
  obtain ⟨v,ne,k,le,walk⟩ := short
  obtain ⟨X,C,sub,_,path,size,cover⟩ := traceCover walk 6 b (le.trans enough)
  have witness : G.Bad X := ⟨k,v,ne,k,le_rfl,path⟩
  refine ⟨b,X ∪ X.image G.rev,C,union_subset sub ?_,?_,witness.mono subset_union_left,
    size,?_,Nat.find_min bad small⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact hs v (sub hv)
  · intro w hw
    rcases mem_union.mp hw with orig | rev
    · exact mem_union_right _ (mem_image_of_mem _ orig)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp rev
    rw [G.rev_rev]
    exact mem_union_left _ hv
  intro w hw
  rcases mem_union.mp hw with orig | rev
  · obtain ⟨c,hc,near⟩ := cover w orig
    exact ⟨c,hc,.inl near⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp rev
  obtain ⟨c,hc,near⟩ := cover v hv
  exact ⟨c,hc,.inr (by simpa)⟩

theorem padded (hs : G.Stable S) (pack : G.Pack S q) (long : ¬ G.Short S (8*t+10)) :
    Covered G S t q := by
  induction q generalizing S with
  | zero => exact remainder hs (pack.zero hs)
  | succ q ih =>
    by_cases bad : G.Bad S
    · obtain ⟨b,D,C,sub,stable,witness,size,cover,short⟩ := remove hs bad long
      obtain ⟨A,bound,good,hit⟩ := ih (hs.sdiff stable) (pack.sdiff sub stable witness)
        (fun h ↦ long (h.mono sdiff_subset le_rfl))
      refine ⟨A ∪ C.image (G.ball S (b+2*t)),?_,?_,?_⟩
      · exact (card_union_le _ _).trans
          ((Nat.add_le_add bound (card_image_le.trans size)).trans (by omega))
      · intro X hx
        rcases mem_union.mp hx with old | fresh
        · exact good X old
        obtain ⟨c,_,rfl⟩ := mem_image.mp fresh
        exact coherent_ball hs short c
      intro v hv
      by_cases far : Disjoint (G.ball S t v) D
      · have mem : v ∈ G.ball S t v := mem_ball.mpr ⟨0,Nat.zero_le _,.here hv⟩
        obtain ⟨X,hx,h⟩ := hit v (mem_sdiff.mpr ⟨hv,disjoint_left.mp far mem⟩)
        have other : Disjoint (G.ball S t (G.rev v)) D := by
          apply disjoint_left.mpr
          intro w hw hw'
          apply disjoint_left.mp far _ (stable w hw')
          exact mem_ball.mpr (by simpa using (mem_ball.mp hw).flip hs)
        exact ⟨X,mem_union_left _ hx,h.imp (ball_avoid far).trans (ball_avoid other).trans⟩
      obtain ⟨w,touch,hw⟩ := not_disjoint_iff.mp far
      obtain ⟨c,hc,near⟩ := cover w hw
      have rev : G.rev w ∈ G.ball S t (G.rev v) := mem_ball.mpr ((mem_ball.mp touch).flip hs)
      exact ⟨_,mem_union_right _ (mem_image_of_mem _ hc),near.imp (enlarge touch) (enlarge rev)⟩
    exact remainder hs bad

end GroupOptimization.GeneralDeltaIP.Paper.S7.Patches
