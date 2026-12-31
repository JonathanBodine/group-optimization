import GeneralDeltaChallenges.MirrorCuts
import GeneralDeltaIP.PaddedCover.Results

/-! # Cutting at successive depths inside coherent patches

A vertex is on layer i if its radius-i ball fits in the patch but the
next ball does not. Delete this layer and its reverse in every patch.
Along a surviving walk, containment of the radius-i ball propagates.
Within a radius-R ball the layers of one patch span at most 2R indices.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Finset
open scoped Classical

namespace Layers

variable {V : Type} [Fintype V] {G : Mirror V} {A : Finset (Finset V)}
    {X : Finset V} {u v : V} {i k R t : ℕ}

private def layer (G : Mirror V) (X : Finset V) (i : ℕ) (v : V) :=
  G.ball univ i v ⊆ X ∧ ¬ G.ball univ (i+1) v ⊆ X

def cut (G : Mirror V) (A : Finset (Finset V)) (i : ℕ) :=
  univ.filter fun v ↦ ∃ X ∈ A, layer G X i v ∨ layer G X i (G.rev v)

theorem stable : G.Stable (cut G A i) := by
  intro v hv
  obtain ⟨X,hX,h⟩ := (mem_filter.mp hv).2
  refine mem_filter.mpr ⟨mem_univ _,X,hX,?_⟩
  rw [G.rev_rev]
  exact h.symm

private theorem along (hX : X ∈ A) (p : G.Walk (univ \ cut G A i) k u v)
    (start : G.ball univ i u ⊆ X) : G.ball univ i v ⊆ X := by
  induction p with
  | here => exact start
  | @step k u w v hu edge tail ih =>
    have deep : G.ball univ (i+1) u ⊆ X := by
      by_contra outside
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,X,hX,.inl ⟨start,outside⟩⟩)
    apply ih
    intro z hz
    obtain ⟨r,le,walk⟩ := Mirror.mem_ball.mp hz
    exact deep (Mirror.mem_ball.mpr ⟨r+1,Nat.succ_le_succ le,.step (mem_univ _) edge walk⟩)

theorem balanced (good : ∀ X ∈ A, G.Coherent X)
    (cover : ∀ v ∈ univ, ∃ X ∈ A, G.ball univ t v ⊆ X) (le : i ≤ t) :
    ¬ G.Bad (univ \ cut G A i) := by
  rintro ⟨_,v,ne,k,_,p⟩
  obtain ⟨X,hX,sub⟩ := cover v (mem_univ _)
  have start : G.ball univ i v ⊆ X := fun _ hz ↦
    sub (Mirror.mem_ball.mpr ((Mirror.mem_ball.mp hz).mono Subset.rfl le))
  have self (w : V) : w ∈ G.ball univ i w :=
    Mirror.mem_ball.mpr ⟨0,Nat.zero_le _,.here (mem_univ _)⟩
  exact (good X hX).1 v (start (self _)) ne (along hX p start (self _))

private def hits (G : Mirror V) (t R : ℕ) (v : V) (X : Finset V) :=
  univ.filter fun i : Fin t ↦ ∃ w, G.Near univ R v w ∧ layer G X i.val w

private theorem few : (hits G t R v X).card ≤ 2*R+1 := by
  let H := hits G t R v X
  by_cases live : H.Nonempty
  · let a := H.min' live
    have ha : a ∈ H := min'_mem _ live
    obtain ⟨u,near,_,out⟩ := (mem_filter.mp ha).2
    have gap (b : Fin t) (hb : b ∈ H) : b.val ≤ a.val + 2*R := by
      obtain ⟨w,hw,inside,_⟩ := (mem_filter.mp hb).2
      by_contra! large
      apply out
      intro z hz
      have path := (hw.symm.trans near).trans (Mirror.mem_ball.mp hz)
      exact inside (Mirror.mem_ball.mpr (path.mono Subset.rfl (by omega)))
    refine (card_le_card_of_injOn (s := H) (t := range (2*R+1))
      (fun b ↦ b.val - a.val) ?_ ?_).trans (card_range _).le
    · intro b hb
      apply mem_range.mpr
      change b.val - a.val < 2*R+1
      have := gap b hb
      omega
    intro b hb c hc eq
    have lb : a ≤ b := min'_le H b hb
    have lc : a ≤ c := min'_le H c hc
    change b.val - a.val = c.val - a.val at eq
    omega
  rw [show hits G t R v X = ∅ from not_nonempty_iff_eq_empty.mp live,card_empty]
  exact Nat.zero_le _

theorem overlap (G : Mirror V) (A : Finset (Finset V)) (t R : ℕ) (v : V) :
    (univ.filter fun i : Fin t ↦ ∃ w ∈ cut G A i.val, G.Near univ R v w).card ≤
      A.card * ((2*R+1) + (2*R+1)) := by
  let both (X : Finset V) := hits G t R v X ∪ hits G t R (G.rev v) X
  have count (X) (_ : X ∈ A) : (both X).card ≤ (2*R+1) + (2*R+1) :=
    (card_union_le _ _).trans (Nat.add_le_add few few)
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul A both _ count)
  intro i hi
  obtain ⟨w,hw,path⟩ := (mem_filter.mp hi).2
  obtain ⟨X,hX,h⟩ := (mem_filter.mp hw).2
  refine mem_biUnion.mpr ⟨X,hX,mem_union.mpr ?_⟩
  rcases h with h|h
  · exact .inl (mem_filter.mpr ⟨mem_univ _,w,path,h⟩)
  exact .inr (mem_filter.mpr ⟨mem_univ _,G.rev w,path.flip (Mirror.Stable.univ G),h⟩)

end Layers

theorem mirrorCuts : MirrorCuts := by
  intro q R
  obtain ⟨l,cover⟩ := paddedCover q
  refine ⟨l * ((2*R+1) + (2*R+1)),fun t ↦ ?_⟩
  obtain ⟨K,patches⟩ := cover t
  refine ⟨K,?_⟩
  intro V _ G pack long
  obtain ⟨A,size,good,deep⟩ := patches G univ (Mirror.Stable.univ G) pack long
  refine ⟨fun i ↦ Layers.cut G A i.val,fun i ↦ ⟨Layers.stable,?_⟩,fun v ↦ ?_⟩
  · exact Layers.balanced (fun X hX ↦ (good X hX).2) deep i.isLt.le
  exact (Layers.overlap G A t R v).trans (Nat.mul_le_mul_right _ size)

end GroupOptimization.GeneralDeltaIP.Terrain
