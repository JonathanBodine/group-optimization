import GeneralDeltaIP.Paper7.Patches
import GeneralDeltaIP.MirrorCuts.Results

/-! # Explicit overlap for the balanced cuts

An exposed layer and its reverse count as one cut. Even when the
two orientations both meet the same ball of radius R, all the
corresponding layer indices lie in one interval of length 2R.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Patches

open Gain Terrain Finset
open scoped Classical
open private layer along from GeneralDeltaIP.MirrorCuts.Results

variable {V : Type} [Fintype V] {G : Mirror V} {A : Finset (Finset V)}
    {X : Finset V} {u v w : V} {i j k R t q : ℕ}

private theorem balanced (good : ∀ X ∈ A, G.Coherent X)
    (cover : ∀ v ∈ univ, ∃ X ∈ A, G.ball univ t v ⊆ X ∨ G.ball univ t (G.rev v) ⊆ X)
    (le : i ≤ t) : ¬ G.Bad (univ \ Layers.cut G A i) := by
  rintro ⟨_,v,ne,k,_,p⟩
  obtain ⟨X,hX,sub⟩ := cover v (mem_univ _)
  have self (w : V) : w ∈ G.ball univ i w :=
    Mirror.mem_ball.mpr ⟨0,Nat.zero_le _,.here (mem_univ _)⟩
  have start (u) (h : G.ball univ t u ⊆ X) : G.ball univ i u ⊆ X :=
    fun _ hz ↦ h (Mirror.mem_ball.mpr ((Mirror.mem_ball.mp hz).mono Subset.rfl le))
  apply (good X hX).1 v _ ne
  · rcases sub with h | h
    · exact along hX p (start _ h) (self _)
    exact start _ h (self _)
  rcases sub with h | h
  · exact start _ h (self _)
  exact along hX p.symm (start _ h) (self _)

private def traces (G : Mirror V) (t R : ℕ) (v : V) (X : Finset V) :=
  univ.filter fun i : Fin t ↦ ∃ w, G.Near univ R v w ∧
    (layer G X i.val w ∨ layer G X i.val (G.rev w))

private theorem gap (good : G.Coherent X) (a : layer G X i u) (b : layer G X j w)
    (dist : G.Near univ (R+R) w u ∨ G.Near univ (R+R) w (G.rev u)) : j ≤ i+2*R := by
  by_contra! large
  have close : G.Near univ (R+R) w u := by
    rcases dist with h | h
    · exact h
    by_cases fixed : G.rev u = u
    · rwa [fixed] at h
    have self : u ∈ G.ball univ i u :=
      Mirror.mem_ball.mpr ⟨0,Nat.zero_le _,.here (mem_univ _)⟩
    exact (good.1 u (a.1 self) fixed
      (b.1 (Mirror.mem_ball.mpr (h.mono Subset.rfl (by omega))))).elim
  apply a.2
  intro z hz
  have path := close.trans (Mirror.mem_ball.mp hz)
  exact b.1 (Mirror.mem_ball.mpr (path.mono Subset.rfl (by omega)))

private theorem few (good : G.Coherent X) : (traces G t R v X).card ≤ 2*R+1 := by
  let H := traces G t R v X
  by_cases live : H.Nonempty
  · let a := H.min' live
    have ha : a ∈ H := min'_mem _ live
    obtain ⟨u,near,la⟩ := (mem_filter.mp ha).2
    have gap (b : Fin t) (hb : b ∈ H) : b.val ≤ a.val + 2*R := by
      obtain ⟨w,hw,lb⟩ := (mem_filter.mp hb).2
      have path := hw.symm.trans near
      have rev := path.flip (Mirror.Stable.univ G)
      rcases la with la | la <;> rcases lb with lb | lb
      · exact gap good la lb (.inl path)
      · exact gap good la lb (.inr rev)
      · exact gap good la lb (.inr (by simpa using path))
      exact gap good la lb (.inl rev)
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
  rw [show traces G t R v X = ∅ from not_nonempty_iff_eq_empty.mp live,card_empty]
  exact Nat.zero_le _

private theorem overlap (G : Mirror V) (A : Finset (Finset V)) (t R : ℕ) (v : V)
    (good : ∀ X ∈ A, G.Coherent X) :
    (univ.filter fun i : Fin t ↦ ∃ w ∈ Layers.cut G A i.val, G.Near univ R v w).card ≤
      A.card * (2*R+1) := by
  refine (card_le_card ?_).trans
    (card_biUnion_le_card_mul A (traces G t R v) _ (fun X hX ↦ few (good X hX)))
  intro i hi
  obtain ⟨w,hw,path⟩ := (mem_filter.mp hi).2
  obtain ⟨X,hX,h⟩ := (mem_filter.mp hw).2
  exact mem_biUnion.mpr ⟨X,hX,mem_filter.mpr ⟨mem_univ _,w,path,h⟩⟩

theorem cuts (R : ℕ) (ht : 0 < t) (pack : G.Pack univ q) (long : ¬ G.Short univ (32*t)) :
    ∃ D : Fin t → Finset V, (∀ i, G.Stable (D i) ∧ ¬ G.Bad (univ \ D i)) ∧
      ∀ v, (univ.filter fun i ↦ ∃ w ∈ D i, G.Near univ R v w).card ≤ (8*q+1)*(2*R+1) := by
  have bound : ¬ G.Short univ (8*t+10) := fun h ↦ long (h.mono Subset.rfl (by omega))
  obtain ⟨A,size,good,deep⟩ := padded (Mirror.Stable.univ G) pack bound
  refine ⟨fun i ↦ Layers.cut G A i.val,fun i ↦ ⟨Layers.stable,?_⟩,fun v ↦ ?_⟩
  · exact balanced good deep i.isLt.le
  exact (overlap G A t R v good).trans (Nat.mul_le_mul_right _ size)

end GroupOptimization.GeneralDeltaIP.Paper.S7.Patches
