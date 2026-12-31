import GeneralDeltaIP.FlowCover.Ends

/-! # A path that covers an optimum, including the empty order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem follow (path : Relation.ReflTransGen
    (fun U V ↦ s.A.Edge U V ∧ Atlas.hits s.R.graph s.W U ≤ s.B) X ∅) :
    Atlas.hits s.R.graph s.W X ≤ s.B ∧
    ∃ L, s.Q.Path (s.node X) L s.Q.last ∧
      cost J.T (s.hist X) + (L.map s.Q.price).sum ≤ cost J.T (s.hist ∅) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨?_,[],s.last,by simp⟩
    simp [Atlas.hits,Atlas.crosses]
  | @head U V step _ ih =>
    obtain ⟨hy,L,p,le⟩ := ih
    obtain ⟨j,yes,src,dst,price⟩ := s.choose step.1 step.2 hy
    refine ⟨step.2,j :: L,⟨yes,src,dst.symm ▸ p⟩,?_⟩
    rw [List.map_cons,List.sum_cons]
    omega

theorem result : ∃ L, s.Q.Path s.Q.first L s.Q.last ∧
    cost J.T s.d + (L.map s.Q.price).sum ≤ cost J.T s.y := by
  obtain ⟨_,L,p,le⟩ := s.follow (s.good.covers.2.2 s.W s.len s.sum)
  rw [s.first] at p
  rw [s.initial,s.final_hist] at le
  have exactCost := s.disjoint.cost_eq
  rw [s.combine] at exactCost
  exact ⟨L,p,by omega⟩

end Plan

theorem boardCovers : BoardCovers := by
  intro G E _ _ J R H A y r m P M B D N w τ b Ls W F ready trace good complete len sum both small
  let s : Plan J E m := ⟨r,P,M,B,D,N,R,H,A,τ,b,y,Ls,W,F,w,
    ready,trace,good,complete,len,sum,both,small⟩
  exact s.result

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
