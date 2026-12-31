import GeneralDeltaChallenges.SignedCollapse
import GeneralDeltaIP.SignedBalanced.Results

/-! # Expanding a matching of odd and even edges through zero contractions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

namespace Expansion

variable {π : V → I} {p : I → ZMod 2} {i j : I}

theorem lift_edge (h : ((G.image π).shift p).adj i j b) :
    ∃ u v, π u = i ∧ π v = j ∧ (G.shift (p ∘ π)).adj u v b := by
  obtain ⟨_,u,v,hu,hv,adj⟩ := h
  refine ⟨u,v,hu,hv,?_⟩
  change G.adj u v (p (π u) + b + p (π v))
  rwa [hu,hv]

theorem branch (conn : ∀ i, Connected G.clean (π ⁻¹' {i})) (i : I) :
    Connected (G.shift (p ∘ π)).clean (π ⁻¹' {i}) := by
  intro u hu v hv
  obtain ⟨b,S,sub,w⟩ := conn i _ hu _ hv
  refine ⟨_,_,sub,w.transfer ?_⟩
  intro x hx y hy a edge
  refine ⟨?_,edge.2⟩
  change G.adj x y (p (π x) + a + p (π y))
  rw [show π x = i from sub hx,show π y = i from sub hy,
    (by decide : ∀ a b : ZMod 2, a+b+a = b) (p i) a]
  exact edge.1

end Expansion

end GroupOptimization.GeneralDeltaIP.Signed
