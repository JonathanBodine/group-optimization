import GeneralDeltaChallenges.Paper3WallAlgorithm
import GeneralDeltaIP.Paper3.SubwallInstall
import GeneralDeltaIP.Paper3.SubwallGain

/-!
# Supplying the local graph operations of the wall search
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall.Search

open Binary Relations Function Saturation Cap Replication WallGraph Subdivision Wall
open Module (finrank)
open scoped Classical

variable {E V I : Type} {a b : E → V} {L : Submodule ℚ (E → ℚ)} {m n r t d B k : ℕ}


open Grid Interior

theorem install : Install := by
  intro r n fit
  obtain ⟨R,g⟩ := smaller_model
    (identity_model (left : Edge r → Vertex r) right) (show n ≤ r by omega)
  refine ⟨?_,?_,⟨⟨R,g⟩⟩⟩
  · intro D
    obtain ⟨P,h⟩ := expand (wall_grid fit) D
    exact ⟨⟨P,h⟩⟩
  intro D
  obtain ⟨P,h⟩ := expand g D
  exact ⟨⟨P,h⟩⟩

theorem route (G : Square a b (stage t 0)) :
    Nonempty (Mapping a b Set.univ (lo t) (hi t)) := by
  obtain ⟨R,H⟩ := smaller_model G.property (show 2*t ≤ stage t 0 by simp [stage]; omega)
  have sub : Model a b Set.univ (lo t) (hi t) (R ∘ Subtype.val) :=
    ⟨fun i ↦ H.live i.val,fun _ _ v hi hj ↦ Subtype.ext (H.apart _ _ v hi hj),
      fun i ↦ H.tied i.val,fun e ↦ H.crosses e.val⟩
  obtain ⟨simple,thin⟩ := simpleWall t
  obtain ⟨o,C,chosen⟩ := corridors a b Set.univ _ _ _ thin sub
  exact realize a b Set.univ _ _ o C simple chosen

theorem divide (pos : 0 < m) (G : Square a b (18*m)) : Nonempty (Pair a b m) := by
  have l : 0+m ≤ 18*m := by omega
  have r : m+1+m ≤ 18*m := by omega
  have free : Independent (WallGraph.graph a b)
      (inside a b (zone G.val l)) (inside a b (zone G.val r)) := by
    apply independent
    apply Set.disjoint_left.mpr
    intro v first second
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp first
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp second
    have eq := congrArg (fun p ↦ p.1.val) (G.property.apart _ _ v hx hy)
    simp [move] at eq
    omega
  exact ⟨⟨⟨_,⟨_,subgraph (local_model G.property l)⟩⟩,
    ⟨_,⟨_,subgraph (local_model G.property r)⟩⟩,free.1,free.2⟩⟩

theorem kill [Fintype E] (pos : 0 < m) (G : Square a b (18*m)) (z : Bits E) :
    Nonempty {C : Crop a b m // ∃ y ∈ WallGraph.graph a b, Set.EqOn y z C.labels} := by
  obtain ⟨R,H⟩ := smaller_model G.property (show 2*(8*m+1) ≤ 18*m by omega)
  obtain ⟨S,ok,Q,sub⟩ := balancing H (show 8*m < 8*m+1 by omega) z
  exact ⟨⟨⟨S,⟨Q,subgraph sub⟩⟩,ok⟩⟩

theorem choices : Nonempty Choices := by
  refine ⟨⟨?_,fun pos G z ↦ Classical.choice (kill pos G z),
    fun pos G ↦ Classical.choice (divide pos G),fun G ↦ Classical.choice (route G)⟩⟩
  intro E _ U W no
  exact Classical.indefiniteDescription _ (Set.not_subset.mp no)

end Subwall.Search

end GroupOptimization.GeneralDeltaIP.Paper.S3
