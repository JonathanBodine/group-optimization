import GeneralDeltaIP.AstraWalks.RegionArm
import GeneralDeltaIP.AstraWalks.PathRank
import GeneralDeltaIP.AstraWalks.ProjectedDom

/-! # Lifting dominators back to the walk graph -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable {S Z D : Finset (Place V I P)} {w u v : Place V I P}
  {ξ : ℕ} {e : Link f p} {A B : Finset (Place V I P)}

open private walk_of from GeneralDeltaIP.FlowEquality.Access

def nodes (V : Type) (H : Finset (Node I P)) : Finset (Place V I P) :=
  H.image Sum.inl

theorem node_mem {H : Finset (Node I P)} :
    (Sum.inl x : Place V I P) ∈ nodes V H ↔ x ∈ H := by simp [nodes]

theorem dual_nodes (O : Finset (I ⊕ P)) (u : Place V I P) :
    flip u ∈ nodes V (both O) → u ∈ nodes V (both O) := by
  cases u <;> simp [nodes,Signs.flip,mate]

theorem access_iff (S Z : Finset (Node I P)) :
    Access (walkGraph f p) (nodes V S) (nodes V Z) (.inl x) ↔
      Access (directed (dirs f p)) S Z x := by
  rw [← step_directions]
  constructor
  · intro h
    obtain ⟨a,m,Q,l,r,t⟩ := walk_of h
    obtain ⟨y,b,rfl⟩ := mem_image.mp m
    have u := ofWalk Q
    rw [l,r] at u
    exact .of_walk b (avoid (down u).1 (fun z n k ↦ t _ (in_node.mpr n) (node_mem.mpr k)))
  intro h
  obtain ⟨y,m,Q,l,r,t⟩ := walk_of h
  have u := ofWalk Q
  rw [l,r] at u
  obtain ⟨g,k⟩ := up u
  apply Access.of_walk (node_mem.mpr m)
  refine avoid g ?_
  intro v a e
  obtain ⟨z,b,rfl⟩ := mem_image.mp e
  exact t z (k ▸ in_node.mp a) b

theorem lifted_region {S Z : Finset (Node I P)} (h : Dom (directed (dirs f p)) S Z x y) :
    region f p (nodes V S) (nodes V Z) (.inl x) (.inl y) := by
  refine ⟨(access_iff _ _).mpr h.1,?_⟩
  have eq : insert (Sum.inl x) (nodes V Z) = nodes V (insert x Z) := by
    simp [nodes]
  rw [eq,access_iff]
  exact h.2

variable [Fintype I] [Fintype P]

def sources (I P : Type) [Fintype P] := univ.image (source (I := I) (P := P))

theorem physical_dom (pack : FewCycles f q)
    {Ξ : Submodule (FieldOf f p) (P → FieldOf f p)}
    (dim : Module.finrank (FieldOf f p) Ξ ≤ ξ) :
    ∃ O : Finset (I ⊕ P), O.card ≤ 4*(ξ+q)^2+8*(ξ+q)+2 ∧
      ∀ e, ¬ sound f p Ξ e →
        Access (directed (dirs f p)) (sources I P) (both O) (leftEnd (dirs f p) e) →
        Access (directed (dirs f p)) (sources I P) (both O) (rightEnd (dirs f p) e) →
        ∃ w, Dom (directed (dirs f p)) (sources I P) (both O) w (leftEnd (dirs f p) e) ∧
          Dom (directed (dirs f p)) (sources I P) (both O) w (rightEnd (dirs f p) e) := by
  have dec : (fun a b : I ⊕ P ↦ instDecidableEqSum a b) =
      (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have r := physical_round f p q pack
  rw [dec] at r
  have t := projected_dom (dirs f p) q ξ source Ξ r dim
  dsimp only at t
  rw [← dec] at t
  exact t

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports