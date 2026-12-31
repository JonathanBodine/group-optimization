import GeneralDeltaChallenges.TraversalWidth

/-! # Carrier components at a single cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

theorem resolves.weaken (h : resolves a b X Y A) (sub : A ⊆ B) :
    resolves a b X Y B := by
  intro z
  obtain ⟨x,hx,y,hy,eq⟩ := h z
  exact ⟨x,hx,y,hy,fun i off ↦ eq i (mt (@sub i) off)⟩

theorem resolves.swap (h : resolves a b X Y D) : resolves a b Y X D := by
  intro z
  obtain ⟨x,hx,y,hy,eq⟩ := h z
  exact ⟨y,hy,x,hx,fun i off ↦ (add_comm _ _).trans (eq i off)⟩

theorem carrier.weaken (h : carrier a b X L D) (sub : D ⊆ D') : carrier a b X L D' := by
  obtain ⟨u,use⟩ := h
  exact ⟨u,fun A ha off ↦ use A ha (off.mono_right sub)⟩

private theorem gives_carrier (through : Pass) (mesh : Mesh a b L P) (union : X ∪ Y = Set.univ)
    (res : resolves a b X Y D) (ha : A ∈ P) (hb : B ∈ P) (ab : A ≠ B)
    (ad : Disjoint A D) (bd : Disjoint B D) (hit : touch a b X A B) :
    carrier a b X L D := by
  obtain ⟨u,hu,v,hv,linked⟩ := hit
  refine ⟨u,?_⟩
  intro C hc cd
  have ac := mesh.cross C hc A ha
  have bc := mesh.cross C hc B hb
  rw [meets,Set.inter_comm] at ac bc
  exact through a b X Y D A B C u v union res (mesh.along _ ha) (mesh.along _ hb)
    (mesh.across _ hc) (mesh.right ha hb ab) ad bd cd ac bc hu hv linked

theorem eitherSide_of_shared (pick : CleanTwo) (share : Shared) (through : Pass) :
    EitherSide := by
  intro E V _ a b L P X Y D mesh union res nl np
  obtain ⟨A,ha,B,hb,ad,bd,ab⟩ := pick P D mesh.right np
  obtain ⟨C,hc,H,hh,cd,hd,ch⟩ := pick L D mesh.left nl
  have rev {U W : Set V} (m : meets U W) : meets W U := by
    rwa [meets,Set.inter_comm]
  have hit := share a b X Y D A B C H union res (mesh.along _ ha) (mesh.along _ hb)
    (mesh.across _ hc) (mesh.across _ hh) (mesh.left hc hh ch) ad bd cd hd
    (rev (mesh.cross _ hc _ ha)) (rev (mesh.cross _ hh _ ha))
    (rev (mesh.cross _ hc _ hb)) (rev (mesh.cross _ hh _ hb))
  exact hit.imp (gives_carrier through mesh union res ha hb ab ad bd)
    (gives_carrier through mesh ((Set.union_comm ..).trans union) res.swap ha hb ab ad bd)

end GroupOptimization.GeneralDeltaIP.Traversal
