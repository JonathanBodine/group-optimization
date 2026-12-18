module

public import Mathlib
public import GroupOptimization.Wall.Quotient
import all GroupOptimization.Wall.Quotient
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Contracting strong parts with small witnesses
-/

@[expose] public section

namespace GroupOptimization.GroupConstrainedIP.Location

open RootedWall DirectedPaths Finset BrambleWall
open scoped Classical

variable {V : Type} {D : _root_.Digraph V} {P : Finset (Finset V)} {x y z : V}
    {X Q : Finset V} {s k : ℕ} {B : Finset (Finset V)}

theorem refl (hx : x ∉ X) : WalkAvoiding D x x X := avoid_iff.mpr ⟨hx,.refl⟩

theorem edge (h : D.Adj x y) (hx : x ∉ X) (hy : y ∉ X) : WalkAvoiding D x y X :=
  avoid_iff.mpr ⟨hx,.single ⟨h,hx,hy⟩⟩

theorem through (a : WalkAvoiding D x y X) (b : WalkAvoiding D y z X) :
    WalkAvoiding D x z X := avoid_trans a b

theorem same (h : IsSCCAfter D X Q) (hx : x ∈ Q) (hy : y ∈ Q) :
    WalkAvoiding D x y X := (((scc_mem h hx).2 y).mp hy).1

theorem nonsingleton [Fintype V] [DecidableEq V] (a : WalkAvoiding D x y X)
    (b : WalkAvoiding D y x X) (hne : x ≠ y) :
    ∃ C, IsSCCAfter D X C ∧ 2 ≤ C.card ∧ x ∈ C := by
  have hx := (avoid_iff.mp a).1
  have hc : IsSCCAfter D X (component D X x) := component_spec hx
  have h₁ : x ∈ component D X x := mem_filter.mpr ⟨mem_univ _,refl hx,refl hx⟩
  have h₂ : y ∈ component D X x := mem_filter.mpr ⟨mem_univ _,a,b⟩
  exact ⟨_,hc,Finset.one_lt_card.mpr ⟨x,h₁,y,h₂,hne⟩,h₁⟩

theorem parts [Fintype V] [DecidableEq V] (h : SimpleIsIntersectingBramble D B)
    (ht : SimpleHittingNumberGe B (s*k)) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∃ (Q : Finset V → Finset V) (P : Finset (Finset V)) (F : Finset (Finset P)),
      Centers D B s Q ∧ FinalQuotient D Q s P ∧
        SimpleIsIntersectingBramble (quotientDigraph D P).val F ∧ SimpleHittingNumberGe F k := by
  obtain ⟨Q,hq⟩ := centers h ht (Nat.le_mul_of_pos_right s hk)
  obtain ⟨P,hp⟩ := final_for_components (D := D) (fun X hx ↦ (hq X hx).1)
  obtain ⟨F,hf⟩ := projected h ht hs hq hp
  exact ⟨Q,P,F,hq,hp,hf⟩

theorem hitSize (part : ∀ v : V, ∃! B : P, v ∈ B.val) :
    (hitParts P X).card ≤ X.card := by
  have sub : hitParts P X ⊆ X.image (owner part) := by
    intro A ha
    obtain ⟨_,x,hx,h⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨x,h,(owner_iff part x A).mpr hx⟩
  exact (card_le_card sub).trans card_image_le

end GroupOptimization.GroupConstrainedIP.Location
