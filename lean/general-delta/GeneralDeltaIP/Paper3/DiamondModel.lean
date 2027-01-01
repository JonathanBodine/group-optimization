import GeneralDeltaIP.Paper3.DiamondPlacement

/-!
# The grid minor carried by the ordered linkages
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}
variable {w' : Bits (Tile n)} {u' : Bits (Place n)} {h v : ℕ → ℕ}

open WallGraph Grid Interior
variable {E P : Type} {a b : E → P} {S : Set E} {i j k l : Fin (m+1)}

namespace Placement

variable (F : Placement w u a b S) (H : Lines w u m) (V : Lines (rotate w) (rotate u) m)

theorem shared {p} (h : p ∈ F.lane H V i j) (v : p ∈ F.transpose.lane V H k l) :
    i = l ∧ j = k := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,eq⟩ := v
  obtain ⟨left,right⟩ := F.separate ((V.path k).valid y hy.1) hy.1
    (by have := (V.path k).even y hy.1; omega)
    hx.1 ((H.path i).valid x hx.1) ((H.path i).even x hx.1) eq
  exact ⟨(V.unique H hy (V.inside H hy.1 (by rw [left,right]))).symm,
    H.unique V hx (H.inside V hx.1 (by rw [← right,left]))⟩

theorem meet (i j : Fin (m+1)) :
    (F.lane H V i j ∩ F.transpose.lane V H j i).Nonempty := by
  let x := H.start V i j
  have ⟨hx,eq⟩ := H.spec V i j
  have hy := (H.path i).valid x hx
  have hit : V.Segment H j i (H.h i x) := V.inside H hy (by unfold x; rw [eq])
  refine ⟨_,⟨x,H.base V i j,rfl⟩,_,hit,?_⟩
  change F.f (V.h j (H.h i x)) (H.h i x) = F.f x (H.h i x)
  rw [show V.h j (H.h i x) = x from eq]

def bags (p : Vertex m) : Set P :=
  F.lane H V p.2 p.1 ∪ F.transpose.lane V H p.1 p.2

theorem model : Model a b S (left : Edge m → Vertex m) right (F.bags H V) := by
  constructor
  · intro p
    obtain ⟨z,h,_⟩ := F.meet H V p.2 p.1
    exact ⟨z,Or.inl h⟩
  · intro p q z first second
    rcases first with h|h <;> rcases second with t|t
    · exact Prod.ext (F.same H V h t).2 (F.same H V h t).1
    · exact Prod.ext (F.shared H V h t).2 (F.shared H V h t).1
    · exact (Prod.ext (F.shared H V t h).2 (F.shared H V t h).1).symm
    · exact Prod.ext (F.transpose.same V H h t).1 (F.transpose.same V H h t).2
  · intro p
    exact (F.tied H V _ _).merge (F.transpose.tied V H _ _) (F.meet H V _ _)
  rintro (⟨j,i⟩|⟨i,j⟩)
  · obtain ⟨p,h,q,t,link⟩ := F.cross H V i j
    exact ⟨p,Or.inl h,q,Or.inl t,link⟩
  obtain ⟨p,h,q,t,link⟩ := F.transpose.cross V H i j
  exact ⟨p,Or.inr h,q,Or.inr t,link⟩

end Placement

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
