import GeneralDeltaChallenges.BoxGrid

/-! # Subcubic selections in the face grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def Box.rowMap (B : Box n (m+1)) (i : Fin (m+1)) : Fin n :=
  ⟨B.row + i.val, by have := B.fitRow; omega⟩

def Box.colMap (B : Box n (m+1)) (i : Fin (m+1)) : Fin n :=
  ⟨B.col + i.val, by have := B.fitCol; omega⟩

def Box.place (B : Box n (m+1)) : Vertex m → Fin n × Fin n :=
  Prod.map B.rowMap B.colMap

/-- A step of the face grid crosses a primal edge perpendicular to that step. -/
def Box.cross (B : Box n (m+1)) : Edge m → Edge n :=
  Sum.elim (fun e ↦ .inr ((B.rowMap e.1.castSucc).succ, B.colMap e.2))
    (fun e ↦ .inl (B.rowMap e.1, (B.colMap e.2.castSucc).succ))

def FaceGrid : Prop :=
  ∀ {n m : ℕ} (B : Box n (m+1)),
    copies (dual (gradient n)) B.cross = gradient m

def Crossings : Prop :=
  ∀ {n m : ℕ} (B : Box n (m+1)), Injective B.cross ∧ Injective B.place ∧
    InteriorLines B B.cross ∧
    ∀ e i j, B.cross e ∈ sides i j → B.place (left e) = (i,j) ∨ B.place (right e) = (i,j)

def Sparsity : Prop :=
  ∀ {I : Type} [Fintype I] {n m : ℕ} (B : Box n (m+1)) (g : I → Edge m),
    ThinGraph (left ∘ g) (right ∘ g) → Sparse (B.cross ∘ g)

def DrawLocal : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] {n m : ℕ} (a z : E → Vertex n)
    (B : Box n (m+1)) (X : Space I), contains a z (id : Vertex n → Vertex n) →
    Local a z B → Flexible X m → Series (dual (LinearMap.range (Clique.cuts a z))) X

end GroupOptimization.GeneralDeltaIP.BoxGrid
