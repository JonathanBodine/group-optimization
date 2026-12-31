import GeneralDeltaChallenges.PortPanel

/-! # Numbering integral readers on a finite family of blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open Replication

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}
variable {n N f : ℕ}

def send (D : Boards E p) : Matrix (Labels E Y) (Ports I Y) ℤ :=
  Matrix.of fun i j ↦ match i,j with
  | .inl ⟨g,k⟩,.inl (h,s) =>
    if g = h then ![(D g).x k,(D g).y k,(D g).x k + (D g).y k] s else 0
  | .inr u,.inr v => if u = v then 1 else 0
  | _,_ => 0

def receive (D : Boards E p) : Matrix (Ports I Y) (Labels E Y) ℤ :=
  Matrix.of fun i j ↦ match i,j with
  | .inl (h,s),.inl ⟨g,k⟩ => if h = g then ![(D g).a k,(D g).b k,0] s else 0
  | .inr u,.inr v => if u = v then 1 else 0
  | _,_ => 0

def panel (D : Boards E p) (σ : Fin N ≃ Ports I Y)
    (e : Fin n ≃ Labels E Y) (ρ : Fin f ≃ Rows p) : Panel n N f :=
  ⟨(privateMat (base D) Y).submatrix ρ e,
    (send D).submatrix e σ,(receive D).submatrix σ e⟩

def Numbered : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n N f : ℕ} (σ : Fin N ≃ Ports I Y)
    (e : Fin n ≃ Labels E Y) (ρ : Fin f ≃ Rows p),
    panelMatches D σ e (panel D σ e ρ)

end GroupOptimization.GeneralDeltaIP.PortMap
