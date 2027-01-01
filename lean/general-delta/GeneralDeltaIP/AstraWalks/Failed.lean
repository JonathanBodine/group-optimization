import GeneralDeltaIP.AstraWalks.Fourier
import GeneralDeltaIP.AstraWalks.Free
import GeneralDeltaIP.FlowEquality.WickTest

/-! # A character indistinguishable on two large subspaces -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {side : P → Bool} {K : Type} [Field K] {ρ : G}

theorem failedTests : FailedTests := by
  intro V I P G _ _ _ _ f p γ side ρ zero miss
  let L := (univ : Finset (Node I P)).toList
  have l : full L := ⟨nodup_toList _,by simp [L]⟩
  let a := fun χ : AddChar G ℂ ↦ char _ _ χ (-ρ) * pf (fun x y ↦ T f p γ χ x y) L
  let B := responseAt f p γ
  have n : a 1 ≠ 0 := mul_ne_zero (char_ne _ _ _ _) (full_pf f p γ _ l)
  have h (U : List (Column (FieldOf f p) side)) (t : Test Sigma.fst U)
      (sz : U.length ≤ 4*(Fintype.card (AddChar G ℂ)-1)) :
      ∑ χ, a χ * pf (test (B χ)) U = 0 :=
    fourier f p γ side ρ zero miss L l U t (by rwa [AddChar.card_eq] at sz)
  obtain ⟨ψ,U,m,d,k⟩ := wickTest Sigma.fst (fun j ↦ test (B j)) a 1 n h
  obtain ⟨Y,s,e⟩ := free_vectors B U
  refine ⟨ψ,Y,m,?_,fun X t u z ↦ k X t u (fun x b ↦ e x (z x b))⟩
  intro b
  have q := s b
  rw [AddChar.card_eq] at d q
  have pos := Fintype.card_pos (α := G)
  exact q.trans_lt (Nat.add_lt_add_left (by
    nlinarith [Nat.mul_le_mul_left (Fintype.card G) d,
      Nat.sub_add_cancel (show 1 ≤ Fintype.card G from pos)]) _)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
