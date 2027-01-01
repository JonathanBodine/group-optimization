import GeneralDeltaIP.AstraWalks.Matching
import GeneralDeltaChallenges.AstraWalksTests

/-! # The character sum on a complementary set of leaves -/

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
variable {e : Transition f p} {S : Finset (Link f p)} {F : Finset P}
  {A : Finset (I ⊕ P)} {u : I ⊕ P}
variable [Fintype I] [Fintype P] [Fintype G]

theorem vanishes (zero : ∀ i, γ (leaf i) = 0) (miss : missing f p γ side ρ)
    (ok : okay side F (Fintype.card G)) (ord : ordered F L) :
    ∑ χ : AddChar G ℂ, char _ _ χ (-ρ) * pf (fun x y ↦ T f p γ χ x y) L = 0 := by
  obtain ⟨s,_,e⟩ := (pfSum f p γ).1 F L ord
  simp only [e,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro S m
  let z := ∑ a ∈ S, charge (toll f p γ) a
  have ne : -ρ + z ≠ 0 := by
    have u := miss _ (balance m) (by rwa [leaves m])
    rw [← sum_label zero m] at u
    exact fun h ↦ u (by simpa using (eq_neg_of_add_eq_zero_right h))
  have q : ∑ χ : AddChar G ℂ, char (I ⊕ P) (Transition f p) χ (-ρ+z) = 0 := by
    simp [char,← map_sum,AddChar.sum_apply_eq_ite,ne]
  convert congrArg (fun t ↦ s S * t * mono f p S) q using 1
  · simp only [mul_sum,sum_mul,char_add]
    refine sum_congr rfl ?_
    intro χ _
    unfold z
    ring
  simp

theorem on_standard (zero : ∀ i, γ (leaf i) = 0) (miss : missing f p γ side ρ)
    (l : full L) (U : List P) (n : U.Nodup) (even : Even U.length)
    (ok : okay side U.toFinset (Fintype.card G)) :
    ∑ χ : AddChar G ℂ, char _ _ χ (-ρ) * pf (fun x y ↦ T f p γ χ x y) L *
      pf (fun i j ↦ responseAt f p γ χ i j) U = 0 := by
  let R := (univ \ U.toFinset.image (leaf (I := I))).toList
  have r : ordered U.toFinset R := ⟨nodup_toList _,toList_toFinset _⟩
  obtain ⟨s,_,e⟩ := complementary f p γ L U R l n even r
  have h := vanishes zero miss ok r
  rw [← mul_zero s,← h,mul_sum]
  refine sum_congr rfl ?_
  intro χ _
  rw [mul_assoc,e,mul_left_comm]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
