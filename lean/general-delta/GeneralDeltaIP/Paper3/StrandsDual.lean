import GeneralDeltaIP.Paper3.StrandsRank

/-!
# Duality on a restricted ground set
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical

variable {E : Type} [Fintype E] {U : Rank E}
    {S T X Y Z C D F A B P Q H J : Set E} {x y e : E} {t q : ℕ}

theorem split_size (G X : Set E) :
    (G ∩ X).ncard + (G \ X).ncard = G.ncard := by
  have g := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left : G ∩ X ⊆ G)
  rw [show G \ (G ∩ X) = G \ X by ext; simp <;> tauto] at g
  omega

theorem dual_rank (U : Rank E) (G X : Set E) :
    dualOn U.rk G X + U.rk G = (G ∩ X).ncard + U.rk (G \ X) := by
  apply Nat.sub_add_cancel
  have h := U.step (Set.sdiff_subset : G \ X ⊆ G)
  have cnt := split_size G X
  omega

def dual (U : Rank E) (G : Set E) : Rank E where
  rk := dualOn U.rk G
  mono := by
    intro X Y sub
    have le := U.step (show G \ Y ⊆ G \ X from fun _ h ↦ ⟨h.1,fun hx ↦ h.2 (sub hx)⟩)
    have cx := split_size G X
    have cy := split_size G Y
    have x := dual_rank U G X
    have y := dual_rank U G Y
    omega
  card := by
    intro X
    have sz := Set.ncard_le_ncard (Set.inter_subset_right : G ∩ X ⊆ X)
    have le := U.mono (Set.sdiff_subset : G \ X ⊆ G)
    have eq := dual_rank U G X
    omega
  submod := by
    intro X Y
    have a := dual_rank U G X
    have b := dual_rank U G Y
    have c := dual_rank U G (X ∪ Y)
    have d := dual_rank U G (X ∩ Y)
    have cnt := Set.ncard_union_add_ncard_inter (G ∩ X) (G ∩ Y)
    rw [show G ∩ X ∪ G ∩ Y = G ∩ (X ∪ Y) by ext; simp <;> tauto,
      show (G ∩ X) ∩ (G ∩ Y) = G ∩ (X ∩ Y) by ext; simp <;> tauto] at cnt
    have le := U.submod (G \ X) (G \ Y)
    rw [show (G \ X) ∪ (G \ Y) = G \ (X ∩ Y) by ext; simp <;> tauto,
      show (G \ X) ∩ (G \ Y) = G \ (X ∪ Y) by ext; simp <;> tauto] at le
    omega

theorem dual_inside (U : Rank E) (sub : X ⊆ S) :
    rk (dual U S) X + U.rk S = X.ncard + U.rk (S \ X) := by
  have h := dual_rank U S X
  rwa [Set.inter_eq_self_of_subset_right sub] at h

theorem dual_total (U : Rank E) (S : Set E) :
    rk (dual U S) S + U.rk S = S.ncard := by
  simpa using dual_inside U (Set.Subset.refl S)

theorem dual_ground (U : Rank E) (S X : Set E) :
    rk (dual U S) (S ∩ X) = rk (dual U S) X := by
  change dualOn _ _ _ = dualOn _ _ _
  unfold dualOn
  rw [← Set.inter_assoc,Set.inter_self,show S \ (S ∩ X) = S \ X by ext; simp <;> tauto]

theorem dual_twice (U : Rank E) (S X : Set E) :
    rk (dual (dual U S) S) X = U.rk (S ∩ X) := by
  have a := dual_inside (dual U S) (Set.inter_subset_left : S ∩ X ⊆ S)
  have b := dual_inside U (Set.sdiff_subset : S \ X ⊆ S)
  have c := dual_total U S
  rw [dual_ground,show S \ (S ∩ X) = S \ X by ext; simp <;> tauto] at a
  rw [show S \ (S \ X) = S ∩ X by ext; simp] at b
  have := split_size S X
  omega

theorem dual_restrict (U : Rank E) (sub : T ⊆ S) :
    rk (dual U T) = rk (center (dual U S) (S \ T)) := by
  funext X
  have d := pin_rank (dual U S) (S \ T) X
  change _ + dualOn _ _ _ = dualOn _ _ _ at d
  have a := dual_rank U S (S \ T)
  have b := dual_rank U S (X ∪ (S \ T))
  have c := dual_rank U T X
  have count : (S ∩ (X ∪ (S \ T))).ncard = (T ∩ X).ncard + (S \ T).ncard := by
    rw [show S ∩ (X ∪ (S \ T)) = (T ∩ X) ∪ (S \ T) by
      ext i; have := @sub i; simp <;> tauto]
    exact Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h g ↦ g.2 h.1)
  rw [Set.inter_eq_self_of_subset_right Set.sdiff_subset,
    show S \ (S \ T) = T by ext i; have := @sub i; simp <;> tauto] at a
  rw [count,show S \ (X ∪ (S \ T)) = T \ X by ext i; have := @sub i; simp <;> tauto] at b
  change dualOn U.rk T X = _
  omega

theorem dual_pin (U : Rank E) (sub : C ⊆ S) (X : Set E) :
    rk (dual (center U C) (S \ C)) X = rk (dual U S) (X ∩ Cᶜ) := by
  have a := dual_rank (center U C) (S \ C) X
  have b := dual_rank U S (X ∩ Cᶜ)
  have h := pin_rank U C (S \ C)
  rw [show S \ C ∪ C = S by ext i; have := @sub i; simp <;> tauto] at h
  have d := pin_rank U C ((S \ C) \ X)
  rw [show (S \ C) \ X ∪ C = S \ (X ∩ Cᶜ) by ext i; have := @sub i; simp <;> tauto] at d
  rw [show (S \ C) ∩ X = S ∩ (X ∩ Cᶜ) by ext; simp <;> tauto] at a
  change dualOn _ _ _ = dualOn _ _ _
  omega

theorem cut_dual_eq (U : Rank E) (sub : X ⊆ S) :
    cut U.rk S X + X.ncard = U.rk X + rk (dual U S) X := by
  have d := dual_inside U sub
  have s := U.add_sdiff S X
  unfold cut
  omega

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
