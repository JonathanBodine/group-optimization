import GeneralDeltaChallenges.RegularCost
import GeneralDeltaIP.RegularShore.Results
import GeneralDeltaIP.Restore.Deficit

/-! # A compression can be inverted at no additional comparison cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {F : Box n p} {R : Space (Sᶜ.card + p)}

theorem shorter : Shorter := by
  intro n p U S F small ps
  have h := small.2.1
  have c := ps.count
  have : 0 < 2^order U S := by positivity
  rw [card_compl,Fintype.card_fin]
  have size : S.card ≤ n := by simpa using card_le_univ S
  omega

private theorem ker_mem (ps : Ports U S F) {x : Fin n → ZMod 2}
    (hx : x ∈ allowedWords U S) (zero : send S F x = 0) : x ∈ U := by
  have outer (i : Fin n) (hi : i ∉ S) : x i = 0 := by
    have hin : i ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
      rw [Sᶜ.range_orderEmbOfFin rfl]
      exact mem_compl.mpr hi
    obtain ⟨j,rfl⟩ := hin
    have eq := congrFun zero (Fin.castAdd p j)
    change Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x) (Fin.castAdd p j) = 0 at eq
    rw [Fin.append_left] at eq
    exact eq
  have ins : keepOn S x = x := by
    funext i
    change (if i ∈ S then x i else 0) = x i
    split
    · rfl
    next hi => exact (outer i hi).symm
  have hz : signal S F x = 0 := by
    funext j
    have eq := congrFun zero (Fin.natAdd Sᶜ.card j)
    change Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x) (Fin.natAdd Sᶜ.card j) = 0 at eq
    rw [Fin.append_right] at eq
    exact eq
  have low := (ps.kernel (keepOn S x) hx).mp hz
  rw [ins] at low
  exact (mem_lower.mp low).1

theorem restoreInput : RestoreInput := by
  intro n p U S F ps
  have sub : U ≤ allowedWords U S := fun x hx ↦ mem_upper.mpr ⟨x,hx,rfl⟩
  refine le_antisymm ?_ (le_inf sub (Submodule.le_comap_map _ _))
  rintro x ⟨ad,y,hy,eq⟩
  have hm := ker_mem ps ((allowedWords U S).sub_mem ad (sub hy)) (by rw [map_sub,eq,sub_self])
  simpa only [sub_add_cancel] using U.add_mem hm hy

private theorem pull_le {m : ℕ} (P : Space n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (X Y : Space m) :
    deficit (P ⊓ X.comap f) (P ⊓ Y.comap f) ≤ deficit X Y := by
  have eq (Z : Space m) : P ⊓ Z.comap f = P ⊓ (Z ⊓ P.map f).comap f := by
    ext x
    exact ⟨fun a ↦ ⟨a.1,a.2,⟨x,a.1,rfl⟩⟩,fun a ↦ ⟨a.1,a.2.1⟩⟩
  rw [eq X,eq Y,deficit_inf_comap_of_le_map P f inf_le_right inf_le_right]
  exact deficit_inf_le X Y _

theorem expandCost : ExpandCost := by
  intro n p U S F R ps
  calc
    _ = codimSum (expand U S F (U.map (send S F))) (expand U S F R) := by rw [restoreInput ps]
    _ ≤ _ := Nat.add_le_add (pull_le _ _ _ _) (pull_le _ _ _ _)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
