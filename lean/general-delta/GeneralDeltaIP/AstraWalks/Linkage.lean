import GeneralDeltaIP.AstraWalks.ListCost

/-! # Linkage across any split in the position graph -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}

open Relation

variable {M : Tracks} {D E : Set ℕ} {z : ℕ}


variable {c : ℕ}

theorem capacity (o : T.Orderly L) (few : T.FewReturns L c) (s : M ⊆ L) :
    T.Capacity M (pathBound c M.card) := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    intro X x z J A D sep h
    have inside := erase_subset X M
    have sub := inside.trans s
    have old := ih _ (erase_ssubset x) sub
    let B := A.filter (fun j ↦ z ∉ D j)
    have inc : B ⊆ A := filter_subset _ _
    have ex (j) (u : j ∈ B) := peel o s x (h j (inc u)) (mem_filter.mp u).2
    have v := excursion_cost o s x (sep.sub inc) old few ex
    rw [← card_filter_add_card_filter_not (s := A) (fun j ↦ z ∈ D j)]
    have eq : M.card = (M.erase X).card + 1 := (card_erase_add_one x).symm
    apply (Nat.add_le_add (sep.cost z) v).trans
    rw [eq,pathBound]
    apply Nat.add_le_add_left
    rw [show (M.erase X).card+1+1 = (M.erase X).card+2 from rfl]
    have b : 1 ≤ 2^((M.erase X).card + 1) := Nat.one_le_two_pow
    exact (Nat.le_mul_of_pos_left _ b).trans (le_of_eq (by ac_rfl))

theorem linkageBound : LinkageBound := by
  intro V I f S T L c o few M s X x z n D p
  have cost := capacity o few s X x z (univ : Finset (Fin n)) (fun i ↦ Sum.inl ⁻¹' D i)
    (fun i _ j _ ne ↦ Disjoint.preimage _ (p.1 ne)) (fun i _ ↦ fromNet x (p.2 i))
  simpa using cost

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
