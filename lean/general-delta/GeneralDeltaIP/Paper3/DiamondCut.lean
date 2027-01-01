import GeneralDeltaIP.Paper3.DiamondLattice

/-!
# Directional cut imbalance on the rotated lattice
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
theorem end_inj : Injective (fun e : Tile n ↦ (exit e,e.1.2,e.2.2)) := by
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨i',a'⟩,⟨j',b'⟩⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨eq,rfl,rfl⟩ := eq
  have x := congrArg (fun p ↦ p.1.val) eq
  have y := congrArg (fun p ↦ p.2.val) eq
  cases a <;> simp [exit,corner,middle,edgeCoord,midCoord] at x y ⊢ <;> omega


def bit (A : Set (Place n)) (x : Place n) : ℤ := if x ∈ A then 1 else 0

theorem charge (v : Tile n → Place n)
    (inj : Injective (fun e ↦ (v e,e.1.2,e.2.2))) (K : Set (Place n)) :
    ∑ e, bit K (v e) ≤ 4 * (K.ncard : ℤ) := by
  let T := (Set.univ : Set (Tile n)) ∩ v ⁻¹' K
  let f : T → ↥K × Bool × Bool := fun e ↦ (⟨v e.val,e.property.2⟩,e.val.1.2,e.val.2.2)
  have mono : Injective f := by
    intro x y h
    apply Subtype.ext
    apply inj
    exact congrArg (fun p : ↥K × Bool × Bool ↦ (p.1.val,p.2)) h
  have bound := Fintype.card_le_of_injective _ mono
  simp only [Fintype.card_prod,Fintype.card_bool] at bound
  have eq : ∑ e, bit K (v e) = (Fintype.card T : ℤ) := by
    simp [bit,T,show v ⁻¹' K = {e | v e ∈ K} from rfl]
  rw [eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  omega

def front (n : ℕ) := {p : Place n | p.1.val = 0}
def back (n : ℕ) := {p : Place n | p.1.val = 2*n}

theorem row_gap (A : Set (Place n)) (first : front n ⊆ A) (last : Disjoint (back n) A)
    (j : Fin n × Bool) :
    (∑ i : Fin n × Bool, (bit A (entry (i,j)) - bit A (exit (i,j)))) = 1 := by
  let c (x : ℕ) := place n (2*x) (edgeCoord j).val
  have point (i : Fin n) :
      (∑ t : Bool, (bit A (entry ((i,t),j)) - bit A (exit ((i,t),j)))) =
      bit A (c i.val) - bit A (c (i.val+1)) := by
    have lc : corner ((i,false),j) = c i.val := by
      apply Prod.ext
      · apply Fin.ext
        simp [corner,c,edgeCoord,place]
      apply Fin.ext
      exact (place_snd (by omega)).symm
    have rc : corner ((i,true),j) = c (i.val+1) := by
      apply Prod.ext
      · apply Fin.ext
        simp [corner,c,edgeCoord,place]
        omega
      apply Fin.ext
      exact (place_snd (by omega)).symm
    simp [entry,exit,lc,rc,show middle ((i,false),j) = middle ((i,true),j) from rfl]
    ring
  have top : c 0 ∈ A := first (by simp [c,front,place])
  have bot : c n ∉ A := Set.disjoint_left.mp last (by simp [c,back,place])
  rw [Fintype.sum_prod_type]
  simp_rw [point]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ bit A (c x) - bit A (c (x+1))),Finset.sum_range_sub']
  simp [bit,top,bot]

theorem gap (A : Set (Place n)) (first : front n ⊆ A) (last : Disjoint (back n) A) :
    (∑ e, (bit A (entry e) - bit A (exit e))) = 2 * (n:ℤ) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [row_gap A first last,mul_comm]

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
