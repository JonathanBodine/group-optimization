import GeneralDeltaIP.Paper3.SparseFrame

/-!
# The ratio alphabet and a characteristic-zero support bound
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

variable [Fintype V]

/-- Switching any subset into a single branch keeps its shifted sum
in the one-dimensional minor alphabet (with zero adjoined). -/
theorem subsetSums [Fintype R] (even : Even A) (h : Palette (system a z A) C)
    {x : R → V} (inj : Injective x) (move : Switch.Movable a z x (fun _ ↦ ()))
    (i : I) : ∃ d : K, ∀ P : Finset R, d + ∑ j ∈ P, A i (x j) ∈ insert 0 C := by
  obtain ⟨base,run⟩ := move
  obtain ⟨ref,_,fixed,initial⟩ := run (fun _ ↦ false)
  refine ⟨grouped A ref i (),fun P ↦ ?_⟩
  obtain ⟨t,star,same,hit⟩ := run (fun j ↦ decide (j ∈ P))
  let ch (v : V) :=
    (if t v = some () then A i v else 0) - (if ref v = some () then A i v else 0)
  have eq : (∑ j, ch (x j)) = grouped A t i () - grouped A ref i () := by
    rw [grouped,grouped,← sum_sub_distrib]
    refine Fintype.sum_of_injective x inj _ _ ?_ (fun j ↦ by by_cases hj : j ∈ P <;> simp [ch,hit,initial,hj])
    intro v off
    rw [same v off,fixed v off,sub_self]
  have sum : (∑ j ∈ P, A i (x j)) = ∑ j, ch (x j) := by
    have part : P = univ.filter (· ∈ P) := by ext; simp
    conv_lhs => rw [part, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ P <;> simp [ch,hit,initial,hj]
  rw [sum,eq,add_sub_cancel]
  exact Palette.entry (Palette.below h (starMinor even star)) i ()

def differences (C : Finset K) :=
  ((insert 0 C) ×ˢ (insert 0 C)).image (fun p ↦ p.1 - p.2)

theorem card_differences (C : Finset K) : (differences C).card ≤ (C.card+1)^2 := by
  apply card_image_le.trans
  rw [card_product,pow_two]
  exact Nat.mul_le_mul (card_insert_le ..) (card_insert_le ..)

theorem letter (even : Even A) (pal : Palette (system a z A) C)
    (mob : Switch.Mobile a z T h) (two : 2 ≤ h) {v : V} (hv : v ∈ T) (i : I) :
    A i v ∈ differences C := by
  let x : Unit → V := fun _ ↦ v
  have move := mob (R := Unit) (J := Unit) (by simpa using two) x id
    (injective_of_subsingleton _) (by simpa [x] using hv)
  obtain ⟨d,sum⟩ := subsetSums even pal (injective_of_subsingleton _) move i
  have h0 : d ∈ insert 0 C := by simpa using sum ∅
  have h1 : d + A i v ∈ insert 0 C := by simpa [x] using sum univ
  exact mem_image.mpr ⟨(d + A i v,d),mem_product.mpr ⟨h1,h0⟩,by simp⟩

/-- A nonempty finite set in characteristic zero cannot be invariant
under translation by a nonzero scalar. -/
theorem nextValue [CharZero K] (B : Finset K) (pos : 0 < B.card) (v : K) (nv : v ≠ 0) :
    ∃ b ∈ B, b+v ∉ B := by
  by_contra! all
  have closed : B.image (· + v) ⊆ B := image_subset_iff.mpr all
  have inj : Injective (· + v) := fun _ _ eq ↦ add_right_cancel eq
  have eq : B.image (· + v) = B :=
    eq_of_subset_of_card_le closed (card_image_of_injective _ inj).symm.le
  have eq' := congrArg (fun Q : Finset K ↦ ∑ x ∈ Q, x) eq
  simp only [sum_image inj.injOn,sum_add_distrib,sum_const,nsmul_eq_mul] at eq'
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') nv) (add_left_cancel
    (eq'.trans (add_zero _).symm))

theorem manyValues [CharZero K] (f : R → K) (d : K) (P : Finset R)
    (nz : ∀ i ∈ P, f i ≠ 0) :
    ∃ B : Finset K, P.card+1 ≤ B.card ∧ ∀ b ∈ B, ∃ Q ⊆ P, d + ∑ i ∈ Q, f i = b := by
  induction P using Finset.induction_on with
  | empty => exact ⟨{d},by simp,fun b hb ↦ ⟨∅,by simp,by simpa using (mem_singleton.mp hb).symm⟩⟩
  | @insert i P fresh ih =>
    obtain ⟨B,size,sums⟩ := ih (fun j hj ↦ nz j (mem_insert_of_mem hj))
    obtain ⟨b,hb,off⟩ := nextValue B (by omega) (f i) (nz _ (mem_insert_self _ _))
    refine ⟨insert (b + f i) B,by rw [card_insert_of_notMem fresh,card_insert_of_notMem off]; omega,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · obtain ⟨Q,hQ,eq⟩ := sums b hb
      refine ⟨insert i Q,insert_subset_insert i hQ,?_⟩
      rw [sum_insert (fun hi ↦ fresh (hQ hi)),← eq]
      abel
    obtain ⟨Q,hQ,eq⟩ := sums z hz
    exact ⟨Q,hQ.trans (subset_insert _ _),eq⟩


theorem few [CharZero K] (even : Even A) (pal : Palette (system a z A) C)
    (mob : Switch.Mobile a z T h) (size : C.card+2 ≤ h) (i : I) :
    {v ∈ T | A i v ≠ 0}.ncard ≤ C.card := by
  by_contra! fail
  let S := {v ∈ T | A i v ≠ 0}
  have card : Fintype.card (Fin (C.card+1)) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Set.fintypeCard_eq_ncard]
    exact fail
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le card)
  let x : Fin (C.card+1) → V := Subtype.val ∘ f
  have inj : Injective x := Subtype.val_injective.comp f.injective
  have move := mob (by simp; omega) x (fun _ ↦ ()) inj
    (by rintro _ ⟨j,rfl⟩; exact (f j).property.1)
  obtain ⟨d,sum⟩ := subsetSums even pal inj move i
  obtain ⟨B,card',reach⟩ := manyValues (fun j ↦ A i (x j)) d univ
    (fun j _ ↦ (f j).property.2)
  have sub : B ⊆ insert 0 C := by
    intro b hb
    obtain ⟨Q,_,rfl⟩ := reach b hb
    exact sum Q
  have := (card_le_card sub).trans (card_insert_le ..)
  rw [card_univ,Fintype.card_fin] at card'
  omega

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
