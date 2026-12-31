import GeneralDeltaChallenges.BrickBound
import GeneralDeltaChallenges.PartialDevice
import GeneralDeltaIP.Grid.Rank

/-! # Independent boundary tests in each colour class -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Relations PartialDevice Finset
open scoped Classical

variable {E J C : Type} [Fintype E] [Fintype J] {U : Space E} {b : J → Set E} {c : J → C}

omit [Fintype E] in
private theorem embed_read (S : Set E) (x : Bits E) :
    embed S (restrictCoords (ZMod 2) S x) = S.indicator x := by
  funext i
  by_cases hi : i ∈ S <;> simp [embed,restrictCoords,Set.indicator,hi]

/-- On one colour the witnesses give a coordinate system of tests
annihilating all words supported entirely on the chosen shore. -/
private theorem one_colour (detect : Detects U b c) (S : Set E) (a : C) :
    Nat.card ↥{i ∈ mixed b S | c i = a} ≤ cutOrder U S := by
  let A := {i ∈ mixed b S | c i = a}
  choose z hz sub x hx one off using fun i : A ↦ detect S i.val i.property.1
  let test (i : A) : Bits S →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ z i ⬝ᵥ embed S y
      map_add' := fun y w ↦ by rw [map_add,dotProduct_add]
      map_smul' := fun r y ↦ by rw [map_smul,dotProduct_smul]; rfl }
  apply card_le_cutOrder_of_forms U S test
  · intro y hy i
    obtain ⟨v,hv,zero,rfl⟩ := mem_sectionSpace.mp hy
    have eq : S.indicator v = v := by
      funext e
      by_cases he : e ∈ S
      · exact Set.indicator_of_mem he v
      exact (Set.indicator_of_notMem he v).trans (congrFun zero ⟨e,he⟩).symm
    change z i ⬝ᵥ embed S (restrictCoords (ZMod 2) S v) = 0
    rw [embed_read,eq,dotProduct_comm]
    exact mem_dual.mp (hz i) v hv
  intro i
  refine ⟨x i,hx i,fun j ↦ ?_⟩
  change z j ⬝ᵥ embed S (restrictCoords (ZMod 2) S (x i)) = _
  rw [embed_read]
  split
  · next eq => subst j; exact one i
  next ne =>
    have zero := off i j.val (j.property.2.trans i.property.2.symm)
      (fun eq ↦ ne (Subtype.ext eq.symm))
    apply sum_eq_zero
    intro e _
    by_cases he : z j e = 0
    · rw [he,zero_mul]
    simp [Set.indicator,zero e (sub j he)]

theorem bound : Bound := by
  intro E J C _ _ _ U b c detect S
  calc
    _ = ∑ _i ∈ (mixed b S).toFinset, (1 : ℕ) := by
      rw [sum_const,smul_eq_mul,mul_one,Set.toFinset_card,← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    _ ≤ ∑ _a : C, cutOrder U S := by
      rw [← sum_fiberwise (mixed b S).toFinset c]
      refine sum_le_sum fun a _ ↦ ?_
      have eq : (mixed b S).toFinset.filter (fun i ↦ c i = a) =
          {i ∈ mixed b S | c i = a}.toFinset := by ext; simp
      rw [sum_const,smul_eq_mul,mul_one,eq,Set.toFinset_card,← Nat.card_eq_fintype_card]
      exact one_colour detect S a
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Nat.card_eq_fintype_card]

end GroupOptimization.GeneralDeltaIP.Brick
