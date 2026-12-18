module

public import GroupOptimization.Wall.Square
import all GroupOptimization.EP.ExteriorAccess

/-!
# One selection per nontrivial character

Choosing a maximal proper overgroup of a character kernel makes
WallAccess's overgroup type a singleton. Each family can mark its own
endpoint atoms. We only take the union when choosing the common
return interval. This avoids enumeration of arbitrary subgroups.
-/

namespace GroupOptimization.Wall

open GainGraphs WallAccess Sizes Finset
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {w m h : ℕ}
    [AddCommGroup G] [Fintype G] {K M : AddSubgroup G}

public abbrev Test (K : AddSubgroup G) := {χ : Character K // χ ≠ 1}

public theorem test_card (K : AddSubgroup G) :
    Fintype.card (Test K) = Fintype.card (G ⧸ K) - 1 := by
  unfold Test
  rw [Fintype.card_subtype_compl (· = 1),Fintype.card_subtype_eq,(characterLaw K).1]

private theorem one (hm : IsCoatom M) : Fintype.card (Overgroup M) ≤ 1 := by
  have eq (L : Overgroup M) : L.val = M :=
    (L.property.1.eq_or_lt.resolve_right (fun hl ↦ L.property.2 (hm.2 _ hl))).symm
  exact Fintype.card_le_one_iff.mpr fun a b ↦ Subtype.ext ((eq a).trans (eq b).symm)

private theorem select (W : InteriorWall D w) (hm : 2 ≤ m) (hj : Fintype.card G ≤ m)
    (hu : IsCoatom M) (F : Overgroup M → Fin (N m) → Walk D)
    (hf : ∀ L, LiftedFamily W L.val (F L)) :
    ∃ S : Selection D w M (pieceCount (Fintype.card G)) (N m),
      MarkedPieces W F S ∧ (marks S).card ≤ 2 * P m := by
  let j := Fintype.card G
  let p := pieceCount j
  let ι := Overgroup M × Fin p
  have hslots : Fintype.card ι ≤ p := by
    simpa [ι] using Nat.mul_le_mul_right p (one hu)
  have hN : (2*j+1) * Fintype.card ι < N m :=
    (Nat.mul_le_mul_left _ hslots).trans_lt (slots hm hj)
  obtain ⟨f,hvalid,hinj,hdis⟩ := partial_marking W
    (fun i : ι ↦ i.1.val) (fun i : ι ↦ F i.1)
    (fun i ↦ ⟨(hf i.1).2.1,(hf i.1).2.2.2⟩) hN univ
  let S : Selection D w M p (N m) :=
    { parent := fun L ↦ ⟨fun t ↦ (f (L,t)).parent, fun r s he ↦
        congrArg Prod.snd (hinj (mem_univ (L,r)) (mem_univ (L,s)) he)⟩
      piece := fun i ↦ (f i).walk
      firstAtom := fun i ↦ (f i).firstAtom
      lastAtom := fun i ↦ (f i).lastAtom }
  have hmarks : marks S = partialMarks univ f := by
    ext a
    simp only [marks,mem_filter,mem_univ,true_and,partialMarks,mem_biUnion]
    rfl
  have few : (marks S).card ≤ 2 * p := by
    rw [hmarks,mul_comm]
    refine (card_biUnion_le_card_mul _ _ _ (fun i _ ↦ (f i).card_atoms)).trans
      (Nat.mul_le_mul_right _ ?_)
    rwa [card_univ]
  refine ⟨S,⟨?_,fun i j hn ↦ hdis (mem_univ i) (mem_univ j) hn,?_⟩,?_⟩
  · intro i
    rw [hmarks]
    exact hvalid i (mem_univ _)
  · exact few.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  · have : p ≤ P m := by unfold p pieceCount j P; gcongr; decide
    exact few.trans (Nat.mul_le_mul_left _ this)

public structure Family (W : InteriorWall D w) (m : ℕ) (χ : Test K) where
  upper : AddSubgroup G
  contains : characterKernel K χ.val ≤ upper
  proper : upper ≠ ⊤
  walks : Overgroup upper → Fin (N m) → Walk D
  lifted : ∀ M, LiftedFamily W M.val (walks M)
  selected : Selection D w upper (pieceCount (Fintype.card G)) (N m)
  marked : MarkedPieces W walks selected
  few : (marks selected).card ≤ 2 * P m

variable {W : InteriorWall D w}

public theorem Ready.family [Fintype V] [Fintype E] (r : Ready W m h K)
    (hm : 2 ≤ m) (hj : Fintype.card G ≤ m) (χ : Test K) : Nonempty (Family W m χ) := by
  have hp := ((characterLaw K).2.2 χ.val χ.property).2
  obtain ⟨M,hu,hM⟩ := (eq_top_or_exists_le_coatom _).resolve_left hp
  have lift (L : Overgroup M) :=
    lifted_of_surviving L.val W (surviving_of_cycleAccess W _ _ (r.nails L.val L.property.2))
  choose F hf using lift
  obtain ⟨S,hS,hs⟩ := select W hm hj hu F hf
  exact ⟨⟨M,hM,hu.1,F,hf,S,hS,hs⟩⟩

public theorem family_bound (hj : Fintype.card G ≤ m) (F : ∀ χ : Test K, Family W m χ) :
    (univ.biUnion fun χ ↦ marks (F χ).selected).card ≤ J m := by
  refine (card_biUnion_le_card_mul _ _ _ (fun χ _ ↦ (F χ).few)).trans ?_
  rw [card_univ,test_card]
  have hq : Fintype.card (G ⧸ K) ≤ m :=
    (Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective K)).trans hj
  exact (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans hq)).trans_eq (by unfold J; ring)

end GroupOptimization.Wall
