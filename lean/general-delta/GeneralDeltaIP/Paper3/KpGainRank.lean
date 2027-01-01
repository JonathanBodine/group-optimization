import GeneralDeltaIP.Paper3.KpTighten
import GeneralDeltaIP.CliqueEdges.Simple

/-! # Independent errors forced by disjoint four-point columns -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

namespace Gain

omit [Fintype M] in
theorem light_union (y : T → Bits M) (small : ∀ i, wt (y i) ≤ 2) (S : Set T) :
    (⋃ i ∈ S, support (y i)).ncard ≤ 2 * S.ncard := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => simp
  | @insert i S hi _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hi]
    exact (Set.ncard_union_le ..).trans ((Nat.add_le_add (small i) ih).trans
      (by rw [Nat.mul_add,mul_one,Nat.add_comm]))

/-- The correction vectors of a family with disjoint four-point restrictions
are independent. Any dependence would have to cover four positions per
participating vector with only two positions per vector. -/
theorem independent_errors (a : T × Fin 4 ↪ M) (D : Space M)
    (x : T → Bits M) (block : ∀ i j t, x j (a (i,t)) = if j = i then 1 else 0)
    (edit : ∀ i, ∃ u ∈ D, ∃ y, x i = u + y ∧ (wt y = 0 ∨ wt y = 2)) :
    Fintype.card T ≤ finrank (ZMod 2) D := by
  choose u mem y eq small using edit
  let z (i) : D := ⟨u i,mem i⟩
  suffices ind : LinearIndependent (ZMod 2) z from ind.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c van i
  by_contra ne
  let S := support c
  let Q := ⋃ j ∈ S, support (y j)
  have full (j) (hj : j ∈ S) (t) : a (j,t) ∈ Q := by
    by_contra outside
    have rel : ∑ b, c b * u b (a (j,t)) = 0 := by
      have h := congrArg (fun v : D ↦ v.val (a (j,t))) van
      simpa only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,
        smul_eq_mul,ZeroMemClass.coe_zero,Pi.zero_apply,z] using h
    have value (b) : c b * u b (a (j,t)) = if b = j then c j else 0 := by
      by_cases nz : b ∈ S
      · have hit : y b (a (j,t)) = 0 := by
          by_contra h
          exact outside (Set.mem_iUnion₂.mpr ⟨b,nz,h⟩)
        have entry := block j b t
        rw [eq,Pi.add_apply,hit,add_zero] at entry
        rw [entry]
        by_cases e : b = j <;> simp [e]
      have diff : b ≠ j := fun h ↦ nz (h ▸ hj)
      simp [not_ne_iff.mp (show ¬ c b ≠ 0 from nz),diff]
    simp only [value,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at rel
    exact hj rel
  let embed : S × Fin 4 → Q := fun v ↦ ⟨a (v.1.val,v.2),full _ v.1.property _⟩
  have inj : Injective embed := by
    intro b c h
    have same : (b.1.val,b.2) = (c.1.val,c.2) := a.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (Prod.mk.inj same).2
  have large := Fintype.card_le_of_injective embed inj
  rw [Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq] at large
  have upper : Q.ncard ≤ 2 * S.ncard := light_union y (fun b ↦ by rcases small b with h|h <;> omega) S
  have pos := (Set.ncard_pos (Set.toFinite _)).mpr (show S.Nonempty from ⟨i,ne⟩)
  omega

end Gain

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
