import GeneralDeltaIP.AstraWalks.Marking

/-! # Two-coordinate damage accounting, including repeated walks and cyclic indices -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
open Finset
open scoped Classical

variable {V A W H K : Type} {g m t M P T : ℕ}

variable {D : Data V A W} {C : Clan D g P} {B : Finset A} {η : Piece W A}

variable {atom : V → Option A}

theorem Axis.dirty_count (R : Axis V A H atom) (X : Finset V) :
    (R.dirty X).card ≤ 2*X.card := by
  rw [mul_comm]
  apply card_biUnion_le_card_mul
  intro v _
  cases atom v with
  | none => simp
  | some a => exact R.degree a

theorem Axis.close_count (R : Axis V A H atom) (X : Finset V) :
    (R.close X).card ≤ 14*X.card :=
  (card_biUnion_le_card_mul _ _ _ (fun i _ ↦ R.width i)).trans
    ((Nat.mul_le_mul_right 7 (R.dirty_count X)).trans (by omega))

theorem Axis.survival (R : Axis V A H atom) (X : Finset V) : R.safe X := by
  intro i h
  have u (a) (m : i ∈ R.inc a) (x) (n : x ∈ X) (e : atom x = some a) : False :=
    h (mem_biUnion.mpr ⟨x,n,by rw [e]; exact m⟩)
  refine ⟨u,?_⟩
  intro x n y
  obtain ⟨a,e,m⟩ := R.cover _ _ y
  exact u a m x n e

theorem spoiled_count [Fintype A] {R : Axis V A H atom} {S : Axis V A K atom}
    (f : few R S) (X : Finset V) : (spoiled R S X).card ≤ 5*(14*X.card)^2 := by
  let L := R.close X ×ˢ S.close X
  let T := fun ij : H × K ↦ univ.filter fun a ↦ R.assign a = ij.1 ∧ S.assign a = ij.2
  have inc : spoiled R S X ⊆ L.biUnion T := by
    intro a m
    exact mem_biUnion.mpr ⟨(R.assign a,S.assign a),mem_product.mpr (mem_filter.mp m).2,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  refine (card_le_card inc).trans ((card_biUnion_le_card_mul _ _ 5 (fun ij _ ↦ f ij.1 ij.2)).trans ?_)
  rw [show L.card = _ from card_product ..,mul_comm _ 5,pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (R.close_count X) (S.close_count X))

variable {U : Fin t → Clan D g P} {z : Fin t → Fin M → Piece W A}

theorem Chosen.escapes (h : Chosen U B z) (u : Fin t) (X : Finset V) (S : Finset A)
    (room : X.card*(2*g)+S.card < M) :
    ∃ k, (∀ x ∈ X, ¬ (z u k).visits D x) ∧ Disjoint (z u k).ends S := by
  let hits := fun x ↦ univ.filter fun k ↦ (z u k).visits D x
  let ends := fun a ↦ univ.filter fun k ↦ a ∈ (z u k).ends
  have few (x) : (hits x).card ≤ 2*g := by
    refine (card_le_card_of_injOn (fun k ↦ (z u k).walk) ?_ (h.distinct u).injOn).trans
      ((U u).congestion x)
    intro k m
    obtain ⟨i,_,r,e⟩ := (mem_filter.mp m).2
    have a := h.good u k
    exact mem_filter.mpr ⟨a.1,i,r.trans a.2.2.1,e⟩
  have one (a) : (ends a).card ≤ 1 := by
    refine card_le_one.mpr fun k m l n ↦ ?_
    by_contra ne
    exact disjoint_left.mp (h.separate u k u l (fun e ↦ ne (congrArg Prod.snd e)))
      (mem_filter.mp m).2 (mem_filter.mp n).2
  have bound := (card_union_le (X.biUnion hits) (S.biUnion ends)).trans
    (Nat.add_le_add (card_biUnion_le_card_mul X hits _ (fun x _ ↦ few x))
      (card_biUnion_le_card_mul S ends _ (fun a _ ↦ one a)))
  rw [mul_one] at bound
  obtain ⟨k,_,away⟩ := exists_mem_notMem_of_card_lt_card
    (bound.trans_lt (show X.card*(2*g)+S.card < (univ : Finset (Fin M)).card by simpa))
  refine ⟨k,fun x i v ↦ away (mem_union_left _
    (mem_biUnion.mpr ⟨x,i,mem_filter.mpr ⟨mem_univ _,v⟩⟩)),?_⟩
  exact disjoint_left.mpr fun a e s ↦ away (mem_union_right _
    (mem_biUnion.mpr ⟨a,s,mem_filter.mpr ⟨mem_univ _,e⟩⟩))

theorem damage : Damage := by
  intro V A W H K _ g m t D C B z h R S f X n
  have size := spoiled_count f X
  refine ⟨R.dirty_count X,S.dirty_count X,size,R.survival X,S.survival X,fun u ↦
    h.escapes u X _ ?_⟩
  calc
    _ ≤ X.card*(2*g)+5*(14*X.card)^2 := Nat.add_le_add le_rfl size
    _ ≤ m*(2*g)+5*(14*m)^2 := by gcongr
    _ < pieces g m := by unfold pieces; nlinarith [Nat.zero_le (g*m^2)]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
