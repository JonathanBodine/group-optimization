import GeneralDeltaIP.WingPrune.Budget
import GeneralDeltaIP.WingCost.Results

/-! # The order and distance lost by pruning -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {P : Set ι → Prop} {p : ι → C} {M Y : Finset C} {F : Finset (Finset C)} {n : ℕ}

omit [Fintype ι] in
private theorem separated (p : ι → C) {Y Z : Finset C} (h : Disjoint Y Z) :
    Disjoint (region p Y) (region p Z) :=
  Set.disjoint_left.mpr fun _ hy hz ↦ Finset.disjoint_left.mp h hy hz

private theorem joined (t : Flag.Tangle B (smallBudget n) P)
    (small : ∀ S, cutOrder B S ≤ smallBudget n → P S → Flag.Small B S)
    {X Z : Finset C} (px : P (region p X)) (pz : P (region p Z))
    (h : order B p X + order B p Z ≤ smallBudget n) :
    Flag.Small B (region p X ∪ region p Z) := by
  have o := (cutOrder_union_le B (region p X) (region p Z)).trans h
  exact small _ o (t.union ((Nat.le_add_right ..).trans h) ((Nat.le_add_left ..).trans h) px pz o)

theorem pruning : Pruning := by
  intro ι C _ _ B P p M Y F n t small bad hy g
  obtain ⟨N,sub,card,abs⟩ := pinGroups B p Y F g.separate
  let Z := packed N
  have apart : Disjoint Y Z := by
    refine Finset.disjoint_left.mpr fun c hc hz ↦ ?_
    obtain ⟨A,hA,hcA⟩ := packed_iff.mp hz
    exact Finset.disjoint_left.mp (g.separate A (sub hA)) hc hcA
  have outside : ∀ A ∈ F \ N, Disjoint A (Y ∪ Z) := by
    intro A hA
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hA
    refine Finset.disjoint_left.mpr fun c hc h ↦ ?_
    rcases Finset.mem_union.mp h with y|z
    · exact Finset.disjoint_left.mp (g.separate A ha) y hc
    obtain ⟨D,hD,hcD⟩ := packed_iff.mp z
    exact Finset.disjoint_left.mp (g.disjoint _ ha _ (sub hD) (by rintro rfl; contradiction)) hc hcD
  obtain ⟨oZ,pZ⟩ := small_packed t hy g N sub card
  have hL := budget_le hy
  rw [add_mul,one_mul] at hL
  have := Nat.mul_le_mul_right (2 * order B p Y + 1) card
  have hYZ : order B p Y + order B p Z ≤ smallBudget n := by unfold Z; omega
  refine ⟨Z,F \ N,⟨apart,outside,?_,?_,?_⟩,?_⟩
  · exact fun A ha D hd ↦ g.disjoint A (Finset.mem_sdiff.mp ha).1 D (Finset.mem_sdiff.mp hd).1
  · intro c hout nex hb
    obtain ⟨A,ha,hc⟩ := g.cover c (bad c hb) (fun hy ↦ hout (Finset.mem_union_left _ hy))
    have hn : A ∉ N := fun hn ↦ hout (Finset.mem_union_right _ (packed_iff.mpr ⟨A,hn,hc⟩))
    exact nex (packed_iff.mpr ⟨A,Finset.mem_sdiff.mpr ⟨ha,hn⟩,hc⟩)
  · intro A hA
    have ha := (Finset.mem_sdiff.mp hA).1
    obtain ⟨oA,pA⟩ := small_group t hy g ha
    have dis := separated p (outside A hA)
    rw [region_union] at dis
    refine ⟨orderDrop B p Y Z A apart (outside A hA) (abs A hA) (g.tight A ha).2.le,
      chopSmall B _ _ _ (separated p apart) dis ?_ ?_⟩
    · exact (joined t small pA pZ (by omega)).1
    exact (joined t small pA g.small (by omega)).2
  have rY := (small _ (show order B p Y ≤ smallBudget n by omega) g.small).1
  have rYZ := (joined t small g.small pZ hYZ).2
  apply (chopCost B _ _ (separated p apart) rY rYZ).trans
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left hYZ _

end GroupOptimization.GeneralDeltaIP.Wing
