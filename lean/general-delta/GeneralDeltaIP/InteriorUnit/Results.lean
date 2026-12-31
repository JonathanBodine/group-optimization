import GeneralDeltaChallenges.InteriorLift
import GeneralDeltaIP.Binary.Projection

/-! # Lifting a unit on the pinned edges of a graphic presentation

Keep the potential on just one quotient vertex. Its two possible shifts
have disjoint supports on the marked edges and share at most three
incident edges between them.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Binary Relations Function Clique
open scoped Classical

namespace UnitLift

variable {E I V J : Type}

def shift (q : V → J) (j : J) (u : Bits V) (b : ZMod 2) : Bits V :=
  fun v ↦ if q v = j then u v + b else 0

theorem sparse [Fintype I] (a z : I → V) (q : V → J)
    (thin : ThinGraph (q ∘ a) (q ∘ z)) (j : J) (u : Bits V) :
    ∃ b, (support (cuts a z (shift q j u b))).ncard ≤ 1 := by
  let S (b : ZMod 2) := support (cuts a z (shift q j u b))
  have hit (b) (i) (hi : i ∈ S b) : q (a i) = j ∨ q (z i) = j := by
    change shift q j u b (a i) + shift q j u b (z i) ≠ 0 at hi
    by_contra! off
    exact hi (by simp [shift,off.1,off.2])
  have dis : Disjoint (S 0) (S 1) := by
    refine Set.disjoint_left.mpr fun i h k ↦ ?_
    have active := hit _ _ h
    have ne : q (a i) ≠ q (z i) := thin.1 i
    have bit : ∀ x : ZMod 2, x ≠ 0 → x + 1 ≠ 0 → False := by decide
    change shift q j u 0 (a i) + shift q j u 0 (z i) ≠ 0 at h
    change shift q j u 1 (a i) + shift q j u 1 (z i) ≠ 0 at k
    rcases active with rfl|rfl
    · simp [shift,Ne.symm ne] at h k
      exact bit _ h k
    simp [shift,ne] at h k
    exact bit _ h k
  have sub : S 0 ∪ S 1 ⊆ {i | (q ∘ a) i = j ∨ (q ∘ z) i = j} :=
    Set.union_subset (fun _ ↦ hit 0 _) (fun _ ↦ hit 1 _)
  have bound := (Set.ncard_le_ncard sub).trans (thin.2 j)
  rw [Set.ncard_union_eq dis] at bound
  by_cases small : (S 0).ncard ≤ 1
  · exact ⟨0,small⟩
  exact ⟨1,show (S 1).ncard ≤ 1 by omega⟩

theorem unit {x : Bits I} [Fintype I] (small : (support x).ncard ≤ 1) :
    x = 0 ∨ ∃ i, x = Pi.single i 1 := by
  by_cases h : x = 0
  · exact .inl h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine .inr ⟨i,funext fun j ↦ ?_⟩
  by_cases eq : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hi
  rw [Pi.single_eq_of_ne eq]
  exact by_contra fun nz ↦ eq (Set.ncard_le_one_iff_subsingleton.mp small nz hi)

end UnitLift

theorem liftUnit : LiftUnit := by
  intro E I V J _ a z P f q pins thin U free e he
  let y : Bits E := Pi.single e 1
  have mem : restrictCoords (ZMod 2) P y ∈ project U P := by rw [free]; trivial
  obtain ⟨_,⟨u,rfl⟩,read⟩ := mem_project.mp mem
  obtain ⟨b,small⟩ := UnitLift.sparse (a ∘ f) (z ∘ f) q thin (q (a e)) u
  refine ⟨_,⟨UnitLift.shift q (q (a e)) u b,rfl⟩,?_,UnitLift.unit small⟩
  intro i hi
  have eq : u (a i) + u (z i) = y i := congrFun read ⟨i,hi⟩
  change UnitLift.shift q (q (a e)) u b (a i) + UnitLift.shift q (q (a e)) u b (z i) = y i
  by_cases same : q (a i) = q (a e)
  · unfold UnitLift.shift
    rw [ite_eq_left same,ite_eq_left ((pins i hi).symm.trans same),
      add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,eq]
  have diff : i ≠ e := fun h ↦ same (h ▸ rfl)
  simp [UnitLift.shift,← pins i hi,same,y,diff]

end GroupOptimization.GeneralDeltaIP.Interior
