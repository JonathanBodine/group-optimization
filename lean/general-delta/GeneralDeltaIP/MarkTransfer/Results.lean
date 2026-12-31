import GeneralDeltaIP.MarkTransfer.Assign
import GeneralDeltaIP.BlockClear.Results
import GeneralDeltaIP.WingFamily.Results

/-! # Transferring linkedness to the center (f3ce14c3d5be2631)

Assign each marked block by majority and each other block to any
determining shore. Clearing leaves the order of this whole-block cut
unchanged, and each of its two projected ranks is bounded separately.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Module Binary Block Wing Finset
open scoped Classical

namespace Majorities

theorem assign {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {P : Set ι → Prop}
    {p : ι → C} {I : Set ι} {M : Finset C} {e : ↥M → Fin 3 → ι}
    (sys : System B P p I)
    (reads : ∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c)) (S : Set ι) :
    ∃ T : Finset C, (∀ c : ↥M, c.val ∈ T ↔ votes (e c) S) ∧
      Knows (center B I) S (region p T) ∧ Knows (center B I) Sᶜ (region p T)ᶜ := by
  let T := univ.filter fun c : C ↦ if hc : c ∈ M then votes (e ⟨c,hc⟩) S
    else Knows (center B I) S (fiber p c)
  have mark (c : ↥M) : c.val ∈ T ↔ votes (e c) S := by simp [T,c.property]
  refine ⟨T,mark,?_,?_⟩
  · intro x hx zero i hi
    change p i ∈ T at hi
    by_cases hm : p i ∈ M
    · exact marked (reads ⟨p i,hm⟩) ((mark ⟨p i,hm⟩).mp hi) x hx zero i rfl
    have ok : Knows (center B I) S (fiber p (p i)) := by simpa [T,hm] using hi
    exact ok x hx zero i rfl
  intro x hx zero i hi
  change p i ∉ T at hi
  by_cases hm : p i ∈ M
  · have vote := (opposite _ _).mpr (mt (mark ⟨p i,hm⟩).mpr hi)
    exact marked (reads ⟨p i,hm⟩) vote x hx zero i rfl
  have bad : ¬ Knows (center B I) S (fiber p (p i)) := by simpa [T,hm] using hi
  exact ((either sys (p i) S).resolve_left bad) x hx zero i rfl

end Majorities

theorem transfer : Transfer := by
  intro ι C _ _ B P p I M e sys linked reads S
  obtain ⟨T,mark,left,right⟩ := Majorities.assign sys reads S
  have a : (side e univ S).card ≤ (M ∩ T).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro c hc
    exact mem_inter.mpr ⟨c.property,(mark c).mpr (mem_filter.mp hc).2⟩
  have b : (side e univ Sᶜ).card ≤ (M \ T).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro c hc
    have no := (Majorities.opposite _ _).mp (mem_filter.mp hc).2
    exact mem_sdiff.mpr ⟨c.property,mt (mark c).mp no⟩
  rw [add_zero]
  refine (Nat.mul_le_mul_left 2 (min_le_min a b)).trans ((linked T).trans ?_)
  unfold Wing.order
  rw [← (clear_eq B p I (region p T) sys.pins (region_whole p T)).2]
  exact Nat.sub_le_sub_right (Nat.add_le_add left.rank right.rank) _

end GroupOptimization.GeneralDeltaIP.Mark
