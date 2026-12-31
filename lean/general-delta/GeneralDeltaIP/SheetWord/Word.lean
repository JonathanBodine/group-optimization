import GeneralDeltaChallenges.Feedback
import GeneralDeltaIP.LiveFlow.Results

/-! # A live set on a single sheet exports a zero-sum word

Choose a permutation of successors inside the live set. A dart
cannot serve two successors, since choosing both orientations would
put opposite literals on the sheet. Its signed contribution is the
difference of the two endpoint atoms in either orientation.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

variable {V : Type} {S : Finset (State V)} {x y z w : State V} {e : Dart V}

private theorem mate_neg (x : State V) : atom (mate x) = -atom x := by
  obtain ⟨v, b⟩ := x
  funext u
  cases b <;> by_cases h : u = v <;> simp [atom, mate, sgn, h]

theorem Dart.Goes.value (g : e.Goes x y) : e.val = atom x - atom y := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  rw [mate_neg, mate_neg, neg_sub_neg]
  rfl

private theorem unique_start (sheet : Sheet S) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hw : w ∈ S) (a : e.Goes x y) (b : e.Goes z w) : x = z := by
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (sheet _ hx hw).elim
  · exact (sheet _ hz hy).elim
  rfl

private theorem ends (hx : x ∈ S) (hy : y ∈ S) (a : e.Goes x y) :
    e.tail.1 ∈ sites S ∧ e.head.1 ∈ sites S := by
  classical
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨mem_image_of_mem Prod.fst hx, mem_image_of_mem Prod.fst hy⟩
  exact ⟨mem_image.mpr ⟨_, hy, rfl⟩, mem_image.mpr ⟨_, hx, rfl⟩⟩

theorem sheetWord : SheetWord := by
  classical
  intro V I _ f S sheet live
  obtain ⟨T, sub, ne, g, perm, step⟩ := Packing.permuting_successors live
  have next (x) (hx : x ∈ T) : g x ∈ S :=
    sub (perm ▸ mem_image_of_mem g hx)
  have edge (x) (hx : x ∈ T) : ∃ i, (f i).Goes x (g x) := step x hx
  obtain ⟨x₀, hx₀⟩ := ne
  obtain ⟨i₀, _⟩ := edge x₀ hx₀
  let a (x) := if hx : x ∈ T then (edge x hx).choose else i₀
  have goes (x) (hx : x ∈ T) : (f (a x)).Goes x (g x) := by
    simp only [a, dite_eq_left hx]
    exact (edge x hx).choose_spec
  have inj : Set.InjOn a T := by
    intro x hx y hy eq
    exact unique_start sheet (sub hx) (next x hx) (sub hy) (next y hy)
      (goes x hx) (eq.symm ▸ goes y hy)
  refine ⟨T.image a, ⟨_, mem_image_of_mem a hx₀⟩, ?_, ?_⟩
  · have same : ∑ x ∈ T, atom (g x) = ∑ x ∈ T, atom x := by
      have ig : Set.InjOn g T := card_image_iff.mp (congrArg Finset.card perm)
      rw [← sum_image ig, perm]
    rw [sum_image inj]
    calc
      _ = ∑ x ∈ T, (atom x - atom (g x)) := sum_congr rfl fun x hx ↦ (goes x hx).value
      _ = 0 := by rw [sum_sub_distrib, same, sub_self]
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  exact ends (sub hx) (next x hx) (goes x hx)

end GroupOptimization.GeneralDeltaIP.Flow
