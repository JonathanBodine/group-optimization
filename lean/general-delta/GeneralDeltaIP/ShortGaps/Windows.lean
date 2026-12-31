import GeneralDeltaIP.ShortGaps.Thresholds

/-! # A bounded chain with a short window around every critical vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable [Fintype I] {A : Finset V} {F : Finset (Finset V)} {R B C : ℝ}

theorem windows (safe : ∀ t : ℝ, ∃ s : ℝ, t ≤ s ∧ s ≤ t+B ∧ D.Anchor (above h s))
    (near : ∀ x, D.Critical x → ∃ y ∈ A, |h x - h y| ≤ R) :
    ∃ F, F.card ≤ 2*A.card+2 ∧ D.Barriers F ∧ D.Windows F h (2*R+2*B+1) := by
  obtain ⟨bot,top⟩ := outer safe
  choose s low high anchor using safe
  let l y := s (h y - R - B)
  let u y := s (h y + R + 1)
  let left := A.image fun y ↦ above h (l y)
  let right := A.image fun y ↦ above h (u y)
  let F := insert ∅ (insert (univ : Finset V) (left ∪ right))
  refine ⟨F,?_,?_,?_⟩
  · have a : left.card ≤ A.card := card_image_le
    have b : right.card ≤ A.card := card_image_le
    have c := card_union_le left right
    have d := card_insert_le (univ : Finset V) (left ∪ right)
    have e := card_insert_le ∅ (insert (univ : Finset V) (left ∪ right))
    unfold F
    omega
  · refine barriers (h := h) _ (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) ?_
    intro X hx
    rcases mem_insert.mp hx with rfl|hx
    · exact bot
    rcases mem_insert.mp hx with rfl|hx
    · exact top
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact ⟨l y,rfl,anchor _⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ⟨u y,rfl,anchor _⟩
  · intro x hx
    obtain ⟨y,hy,gap⟩ := near _ hx
    have xl := abs_le.mp gap
    refine ⟨l y, u y, ?_, ?_, ?_, ?_, ?_⟩
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem _ hy)))
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem _ hy)))
    · unfold l
      linarith [high (h y - R - B)]
    · unfold u
      linarith [low (h y + R + 1)]
    unfold l u
    linarith [high (h y + R + 1), low (h y - R - B)]

end GroupOptimization.GeneralDeltaIP.Packing.CutSystem
