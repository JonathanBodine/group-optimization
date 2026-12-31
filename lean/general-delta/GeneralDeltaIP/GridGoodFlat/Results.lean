import GeneralDeltaIP.GridGoodFlat.Basic

/-! # Two-flat covers and projections of good flats -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q A B : Set E}

/-- Once the low flat is on one side of a cover, either that side spans
the high flat or the other side contains the whole spanning difference. -/
private theorem cover_step (h : Layer U P Q) (fa : Flat U A) (fb : Flat U B)
    (cov : Q ⊆ A ∪ B) (low : P ⊆ A) : Q ⊆ A ∨ Q ⊆ B := by
  by_cases sub : Q \ P ⊆ B
  · right
    exact (h.high.hull_eq_of_rank Set.sdiff_subset h.span).symm.subset.trans (fb.contains_hull sub)
  obtain ⟨e,⟨eq,ep⟩,eb⟩ := Set.not_subset.mp sub
  have ea := (cov eq).resolve_right eb
  have neq : rk U (insert e P) ≠ rk U P :=
    fun mem ↦ ep (h.low.contains_hull Set.Subset.rfl mem)
  have inside := Set.insert_subset eq h.sub
  have rank : rk U (insert e P) = rk U Q := by
    have := Linking.mono U (Set.subset_insert e P)
    have := Linking.mono U inside
    have := h.rise
    omega
  left
  exact (h.high.hull_eq_of_rank inside rank).symm.subset.trans
    (fa.contains_hull (Set.insert_subset ea low))

theorem goodCover : GoodCover := by
  intro E _ U P A B good fa fb
  obtain ⟨F,t,lad,one,rfl⟩ := good
  induction t with
  | zero =>
    intro cov
    have pt : F 0 ∈ Points U (F 0) := ⟨lad.start,one,sub_hull _ _⟩
    obtain ⟨e,he,_,eq⟩ := point_generator pt
    rcases cov he with ha | hb
    · exact Or.inl (eq.symm.subset.trans (fa.contains_hull (Set.singleton_subset_iff.mpr ha)))
    · exact Or.inr (eq.symm.subset.trans (fb.contains_hull (Set.singleton_subset_iff.mpr hb)))
  | succ t ih =>
    intro cov
    have step := lad.step t (by omega)
    have before : Ladder U F t := ⟨lad.start,fun i hi ↦ lad.step i (by omega)⟩
    rcases ih before (step.sub.trans cov) with ha | hb
    · exact cover_step step fa fb cov ha
    · exact (cover_step step fb fa (cov.trans (Set.union_comm _ _).subset) hb).symm

theorem Ladder.project {F : ℕ → Set E} {t : ℕ} {e : E} (h : Ladder U F t) (he : e ∉ F t) :
    Ladder (center U {e}) (fun i ↦ hull (center U {e}) (F i)) t :=
  ⟨flat_hull _ _,fun i hi ↦ (h.step i hi).project (fun mem ↦ he (h.monoAt hi le_rfl mem))⟩

theorem goodProjection : GoodProjection := by
  intro E _ U P e good
  obtain ⟨F,t,lad,one,rfl⟩ := good
  intro he
  refine ⟨_,_,lad.project he,?_,rfl⟩
  rw [rank_hull,(lad.flatAt le_rfl).rank_project he (lad.monoAt (Nat.zero_le _) le_rfl),one]

end GroupOptimization.GeneralDeltaIP.Grid
