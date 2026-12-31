import GeneralDeltaChallenges.WallGraphReserve
import GeneralDeltaIP.WallGraphSector.Results

/-! # Saturating a system of disjoint chords with separated ends -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {h n d : ℕ} {W : Drawing a b X h}
  {x : Fin n × Bool → Tracks.Mark W.d} {S : Fin n → Set V}

private theorem addChord (spans : Spans W x S d) {u v : Tracks.Mark W.d}
    (hu : admissible W x d u) (hv : admissible W x d v) {T : Set V} (chord : Chord W u v T)
    (dis : ∀ i, Disjoint T (S i)) (sep : ¬ far d (owner W.d u) (owner W.d v)) :
    ∃ (y : Fin (n+1) × Bool → Tracks.Mark W.d) (R : Fin (n+1) → Set V), Spans W y R d := by
  let z : Bool → Tracks.Mark W.d := fun b ↦ if b then v else u
  have ok (b) : admissible W x d (z b) := by cases b <;> [exact hu; exact hv]
  let y : Fin (n+1) × Bool → Tracks.Mark W.d :=
    fun i ↦ Fin.cons (α := fun _ ↦ Tracks.Mark W.d) (z i.2) (fun j ↦ x (j, i.2)) i.1
  let R : Fin (n+1) → Set V := Fin.cons T S
  have old (i : Fin n) (b) : y (i.succ, b) = x (i, b) := Fin.cons_succ ..
  have keep (i : Fin n) : R i.succ = S i := Fin.cons_succ ..
  refine ⟨y, R, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases i using Fin.cases with
    | zero => exact (ok b).1
    | succ i => rw [old]; exact spans.1.1 (i, b)
  · rintro ⟨i, b⟩ ⟨j, c⟩ near
    change far d (owner W.d (y (i, b))) (owner W.d (y (j, c))) at near
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        cases b <;> cases c
        · rfl
        · exact (sep near).elim
        · exact (sep ⟨near.1.symm, near.2.symm⟩).elim
        rfl
      | succ j =>
        rw [old] at near
        exact ((ok b).2 (j, c) near).elim
    | succ i =>
      rw [old] at near
      cases j using Fin.cases with
      | zero => exact ((ok c).2 (i, b) ⟨near.1.symm, near.2.symm⟩).elim
      | succ j =>
        rw [old] at near
        exact congrArg (Prod.map Fin.succ id) (spans.1.2 (i, b) (j, c) near)
  · intro i
    cases i using Fin.cases with
    | zero => exact chord
    | succ i => rw [old, old, keep]; exact spans.2.1 i
  intro i j ne
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j => rw [keep]; exact dis j
  | succ i =>
    rw [keep]
    cases j using Fin.cases with
    | zero => exact (dis i).symm
    | succ j =>
      rw [keep]
      exact spans.2.2 (fun eq ↦ ne (congrArg Fin.succ eq))

/-- If shrinking the current family never gives a reserve, another separated
chord can be added to the shrunken family. -/
theorem saturate_of_paths (limit : ManySpans) (shrink : ThinPath) : Saturate := by
  intro M V _ _ a b X h W p lacks size
  by_contra fail
  have build (n : ℕ) (bound : n ≤ p*p) :
      ∃ (x : Fin n × Bool → Tracks.Mark W.d) (S : Fin n → Set V), Spans W x S (spacing p) := by
    induction n with
    | zero =>
      refine ⟨fun i ↦ Fin.elim0 i.1, Fin.elim0, ⟨fun i ↦ Fin.elim0 i.1,
        fun i ↦ Fin.elim0 i.1⟩, fun i ↦ Fin.elim0 i, ?_⟩
      exact fun {i} ↦ Fin.elim0 i
    | succ n ih =>
      obtain ⟨x, S, spans⟩ := ih (by omega)
      choose Y T spec using fun i ↦ shrink a b Set.univ (S i) (spans.2.1 i).2.2.1
        _ (spans.2.1 i).1 _ (spans.2.1 i).2.1
      have small : Spans W x T (spacing p) := by
        refine ⟨spans.1, ?_, fun i j ne ↦ (spans.2.2 ne).mono (spec i).2.1 (spec j).2.1⟩
        intro i
        obtain ⟨sub, inc, left, right, tied, _⟩ := spec i
        exact ⟨left, right, tied.more sub, fun z hz ↦ (spans.2.1 i).2.2.2 z (inc hz)⟩
      by_contra stuck
      apply fail
      refine ⟨⟨n, by omega, x, T, Y, small, fun i ↦ (spec i).2.2.2.2.2,
        fun i ↦ (spec i).2.2.2.2.1, ?_⟩⟩
      intro u v hu hv R chord dis
      by_contra sep
      exact stuck (addChord small hu hv chord dis sep)
  obtain ⟨x, S, spans⟩ := build (p*p) le_rfl
  exact lacks.1 (limit a b X h W p x S (by simp) size spans)

end GroupOptimization.GeneralDeltaIP.WallGraph
