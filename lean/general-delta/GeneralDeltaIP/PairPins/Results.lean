import GeneralDeltaChallenges.PairPins
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Projection below a disjoint maximizing pair -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Motion

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V]
  {D : Finset V → Finset V → Prop} {F : Finset V → Finset V → ℤ}

private theorem PairReward.maximum (h : PairReward D F) :
    ∃ Q M, D Q M ∧ Disjoint Q M ∧ ∀ P N, D P N → F P N ≤ F Q M := by
  let A := univ.filter (fun z : Finset V × Finset V ↦ D z.1 z.2)
  have ne : A.Nonempty := ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, h.empty⟩⟩
  obtain ⟨⟨Q, M⟩, mem, best⟩ := A.exists_max_image (fun z ↦ F z.1 z.2) ne
  have ok : D Q M := (mem_filter.mp mem).2
  refine ⟨_, _, h.reduce ok, disjoint_left.mpr ?_, ?_⟩
  · exact fun _ a b ↦ (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  · intro P N adm
    exact (best (P, N) (mem_filter.mpr ⟨mem_univ _, adm⟩)).trans (h.improve ok)

/-- Maximize over the second component below a fixed disjoint maximizer.
Every pair is dominated by a projected subset of its first component. -/
private theorem PairReward.project (h : PairReward D F)
    (inward : ∀ N, D ∅ N → F ∅ N ≤ 0) :
    ∃ L G, PolyHit.Reward L G ∧
      (∀ P ∈ L, ∃ N, D P N ∧ Disjoint P N ∧ G P = (F P N : ℚ)) ∧
      (∀ P N, D P N → ∃ X ∈ L, X ⊆ P ∧ (F P N : ℚ) ≤ G X) := by
  obtain ⟨Q, M, adm, sep, best⟩ := h.maximum
  let below := fun P N ↦ D P N ∧ P ⊆ Q ∧ N ⊆ M
  let L := univ.filter (fun P ↦ ∃ N, below P N)
  have mem (P) : P ∈ L ↔ ∃ N, below P N := by simp [L]
  have empty : below ∅ ∅ := ⟨h.empty, empty_subset _, empty_subset _⟩
  have start := (mem ∅).mpr ⟨∅, empty⟩
  have join {P N R S} (a : below P N) (b : below R S) : below (P ∪ R) (N ∪ S) :=
    ⟨h.union a.1 b.1, union_subset a.2.1 b.2.1, union_subset a.2.2 b.2.2⟩
  have meet {P N R S} (a : below P N) (b : below R S) : below (P ∩ R) (N ∩ S) :=
    ⟨h.inter a.1 b.1, inter_subset_left.trans a.2.1, inter_subset_left.trans a.2.2⟩
  have attain : ∀ P, ∃ N, (P ∈ L → below P N) ∧ ∀ S, below P S → F P S ≤ F P N := by
    intro P
    by_cases active : P ∈ L
    · obtain ⟨S, hs⟩ := (mem _).mp active
      let A := univ.filter (below P)
      have ne : A.Nonempty := ⟨S, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
      obtain ⟨N, ok, opt⟩ := A.exists_max_image (F P) ne
      exact ⟨N, fun _ ↦ (mem_filter.mp ok).2, fun U hu ↦
        opt U (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩
    · exact ⟨∅, fun hp ↦ (active hp).elim,
        fun S hs ↦ (active ((mem _).mpr ⟨S, hs⟩)).elim⟩
  choose n ok opt using attain
  let G := fun P ↦ (F P (n P) : ℚ)
  refine ⟨L, G, ⟨start, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro P R hp hr
    exact (mem _).mpr ⟨_, join (ok P hp) (ok R hr)⟩
  · intro P R hp hr
    exact (mem _).mpr ⟨_, meet (ok P hp) (ok R hr)⟩
  · have eq := le_antisymm (inward _ (ok ∅ start).1) (h.zero ▸ opt ∅ ∅ empty)
    simp [G, eq]
  · intro P R hp hr
    have a := ok P hp
    have b := ok R hr
    have sm := (h.sup a.1 b.1).trans
      (add_le_add (opt _ _ (meet a b)) (opt _ _ (join a b)))
    dsimp [G]
    exact_mod_cast sm
  · intro P hp
    obtain ⟨ad, sub, sub'⟩ := ok P hp
    exact ⟨n P, ad, sep.mono sub sub', rfl⟩
  · intro P N allowed
    have low : below (P ∩ Q) (N ∩ M) := ⟨h.inter allowed adm,
      inter_subset_right, inter_subset_right⟩
    refine ⟨_, (mem _).mpr ⟨_, low⟩, inter_subset_left, ?_⟩
    have gain : F P N ≤ F (P ∩ Q) (N ∩ M) := by
      linarith only [h.sup allowed adm, best _ _ (h.union allowed adm)]
    exact Int.cast_le.mpr (gain.trans (opt _ _ low))

theorem pairPins : PairPins := by
  intro H _ _ d t hit V _ _ D F l reward degree condition
  obtain ⟨L, G, law, attains, dominates⟩ := reward.project
    (fun N ok ↦ condition ∅ N ok (by simp) rfl)
  have nonpos : ∀ P ∈ L, l P = l ∅ → G P ≤ 0 := by
    intro P hp same
    obtain ⟨N, ok, sep, eq⟩ := attains P hp
    rw [eq]
    exact Int.cast_nonpos.mpr (condition P N ok sep same)
  obtain ⟨T, size, pins⟩ := hit law degree nonpos
  refine ⟨T, size, ?_⟩
  intro P N ok avoids
  obtain ⟨X, hx, sub, gain⟩ := dominates P N ok
  exact Int.cast_nonpos.mp (gain.trans (pins X hx (avoids.mono_left sub)))

end GroupOptimization.GeneralDeltaIP.Stable.Motion
