import GeneralDeltaIP.PureOrder.Serialize

/-! # Selecting equally labelled pairs on both lines

Each selected port has a partner of the same label on its own line.
Injectivity of the original ports identifies that partner uniquely,
so closure holds for every original pair.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open PureOrder

private theorem selection {m w k : ℕ} {M : Ports m w} {a : Bool → Fin (8*k) → Fin w}
    (all : ∀ d, Complete M d (a d)) : Selection M a := by
  refine ⟨fun d ↦ (all d).1, ?_, ?_⟩
  · intro d i
    obtain ⟨_, _, j, s, left, _⟩ := (all d).2 i
    exact ⟨(j, s), left⟩
  intro j l
  have step (s : Bool) : inLane a l (M (j, s)) → inLane a l (M (j, !s)) := by
    rintro ⟨i, label, pos⟩
    obtain ⟨t, same, q, r, left, right⟩ := (all (M (j, s)).1).2 i
    rw [pos] at left
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (M.injective left)
    rw [right]
    exact ⟨t, same.trans label, rfl⟩
  exact ⟨step false, step true⟩

theorem pureOrder : PureOrder := by
  intro k _
  obtain ⟨u, find⟩ := homogeneous (4*k)
  refine ⟨u, ?_⟩
  intro m w M large
  have one (d : Bool) : ∃ a : Fin (8*k) → Fin w, Complete M d a := by
    obtain ⟨P⟩ := normalize M d
    obtain ⟨L, shape⟩ := find (large d) P
    exact serialize L shape
  choose a complete using one
  exact ⟨a, selection complete⟩

end GroupOptimization.GeneralDeltaIP.Flow
