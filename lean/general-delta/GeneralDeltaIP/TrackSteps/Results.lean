import GeneralDeltaChallenges.TrackLadder

/-! # Selecting threshold columns for a sequence of reversed pairs -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Border Function

private theorem toggle {a b : ZMod 2} (h : a ≠ b) : a = b + 1 :=
  (by decide : ∀ a b : ZMod 2, a ≠ b → a = b + 1) a b h

theorem reverseAxis : ReverseAxis := by
  intro I P R C S T _ A p D x u axis i j lt
  obtain ⟨c, hc, first, last⟩ := axis j i lt
  refine ⟨c, hc, fun r hr ↦ toggle (last r hr), ?_⟩
  intro r hr
  rw [first r hr]
  exact (by decide : ∀ a : ZMod 2, a ≠ a + 1) _

theorem steps : Steps := by
  intro R C S T I P _ n A p D x u v e axis forward orient
  choose q mem first last using fun i ↦ axis _ _ (orient i)
  have distinct {i j} (lt : i < j) : q i ≠ q j := by
    intro eq
    apply last i (v i (!e)) le_rfl
    rw [eq]
    exact first j _ (forward i j lt _ _).le
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt fun lt ↦ distinct lt eq.symm)
      (le_of_not_gt fun lt ↦ distinct lt eq)
  · rintro _ ⟨i, rfl⟩
    exact mem i
  intro i j a
  split
  next h =>
    apply first
    rcases h with lt | ⟨rfl, rfl⟩
    · exact (forward _ _ lt _ _).le
    exact le_rfl
  next h =>
    apply toggle
    apply last
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (h (.inl lt)).elim
    · have ne : a ≠ e := fun eq ↦ h (.inr ⟨rfl, eq⟩)
      have eq := (by decide : ∀ a e : Bool, a ≠ e → a = !e) a e ne
      rw [eq]
    exact (forward _ _ gt _ _).le

theorem ladder : Ladder := by
  intro R C S T I P Q _ _ n A p D E x y u z v inj dis horiz vert rev
  obtain ⟨d, id, md, sd⟩ := steps A p D x u v false horiz rev.1 (fun i ↦ (rev.2.2 i).1)
  obtain ⟨e, ie, me, se⟩ := steps A p E y z v true vert rev.2.1 (fun i ↦ (rev.2.2 i).2)
  let q (i : Fin n) (b : Bool) := if b then e i else d i
  let g (b : Bool) (i : Fin n) (a : Bool) := if b then z (v i a) else u (v i a)
  refine ⟨fun i a ↦ p (v i a), q, g, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ eq
    have same : x (v i a) = x (v j b) := congrArg x (inj eq)
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((rev.1 i j lt a b).ne same).elim
    · have ne := (rev.2.2 i).1.ne
      cases a <;> cases b
      · rfl
      · exact (ne same).elim
      · exact (ne same.symm).elim
      rfl
    exact ((rev.1 j i gt b a).ne same.symm).elim
  · have diff (i j) : d i ≠ e j := by
      intro eq
      exact Set.disjoint_left.mp dis (md (Set.mem_range_self i)) (me ⟨j, eq.symm⟩)
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ eq
    · rw [id (show d i = d j from eq)]
    · exact (diff i j eq).elim
    · exact (diff j i eq.symm).elim
    rw [ie (show e i = e j from eq)]
  rintro (_ | _)
  · exact sd
  exact se

end GroupOptimization.GeneralDeltaIP.Track
