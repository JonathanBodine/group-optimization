import GeneralDeltaChallenges.LaminarForbidden
import GeneralDeltaIP.CliqueExtract.Results

/-! # A uniform forbidden pattern from ordered samples -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations Function

namespace Thinning

variable {I J : Type} {m n k : ℕ} {f : J → Bits I}

/-- The three nonzero column types remain after an admissible correction. -/
theorem slots (p : Sample f m n) (u : Fin m → Bits (Fin n))
    (ok : ∀ a b c, p.part b c → u a b = u a c) :
    ∃ (r : Bool → Fin m) (s : Fin 3 → Fin n), ∀ a b,
      f (p.row (r a)) (p.col (s b)) - u (r a) (s b) = triple a b := by
  obtain ⟨a, b, all⟩ := p.bad u ok
  choose s left right using fun i ↦ all (triple false i) (triple true i)
  refine ⟨fun t ↦ if t then b else a, s, ?_⟩
  rintro (_ | _) i
  · exact left i
  exact right i

theorem separate {L K : Type} (w : Fin k → L → K)
    (inside : ∀ i, Injective (w i))
    (apart : ∀ i j, i < j → ∀ a b, w i a ≠ w j b) :
    Injective (uncurry w) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  change w i a = w j b at eq
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (apart i j lt a b eq).elim
  · rw [inside i eq]
  exact (apart j i gt b a eq.symm).elim

end Thinning

theorem thinSamples : ThinSamples := by
  intro m n k hk
  let L := Fin m → Bits (Fin n)
  let C := L × L × L
  refine ⟨Elementary.pairs (Fintype.card C) (k+2), ?_⟩
  intro I J _ _ f p order
  let block (s t : Sample f m n) : L := fun a b ↦ f (s.row a) (t.col b)
  let color i j : C := (block (p i) (p i), block (p i) (p j), block (p j) (p i))
  obtain ⟨e, ⟨D, U, B⟩, mono⟩ := Clique.Extraction.select (n := k+1) color le_rfl
  let q (i : Fin (k+2)) := p (e i)
  have pattern (i j : Fin (k+2)) (lt : i < j) :
      block (q i) (q i) = D ∧ block (q i) (q j) = U ∧ block (q j) (q i) = B := by
    have eq := mono i j lt
    exact ⟨congrArg Prod.fst eq, congrArg (fun x ↦ x.2.1) eq,
      congrArg (fun x ↦ x.2.2) eq⟩
  have laterQ (i j : Fin (k+2)) (lt : i < j) : later (q i) (q j) :=
    order _ _ (e.strictMono lt)
  -- Retain only middle samples so both rows and columns see the upper block.
  let mid (i : Fin k) : Fin (k+2) := i.succ.castSucc
  let last := Fin.last (k+1)
  have before (i) : 0 < mid i := Fin.succ_pos i
  have after (i) : mid i < last := Fin.castSucc_lt_last _
  have inc {i j} (lt : i < j) : mid i < mid j :=
    Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr lt)
  let start : Fin k := ⟨0, by omega⟩
  have flip (a b c) (same : (q (mid start)).part b c) : U a b = U a c := by
    rw [← (pattern 0 _ (before start)).2.1]
    exact (laterQ 0 _ (before start)).2.2 a b c same
  obtain ⟨r, s, hit⟩ := Thinning.slots (q (mid start)) U flip
  let u (i : Fin k) (a : Bool) := (q (mid i)).row (r a)
  let v (i : Fin k) (b : Fin 3) := (q (mid i)).col (s b)
  have read (i : Fin k) (a : Bool) (b : Fin 3) :
      f (u i a) (v i b) - U (r a) (s b) = triple a b := by
    change block (q (mid i)) (q (mid i)) (r a) (s b) - _ = _
    rw [(pattern _ _ (after i)).1, ← (pattern _ _ (after start)).1]
    exact hit a b
  refine ⟨u, v, fun a b ↦ U (r a) (s b), fun a b ↦ B (r a) (s b), ?_, ?_, ?_, ?_, ?_⟩
  · apply Thinning.separate u _ (fun i j lt a b ↦ (laterQ _ _ (inc lt)).1 (r a) (r b))
    intro i a a' eq
    have same : U (r a) (s 0) = U (r a') (s 0) := by
      rw [← (pattern _ _ (after i)).2.1]
      exact congrArg (fun j ↦ f j ((q last).col (s 0))) eq
    apply (by decide : ∀ a a', triple a 0 = triple a' 0 → a = a') a a'
    rw [← read i a 0, ← read i a' 0, eq, same]
  · apply Thinning.separate v _ (fun i j lt a b ↦ (laterQ _ _ (inc lt)).2.1 (s a) (s b))
    intro i b b' eq
    have matchCol (a) : triple a b = triple a b' := by
      have same : U (r a) (s b) = U (r a) (s b') := by
        rw [← (pattern _ _ (before i)).2.1]
        exact congrArg (f ((q 0).row (r a))) eq
      rw [← read i a b, ← read i a b', eq, same]
    exact (by decide : ∀ b b', triple false b = triple false b' →
      triple true b = triple true b' → b = b') b b' (matchCol false) (matchCol true)
  · intro i a b
    exact (sub_eq_iff_eq_add.mp (read i a b)).trans (add_comm _ _)
  · intro i j lt a b
    exact congrFun (congrFun (pattern _ _ (inc lt)).2.1 (r a)) (s b)
  intro i j lt a b
  exact congrFun (congrFun (pattern _ _ (inc lt)).2.2 (r a)) (s b)

end GroupOptimization.GeneralDeltaIP.Laminar
