import GeneralDeltaIP.PanelRead.Code

/-! # Uniform branch readings for a supplied comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open GroupSFM GroupSFM.Machine TrimodularIP.Margin PivotRead

/-- Both targets come from the same branch request. Clipping is applied
only to the gain target and preserves every feasible binary reading. -/
theorem readsCode {Ω : Type} {D : Ω → Gain.Panel}
    {I : ∀ i, Box (D i).J.n} {c : ∀ i, Fin (D i).J.n → ℤ} {src : Ω → Value}
    {v : ∀ i, Fin (D i).j → ℤ} {k L : ℕ} (M : ℕ) (h : ∀ i, (D i).Valid k L)
    (hw : ∀ i a j, |(D i).J.W a j| ≤ (M : ℤ))
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (target : Binary src (fun i ↦ .integerVector (v i))) :
    ∃ (f : ∀ i, Fin (D i).J.h → ℤ) (t : ∀ i, Fin (D i).J.r → ℤ),
      Binary src (fun i ↦ .pair (.integerVector (f i)) (.integerVector (t i))) ∧
      ∀ i, (D i).Reads M (v i) (f i) (t i) := by
  refine ⟨_, _, ?_, fun i ↦ correct (h i) (v i) M (hw i)⟩
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst.fst
  refine Binary.integer seed (arg.pair target) fun E hs g ↦ ?_
  have hn := g.fst.fst.snd.snd.len
  have data := g.fst.fst.fst
  have rows := g.fst.snd
  have ha := stack (D := D) rows.fst rows.snd.snd
  have hb := rows.snd.fst.appendHeights g.snd
  have both := readCode (v := v) h hs hn ha hb data.snd.snd.snd.snd.fst data.snd.fst.fst
  exact both.share hs fun _ l pair ↦
    (pair.fst.both (clipCode M (hn.pull l) pair.snd)).integer (l.silent hs)

end GroupOptimization.GeneralDeltaIP.Gain.Panel
