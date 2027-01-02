-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsChord
import Mathlib.Tactic.Ring

/-!
# The components of `H - C` and their attachments

The second part of line 2 of Algorithm 5.1 (Humeau and Pous, page 22): a `C`-path with inner
vertices runs inside one component `K` of `H - C` and joins two of its *attachments* (the vertices
of `C` with a neighbour in `K`). So a `C`-path between two vertices of `C` that are apart exists
exactly when there is a chord between such vertices (`TwoPathsChord.lean`) or a component with two
attachments that are apart.

The program `sweep` runs the search of `TwoPathsSearch.lean` once more for each vertex `v` that is
not yet reached, with the vertices of `C` forbidden. Each such run reaches exactly the component
of `v` (it is the last part of the queue, the *segment*). Then `segScan` looks at the attachments
of the segment: it keeps the position `F` of the first attachment and the position `S` of a
second one that is next to `F`; any other attachment is apart from `F` or from `S`
(`apart_of_cons`), and gives a pair.

This file has the steps: `pushV_exec` (push a new source and keep the invariant of the search).
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph

variable {n : ℕ}

/-! ### Registers -/

/-- Outer counter of the sweep. -/
abbrev rV2 : Reg := 95
/-- A vertex of the segment. -/
abbrev rU2 : Reg := 96
/-- Start of the segment. -/
abbrev rSt : Reg := 88
/-- Index into the segment. -/
abbrev rJ : Reg := 89
/-! ### Pushing a new source -/

/-- Push the vertex in register `rV2` into the queue when its label is `0`. -/
def pushV : Cmd :=
  .seq (.assign rX (.reg rV2))
    (.seq (.assign rL (.read aLab (.reg rX)))
      (.ite (.op .eq (.reg rL) (.const 0))
        (.seq (.write aLab (.reg rX) (.const 1))
          (.seq (.write aPar (.reg rX) (.reg 40)) (queuePush aQue rTail (.reg rX))))
        .skip))

/-- **Pushing a source.** From the invariant with an empty queue, `pushV` pushes the vertex `v` of
register `rV2` when it is free and not reached; otherwise it changes nothing that the invariant
sees. -/
theorem pushV_exec {w : ℕ} (G : SimpleGraph (Fin n)) (L0 : Fin n → ℕ) (hL0 : ∀ x, L0 x ≤ 3)
    (src : List ℕ) (s₀ : State) (hrn : s₀.regs 40 = n) (hw : 4 < 2 ^ w) (hn : n < 2 ^ w)
    (items : List ℕ) (s : State) (hs : SInv G L0 src s₀ items items.length s) (v : Fin n)
    (hv : s.regs rV2 = v.1) :
    ∃ s' t, Exec w pushV s s' t ∧ t ≤ 22 ∧
      ((v.1 ∉ items ∧ L0 v = 0 ∧ SInv G L0 (src ++ [v.1]) s₀ (items ++ [v.1]) items.length s') ∨
        ((v.1 ∈ items ∨ L0 v ≠ 0) ∧ SInv G L0 src s₀ items items.length s')) := by
  obtain ⟨hfr, hq, hnd, hlt, hfree, hlab, ⟨p, hpar, hpok⟩, hcl, hhit, hsrcs⟩ := hs
  set x := v with hx_def
  have hxw : x.1 < 2 ^ w := lt_trans x.2 hn
  have hrnS : s.regs 40 = n := by rw [hfr.1 40 (Or.inl (by decide)), hrn]
  set s₁ := s.setReg rX x.1 with hs₁
  have hex₁ : Exec w (.assign rX (.reg rV2)) s s₁ (1 + 1) := .assign (by simp [checkWord, hv, hxw])
  set lx : ℕ := if x.1 ∈ items then 1 else L0 x with hlx
  have hlxw : lx < 2 ^ w := by
    simp only [lx]; split_ifs
    · omega
    · have := hL0 x; omega
  have hread₂ : (Expr.read aLab (.reg rX)).eval w s₁ = some lx := by
    simp only [Expr.eval, s₁, State.setReg_regs_self, checkWord, hxw, ↓reduceIte,
      State.setReg_arrs]
    simp [hlab, lx, hlxw, x]
  set s₂ := s₁.setReg rL lx with hs₂
  have hex₂ : Exec w (.assign rL (.read aLab (.reg rX))) s₁ s₂ 3 := .assign hread₂
  have hrl : s₂.regs rL = lx := by simp [s₂]
  have hcond := eval_eq_const s₂ rL 0 (by rw [hrl]; exact hlxw) (by omega) (by omega)
  rw [hrl] at hcond
  have hfr₂ : SFrame s₀ s₂ := (hfr.setReg (by decide) _).setReg (by decide) _
  by_cases hnew : x.1 ∉ items ∧ L0 x = 0
  · have hlx0 : lx = 0 := by simp [lx, hnew.1, hnew.2]
    rw [hlx0] at hcond
    set s₃ := s₂.writeArr aLab x.1 1 with hs₃
    have hex₃ : Exec w (.write aLab (.reg rX) (.const 1)) s₂ s₃ 3 :=
      .write (by simp [Expr.eval, checkWord, s₂, s₁, hxw])
        (by simp [Expr.eval, checkWord, show 1 < 2 ^ w by omega]) (by simp [s₂, s₁, hlab])
    set s₄ := s₃.writeArr aPar x.1 n with hs₄
    have hex₄ : Exec w (.write aPar (.reg rX) (.reg 40)) s₃ s₄ 3 :=
      .write (by simp [Expr.eval, checkWord, s₃, s₂, s₁, hxw])
        (by simp [Expr.eval, checkWord, s₃, s₂, s₁, hrnS, hn]) (by simp [s₃, s₂, s₁, hpar])
    have hlen : items.length < n := length_lt_of_nodup_lt_not_mem hnd hlt x.2 hnew.1
    have hq₄ : IsQueueHistory aQue rHead rTail n items items.length s₄ :=
      hq.of_eq (by simp [s₄, s₃, s₂, s₁]) (by simp [s₄, s₃, s₂, s₁]) (by simp [s₄, s₃, s₂, s₁])
    obtain ⟨s₅, t₅, hex₅, ht₅, hq₅⟩ := Triple.queuePush_spec aQue rHead rTail (.reg rX) n items
      items.length x.1 (by decide) (by omega) hn hlen s₄
      ⟨hq₄, by simp [Expr.eval, checkWord, s₄, s₃, s₂, s₁, hxw]⟩
    simp only [Expr.cost] at ht₅
    have hR : ∀ r, r ≠ rTail → s₅.regs r = s₄.regs r := fun r hr =>
      Exec.regs_eq_of_not_mem_writtenRegs hex₅ (by simp [queuePush, Cmd.writtenRegs, hr])
    have hA : ∀ a, a ≠ aQue → s₅.arrs a = s₄.arrs a := fun a ha =>
      Exec.arrs_eq_of_not_mem_writtenArrs hex₅ (by simp [queuePush, Cmd.writtenArrs, ha])
    have hex : Exec w pushV s s₅ (2 + (3 + (3 + (3 + (3 + t₅))))) :=
      .seq hex₁ (.seq hex₂ (.ite_true (by simpa using hcond) (by omega)
        (.seq hex₃ (.seq hex₄ hex₅))))
    refine ⟨s₅, _, hex, by omega, Or.inl ⟨hnew.1, hnew.2, ?_⟩⟩
    have hmem : ∀ y : ℕ, y ∈ items ++ [x.1] ↔ y ∈ items ∨ y = x.1 := by simp
    have htake : (items ++ [x.1]).take items.length = items := by simp
    refine ⟨?_, hq₅.of_eq rfl (by simp) (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun r (hr : r < 60 ∨ 71 ≤ r) => ?_, fun a h1 h2 h3 => ?_⟩
      · have hne : r ≠ 61 := by
          rcases hr with hh | hh
          · exact Nat.ne_of_lt (Nat.lt_trans hh (by decide))
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hh)
        rw [hR r hne]
        exact ((hfr₂.writeArr (Or.inl rfl) _ _).writeArr (Or.inr (Or.inl rfl)) _ _).1 r hr
      · rw [hA a h3]
        exact ((hfr₂.writeArr (Or.inl rfl) _ _).writeArr (Or.inr (Or.inl rfl)) _ _).2 a h1 h2 h3
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _, fun a ha b hb hab => by
        simp at hb; subst hb; subst hab; exact hnew.1 ha⟩
    · intro y hy
      rcases (hmem y).1 hy with hy | rfl
      · exact hlt y hy
      · exact x.2
    · intro y hy
      rcases (hmem y.1).1 hy with hy | hy
      · exact hfree y hy
      · rw [show y = x from Fin.ext hy]; exact hnew.2
    · rw [hA _ (by decide)]
      simp only [s₄, s₃, State.writeArr_arrs_ne _ _ _ (show (60 : ℕ) ≠ 61 by decide),
        State.writeArr_arrs_self, s₂, s₁, State.setReg_arrs, hlab]
      rw [ofFn_set x]
      congr 1
      funext y
      simp only [Function.update_apply, hmem]
      by_cases hyx : y = x
      · rw [hyx]; simp
      · have : y.1 ≠ x.1 := fun e => hyx (Fin.ext e)
        simp [hyx, this]
    · refine ⟨Function.update p x n, ?_, ?_⟩
      · rw [hA _ (by decide)]
        simp only [s₄, State.writeArr_arrs_self, s₃,
          State.writeArr_arrs_ne _ _ _ (show (61 : ℕ) ≠ 60 by decide), s₂, s₁,
          State.setReg_arrs, hpar]
        exact ofFn_set x _
      · intro y hy
        rcases (hmem y.1).1 hy with hy' | hy'
        · have hyx : y ≠ x := fun e => hnew.1 (e ▸ hy')
          rw [Function.update_of_ne hyx]
          obtain ⟨h0, hrest⟩ := hpok y hy'
          refine ⟨fun hys => h0 (by
            rw [List.mem_append, List.mem_singleton] at hys
            rcases hys with h | h
            · exact h
            · exact absurd (Fin.ext h) hyx), ?_⟩
          rcases hrest with ⟨h1, h2⟩ | ⟨u', h1, h2, h3, h4⟩
          · exact Or.inl ⟨h1, List.mem_append_left _ h2⟩
          · refine Or.inr ⟨u', h1, List.mem_append_left _ h2, ?_, h4⟩
            rw [idxOf_append_mem h2, idxOf_append_mem hy']
            exact h3
        · rw [show y = x from Fin.ext hy', Function.update_self]
          exact ⟨fun _ => rfl, Or.inl ⟨rfl, by simp⟩⟩
    · intro u hu v' hv'
      rw [htake] at hu
      rcases hcl u (by simpa using hu) v' hv' with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    · have h67 : s₅.regs rHit = s.regs rHit := by rw [hR _ (by decide)]; simp [s₄, s₃, s₂, s₁]
      have h68 : s₅.regs rHitPar = s.regs rHitPar := by
        rw [hR _ (by decide)]; simp [s₄, s₃, s₂, s₁]
      rw [h67, h68]
      refine hhit.mono_items fun v' hv' => ?_
      obtain ⟨u, hu, hadj⟩ := hv'
      rw [htake] at hu
      exact ⟨u, by simpa using hu, hadj⟩
    · intro y hy hy0
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact List.mem_append_left _ (hsrcs y hy hy0)
      · exact (hmem y.1).2 (Or.inr hy)
  · have hlx : lx ≠ 0 := by
      simp only [lx]
      split_ifs with h
      · omega
      · intro h0; exact hnew ⟨h, h0⟩
    have hcond' : (Expr.op .eq (.reg rL) (.const 0)).eval w s₂ = some 0 := by
      rw [hcond]; simp [hlx]
    have hex : Exec w pushV s s₂ (2 + (3 + (3 + 1))) :=
      .seq hex₁ (.seq hex₂ (.ite_false hcond' (.skip _)))
    refine ⟨s₂, _, hex, by omega, Or.inr ⟨?_, ?_⟩⟩
    · by_contra hc
      exact hnew ⟨fun h => hc (Or.inl h), by by_contra h; exact hc (Or.inr h)⟩
    · exact ⟨hfr₂, hq.of_eq rfl (by simp [s₂, s₁]) (by simp [s₂, s₁]), hnd, hlt, hfree,
        by simp [s₂, s₁, hlab], ⟨p, by simp [s₂, s₁, hpar], hpok⟩, hcl,
        by simpa [s₂, s₁] using hhit, hsrcs⟩


/-! ### The attachments of a segment -/

theorem reg_eval {w : ℕ} {s : State} {r : Reg} {v : ℕ} (h : s.regs r = v) (hv : v < 2 ^ w) :
    (Expr.reg r).eval w s = some v := by simp [checkWord, h, hv]



/-! ### The scan of a segment -/


theorem popDeg_add (lists : Fin n → List ℕ) (items : List ℕ) (a : ℕ) :
    ∀ d, a + d ≤ items.length → popDeg lists items (a + d) =
      popDeg lists items a + ∑ j ∈ Finset.range d, degOf lists (items.getD (a + j) 0)
  | 0, _ => by simp
  | d + 1, h => by
    have ih := popDeg_add lists items a d (by omega)
    have hstep : popDeg lists items (a + (d + 1)) = popDeg lists items (a + d) +
        degOf lists (items.getD (a + d) 0) := by
      rw [← Nat.add_assoc, popDeg, popDeg, take_succ_eq (by omega), List.map_append,
        List.sum_append]
      simp [List.getD_eq_getElem?_getD, show a + d < items.length by omega]
    rw [hstep, ih, Finset.sum_range_succ]
    ring

end GraphMinor.Compute.TwoPaths
