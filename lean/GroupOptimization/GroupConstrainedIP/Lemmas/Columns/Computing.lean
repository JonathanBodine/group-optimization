import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding

/-!
# A storage bound for all layers

The bound on the number of distinct full readings is needed after
each prefix, including unsuccessful trials. A bound on the final table
alone would not suffice. The numerical width of a partial assignment
is controlled by the endpoints separately.
-/

namespace GroupOptimization

open Polyhedra GroupSFM GroupSFM.Machine IP

private theorem heightBound {a b : ℤ} (h : a.natAbs ≤ b.natAbs) :
    RationalTape.ratSize (a : ℚ) ≤ RationalTape.ratSize (b : ℚ) := by
  simp only [RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size h) _) _

theorem IP.Window.Partial.width {n : ℕ} {W : Window n} {s : List (Fin n)}
    {x : Vec ℤ n} (hx : W.Partial s x) :
    (Value.heights x).width ≤ (Value.window W).width := by
  apply Value.rats_width
  intro i
  have hs := hx i
  by_cases h : Int.natAbs (x i) ≤ Int.natAbs (W.lo i)
  · exact (heightBound h).trans ((Value.rats_entry (fun i ↦ (W.lo i : ℚ)) i).trans
      (le_max_left ..))
  · have hu : Int.natAbs (x i) ≤ Int.natAbs (W.hi i) := by
      split at hs <;> omega
    exact (heightBound hu).trans ((Value.rats_entry (fun i ↦ (W.hi i : ℚ)) i).trans
      (le_max_right ..))

namespace GroupSFM.Machine

variable {Ω : Type*} {E : Env Ω} {p n R : Ω → ℕ} {B : Ω → ℕ} {h : ℕ}
  {W : ∀ u, Window (n u)} {A : ∀ u, Mat ℤ (p u) (n u)}
  {L : ∀ u, Labelling.{0} (n u)} {c : ∀ u, Vec ℚ (n u)}

theorem Storage.windowLayers (hs : ∀ u, E.oracle u = silent)
    (hw : SP E (fun u ↦ .window (W u))) (hr : SP E (fun u ↦ .idx (R u)))
    (hl : SP E (fun u ↦ (L u).input))
    (hb : Time E.N B) (ht : ∀ u, (overQ (A u)).rank ≤ h) (ha : ∀ u i j, |A u i j| ≤ (B u : ℤ))
    (hv : ∀ u, (W u).Short (R u)) :
    Storage E (fun u ↦ (List.finRange (n u)).length)
      (fun u k ↦ .list .heights ((W u).scan (R u) (Window.effect (A u) (L u).γ) (c u)
        ((List.finRange (n u)).drop ((List.finRange (n u)).length-k)))) (fun _ _ _ ↦ True) := by
  have hn := hw.fst.len.idx_time
  have hc : Time E.N (fun u ↦ Window.capacity (n u) (R u) (B u) h (Fintype.card (L u).G)) :=
    ((((Small.const 2).mul (hn.mul (hb.mul hr.idx_time))).add
      (.const 1)).pow h).mul (hl.labellingGroup.snd.len.idx_time.mono fun u ↦ by rw [← Fintype.card_congr (L u).e, Fintype.card_fin])
  let suffix := fun u k ↦ (List.finRange (n u)).drop ((List.finRange (n u)).length-k)
  have hd (u k) : (suffix u k).Nodup := (List.nodup_finRange _).drop
  constructor
  · have hz := (hn.add hn).add (.const 1)
    refine ((((hc.mul hz).add hc).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have hm := Window.scan_length (L i.1).γ (c i.1) (ht i.1) (ha i.1) (hv i.1) (hd i.1 i.2.val)
    refine (Value.list_words (w := n i.1 + n i.1 + 1)
      (fun _ _ ↦ (Value.rats_words _).le)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hm) hm) _
  · refine (((hw.integer hs).width.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦ ?_
    exact Value.list_width fun _ hy ↦ (Window.scan_sound _ _ (hv i.1) (hd i.1 i.2.val) hy).width

end GroupSFM.Machine
end GroupOptimization
/-!
# A charged implementation of the bounded-rank table

Claim 15.B. Every comparison uses all row readings,
as well as the full group label. A row basis is needed only for the
mathematical count of distinct readings. Costs are compared exactly.
-/

namespace GroupOptimization.GroupSFM.Machine

open Polyhedra IP Matrix

variable {Ω : Type*} {E : Env Ω} {n p R : Ω → ℕ} {B : Ω → ℕ} {h : ℕ}
  {L : ∀ u, Labelling.{0} (n u)} {W : ∀ u, Window (n u)}
  {A : ∀ u, Mat ℤ (p u) (n u)} {c : ∀ u, Fractions (n u)}

theorem Run.effectComparison (hs : ∀ u, E.oracle u = silent)
    (hl : SP E (fun u ↦ (L u).input)) (ha : SP E (fun u ↦ .integerMatrix (A u))) :
    Comparison E (A := fun u ↦ Vec ℤ (n u)) (fun _ ↦ .heights)
      (fun u x y ↦ decide (Window.effect (A u) (L u).γ x = Window.effect (A u) (L u).γ y)) := by
  intro _ D f l x y hx hy
  have ht := (ha.pull l).matrixVecZ hx
  have hu := (ha.pull l).matrixVecZ hy
  have hg := hl.pull l
  have hv := l.silent hs
  refine ((hg.evaluateZ hx hv).pair (hg.evaluateZ hy hv)).share hv fun _ r hq ↦ ?_
  have hp := ((ht.heightsEq hu).pull r).conj (hq.fst.elementEq hq.snd)
  exact (hp.iff (fun _ ↦ (Window.effect_eq ..).symm)).integer (r.silent hv)

theorem Run.priceComparison (hs : ∀ u, E.oracle u = silent)
    (hc : SP E (fun u ↦ .fractions (c u))) :
    Comparison E (A := fun u ↦ Vec ℤ (n u)) (fun _ ↦ .heights)
      (fun u x y ↦ decide (evaluate (c u).val x < evaluate (c u).val y)) := by
  intro _ D f l x y hx hy
  have hw := hc.fractionValues.pull l
  exact (((hw.dot hx).ltQ (hw.dot hy)).iff fun _ ↦ by rw [evaluate_eq_dot,evaluate_eq_dot]).integer
    (l.silent hs)

theorem ISP.windowTable (hs : ∀ u, E.oracle u = silent)
    (hl : SP E (fun u ↦ (L u).input)) (hm : SP E (fun u ↦ .integerMatrix (A u)))
    (hw : SP E (fun u ↦ .window (W u))) (hr : SP E (fun u ↦ .idx (R u)))
    (hc : SP E (fun u ↦ .fractions (c u)))
    (hb : Time E.N B) (ht : ∀ u, (overQ (A u)).rank ≤ h) (ha : ∀ u i j, |A u i j| ≤ (B u : ℤ))
    (hv : ∀ u, (W u).Short (R u)) :
    ISP E (fun u ↦ .list .heights
      ((W u).table (R u) (Window.effect (A u) (L u).γ) (c u).val)) := by
  have hk := Run.effectComparison hs hl hm
  have hp := Run.priceComparison hs hc
  have hb := Storage.windowLayers (c := fun u ↦ (c u).val) hs hw hr hl hb ht ha hv
  let g := fun u s ↦ Value.list .heights
    ((W u).scan (R u) (Window.effect (A u) (L u).γ) (c u).val s)
  refine ISP.scan (g := g) hw.fst.len.finRange hs ?_ hb ?_
  · exact hw.fst.len.zeroHeights.singleton (e := fun _ ↦ .heights) (a := fun _ ↦ 0)
  · intro D l j s hj h
    have hy := ISP.windowGrow (l.silent hs) (hw.pull l) (hr.pull l) hj h
    refine hy.share (l.silent hs) fun F r hz ↦ ?_
    exact ISP.compactPoints ((r.trans l).silent hs)
      (hk.pull (r.trans l)) (hp.pull (r.trans l)) hz

end GroupOptimization.GroupSFM.Machine
