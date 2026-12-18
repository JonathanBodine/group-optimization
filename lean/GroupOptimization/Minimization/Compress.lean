import GroupOptimization.Minimization.Packs

/-!
# Carathéodory reduction by deterministic rational column exchange
-/

namespace GroupOptimization.GroupSFM.Schrijver.Pack

open GroupOptimization.SchrijverSFM
open scoped Matrix Classical
open private independent_card from GroupOptimization.Algorithms.SubmodularMin

variable {n k : ℕ} {P : Pack n k} {f : ValueFunction n}

private theorem weighted_columns (P : Pack n k) (f : ValueFunction n)
    (h : ConvexWeights P.mix) :
    (∑ j, P.wt j • P.columns f j) = Fin.cons 1 (point f P.mix) := by
  funext i
  cases i using Fin.cases with
  | zero => simpa [Finset.sum_apply, columns, augmented, ← mass] using h.2
  | succ i => simp [Finset.sum_apply, columns, augmented, point_eq]

variable {b : Frame (n+1) k} {z : Fin (n+1) → ℚ}

private theorem extract_column (h : b.Valid (P.columns f) z) (i : Fin (n+1))
    (hi : b.coef i ≠ 0) :
    ∃ j, b.slot i = some j ∧ (P.extract b).ord i = P.ord j ∧
      augmented f ((P.extract b).ord i) = fun a ↦ b.mat (P.columns f) a i := by
  cases he : b.slot i with
  | none => exact (hi (b.dummy_zero h i he)).elim
  | some j =>
    refine ⟨j, rfl, by simp [extract, he], ?_⟩
    funext a
    rw [b.mat_some he (P.columns f) a]
    simp [columns, extract, he]

private theorem extract_independent (h : b.Valid (P.columns f) z) :
    AffineIndepOn ℚ (greedy f) ((P.extract b).mix.support : Set _) := by
  let Q := P.extract b
  have hn : ∀ i, 0 ≤ Q.wt i := b.nonnegative h
  choose ix hx ho using fun o : Q.mix.support ↦ (support hn o.val).mp o.property
  have inj : Function.Injective ix := by
    intro o p he
    exact Subtype.ext ((ho o).symm.trans ((congrArg Q.ord he).trans (ho p)))
  have he (o : Q.mix.support) :
      augmented f o.val = fun a ↦ b.mat (P.columns f) a (ix o) := by
    obtain ⟨_, _, _, ht⟩ := extract_column h _ (hx o)
    rw [← ho o]
    exact ht
  have hi : LinearIndependent ℚ (fun o : Q.mix.support ↦ augmented f o.val) := by
    rw [funext he]
    exact (b.independent h).comp ix inj
  apply (affineIndependent_iff_of_fintype ..).mpr
  intro c hs hv
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hv
  apply (Fintype.linearIndependent_iff.mp hi) c
  funext i
  cases i using Fin.cases with
  | zero => simpa [Finset.sum_apply, augmented] using hs
  | succ i => simpa [Finset.sum_apply, augmented] using congrFun hv i

private theorem extract_point (h : b.Valid (P.columns f) z) :
    (∑ j, (P.extract b).wt j • (P.extract b).columns f j) = z := by
  funext a
  have he := congrFun (b.coordinates h) a
  rw [Finset.sum_apply, ← he]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change b.coef i * augmented f ((P.extract b).ord i) a =
    b.mat (P.columns f) a i * b.coef i
  by_cases hi : b.coef i = 0
  · simp [hi]
  obtain ⟨_, _, _, ht⟩ := extract_column h i hi
  rw [ht, mul_comm]

private theorem extract_unique (h : b.Valid (P.columns f) z) :
    ∀ i j, (P.extract b).wt i ≠ 0 → (P.extract b).wt j ≠ 0 →
      (P.extract b).ord i = (P.extract b).ord j → i = j := by
  intro i j hi hj he
  obtain ⟨_, _, _, h1⟩ := extract_column h i hi
  obtain ⟨_, _, _, h2⟩ := extract_column h j hj
  apply (b.independent h).injective
  exact h1.symm.trans ((congrArg (augmented f) he).trans h2)

/-- The output of the rational scan is a sparse convex representation of the
same point. Slots of weight zero may be padded by any order. -/
theorem compress_correct (P : Pack n k) (f : ValueFunction n) (hn : ∀ i, 0 ≤ P.wt i)
    (h : ConvexWeights P.mix) :
    (P.compress f).Valid ∧ Reduces f P.mix (P.compress f).mix := by
  let b := Frame.scan (P.columns f) P.wt k
  let Q := P.extract b
  obtain ⟨hv, hs⟩ := Frame.complete (P.columns f) P.wt hn
  have he := extract_point hv
  have hw : ∀ i, 0 ≤ Q.wt i := b.nonnegative hv
  rw [weighted_columns P f h] at he
  have hc : ConvexWeights Q.mix := by
    refine ⟨fun o ho ↦ ?_, ?_⟩
    · rw [mix_apply]
      obtain ⟨i, hi, heq⟩ := (support hw o).mp ho
      apply Finset.sum_pos' (fun j _ ↦ by split <;> simp [hw])
      exact ⟨i, Finset.mem_univ _, by simp [heq, (hw i).lt_of_ne hi.symm]⟩
    · rw [mass]
      simpa [Q, b, Finset.sum_apply, columns, augmented] using congrFun he 0
  have hsub : Q.mix.support ⊆ P.mix.support := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := (support hw o).mp ho
    obtain ⟨j, hj, heq, _⟩ := extract_column hv i hi
    exact (support hn _).mpr ⟨j, hs i j hj, heq.symm⟩
  have hp : point f Q.mix = point f P.mix := by
    change (∑ i, Q.wt i • Q.columns f i) = _ at he
    rw [weighted_columns Q f hc] at he
    exact funext fun i ↦ by simpa using congrFun he i.succ
  have ha := extract_independent hv
  exact ⟨⟨hw, hc, extract_unique hv⟩, hc, hsub, hp, ha, independent_card ha⟩

end GroupOptimization.GroupSFM.Schrijver.Pack
