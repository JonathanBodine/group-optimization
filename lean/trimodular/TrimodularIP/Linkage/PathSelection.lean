import TrimodularIP.Linkage.LiftPath
import TrimodularIP.Linkage.Lex

/-! # Simultaneous minimizing lifts along a segment of refining costs

At an interior sample the minimizing lifts are unique. A generic refinement
therefore selects them all. If a synchronized reading changed at a crossing,
every selected lift would move by the same step and acquire a common one.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Sites Sites.Projection Matrix Finset Function Filter Topology
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n k : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {a b P Q : Form n} {f : Fin (k+1) → ℝ}
  {h : LocalData D F γ I} {u : Fin k → I → Fin n → ℝ} {p : τ → ι}

theorem LiftIntervals.simultaneous (c : LiftIntervals h a b f u)
    (hp : ∀ t, p t ∈ I) (hi : Injective p) (hP : Free D I P)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Refines D I (Mix a b t) P) (i : Fin k) :
    Simultaneous D I p (fun s ↦ u i ⟨p s,hp s⟩) P := by
  obtain ⟨t,hl,hu⟩ := exists_between
    (c.cuts.strict (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(c.cuts.bounds _).1.trans hl.le,hu.le.trans (c.cuts.bounds _).2⟩
  have hf := (c.segmentData.2.2.2 t ht).1.free
  have ha : Free D I a := by
    simpa [Mix] using (c.segmentData.2.2.2 0 ⟨le_rfl,zero_le_one⟩).1.free
  obtain ⟨ε,⟨hg,he⟩,hε⟩ := (((c.segmentData.1.change (Mix a b t)).and
    (small_refine h hf a)).and self_mem_nhdsWithin).exists
  have hf' : Free D I (Mix a b t + ε • a) := fun y hy ↦
    add_nonneg (hf y hy) (mul_nonneg (show 0 < ε from hε).le (ha y hy))
  have hx := c.best i t ⟨hl.le,hu.le⟩
  have hy (q : I) : Best D I (Mix a b t + ε • a) q (u i q) := by
    obtain ⟨y,hy⟩ := best_exists h hf' q.property
    have eq : u i q = y := by
      by_contra hn
      exact (c.better i t ⟨hl,hu⟩ q y hy.1 hn).not_ge
        ((he _ q.property y hy).2 _ ((hx q).mem h))
    rwa [eq]
  exact ⟨⟨⟨hp,hi,fun s ↦ (hx ⟨p s,hp s⟩).1⟩,hP,
    fun s ↦ (hr t ht _ (hp s) _ (hx ⟨p s,hp s⟩)).2⟩,_,hg,
    ⟨hp,hi,fun s ↦ (hy ⟨p s,hp s⟩).1⟩,hf',fun s ↦ (hy ⟨p s,hp s⟩).2⟩

theorem Synchronized.along (hh : Synchronized D I p P Q)
    (c : LiftIntervals h a b f u) (hp : ∀ t, p t ∈ I) (hi : Injective p)
    (hP : Free D I P) (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Refines D I (Mix a b t) P)
    (s t : τ) (i j : Fin k) : Q (u i ⟨p s,hp s⟩) = Q (u j ⟨p t,hp t⟩) := by
  let q := fun z ↦ (⟨p z,hp z⟩ : I)
  have sel := c.simultaneous hp hi hP hr
  have sync (l : Fin k) (x y : τ) : Q (u l (q x)) = Q (u l (q y)) :=
    (hh _ (sel l)).1 x y
  have step (l m : Fin k) (e : l.succ = m.castSucc) :
      Q (u l (q s)) = Q (u m (q s)) := by
    by_contra hn
    have move (z : τ) : u l (q z) ≠ u m (q z) := by
      intro he
      exact hn ((sync l s z).trans ((congrArg Q he).trans (sync m z s)))
    have change := c.change e
    obtain ⟨r,hr₀,hr₁⟩ := change.unit _ (move s)
    apply (hh _ (sel m)).2 r
    intro z
    have he := congrArg (position D r) (change.same _ _ (move z) (move s))
    rw [map_sub,map_sub,hr₀,hr₁] at he
    have hne : 0 ≤ position D r (u l (q z)) := ((sel l).1.best z).mem h |>.1 r
    change position D r (u m (q z)) = 1
    exact ((sel m).1.1.binary h z r).resolve_left (by
      change position D r (u m (q z)) ≠ 0
      linarith)
  have fromStart (d : ℕ) (hd : d < k) :
      Q (u ⟨0,c.positive⟩ (q s)) = Q (u ⟨d,hd⟩ (q s)) := by
    induction d with
    | zero => rfl
    | succ d ih => exact (ih (by omega)).trans (step _ _ rfl)
  exact (fromStart i.val i.isLt).symm.trans ((fromStart j.val j.isLt).trans (sync j s t))

end GroupOptimization.TrimodularIP.Linkage
