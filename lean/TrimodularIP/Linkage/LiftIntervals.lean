import TrimodularIP.Linkage.CostIntervals
import TrimodularIP.Linkage.TieCrossing

/-!
# Optimality on a closed interval between successive tie parameters

The lifts selected at any interior sample remain optimal up to both
ends of the interval. Strict inequality in the interior is required
only against distinct lifts of the same site.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Sites Sites.Projection Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n k : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {a b : Form n} {W : Finset (Fin n → ℝ)} {f : Fin (k+1) → ℝ}
  {h : LocalData D F γ I} {s t : ℝ} {x y : Fin n → ℝ}

theorem CostIntervals.bounds (c : CostIntervals a b W f) (i : Fin (k+1)) :
    f i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨c.start.symm.trans_le (c.strict.monotone (Fin.zero_le i)),
    (c.strict.monotone (Fin.le_last i)).trans_eq c.finish⟩

theorem CostIntervals.closed (c : CostIntervals a b W f) (i : Fin k)
    (hs : s ∈ Set.Ioo (f i.castSucc) (f i.succ)) (ht : t ∈ Set.Icc (f i.castSucc) (f i.succ))
    (hx : x ∈ W) (he : Mix a b s x ≤ 0) : Mix a b t x ≤ 0 := by
  let B := {r : ℝ | (1-r) * a x + r * b x ≤ 0}
  have hB : IsClosed B := isClosed_le (by fun_prop) continuous_const
  have hsub : Set.Ioo (f i.castSucc) (f i.succ) ⊆ B :=
    fun _ hr ↦ (c.sameSign i hs hr hx).mp he
  have hcl := closure_minimal hsub hB
  rw [closure_Ioo (hs.1.trans hs.2).ne] at hcl
  exact hcl ht

omit [Fintype ι] in
theorem PositiveOnE.free (hp : PositiveOnE D I a) : Free D I a := by
  intro y hy
  by_cases h0 : y = 0
  · simp [h0]
  exact (hp y hy h0).le

structure LiftIntervals (h : LocalData D F γ I) (a b : Form n)
    {k : ℕ} (f : Fin (k+1) → ℝ) (u : Fin k → I → Fin n → ℝ) : Prop where
  segmentData : TieSegment D I (liftTieSet D I h) a b
  cuts : CostIntervals a b (liftTieSet D I h) f
  best : ∀ i : Fin k, ∀ t ∈ Set.Icc (f i.castSucc) (f i.succ), ∀ p : I,
    Best D I (Mix a b t) p (u i p)
  better : ∀ i : Fin k, ∀ t ∈ Set.Ioo (f i.castSucc) (f i.succ), ∀ p : I,
    ∀ y ∈ Lifts D I p, u i p ≠ y → Mix a b t (u i p) < Mix a b t y

/-- One selection works on every point of an open interval and gives a
(possibly nonunique) optimum on both boundaries, for each site at once. -/
theorem TieSegment.select (c : TieSegment D I (liftTieSet D I h) a b) :
    ∃ k : ℕ, ∃ f : Fin (k+1) → ℝ, ∃ u, LiftIntervals h a b f u := by
  obtain ⟨k,f,hf⟩ := costIntervals a b _ (fun x hx ↦ (c.2.2.1 x hx).1)
    (fun x hx ↦ (c.2.2.1 x hx).2)
  have free (i : Fin k) (t : ℝ) (ht : t ∈ Set.Icc (f i.castSucc) (f i.succ)) :
      Free D I (Mix a b t) :=
    (c.2.2.2 t ⟨(hf.bounds i.castSucc).1.trans ht.1,ht.2.trans (hf.bounds i.succ).2⟩).1.free
  choose s hs using fun i : Fin k ↦ exists_between (hf.strict (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  have mid (i) : s i ∈ Set.Ioo (f i.castSucc) (f i.succ) := hs i
  choose u hu using fun (i : Fin k) (p : I) ↦
    best_exists h (free i (s i) (Set.Ioo_subset_Icc_self (mid i))) p.property
  have best (i) (t) (ht : t ∈ Set.Icc (f i.castSucc) (f i.succ)) (p : I) :
      Best D I (Mix a b t) p (u i p) := by
    refine ⟨(hu i p).1,(lift_lower h p.property (free i t ht)).mpr fun r hr ↦ ?_⟩
    by_cases hn : u i p = realVec r
    · exact le_of_eq (congrArg _ hn)
    have hW : u i p - realVec r ∈ liftTieSet D I h :=
      (mem_liftTieSet h).mpr ⟨p,p.property,_,(hu i p).1,_,⟨r,hr,rfl⟩,hn,rfl⟩
    have ha : Mix a b (s i) (u i p - realVec r) ≤ 0 := by
      rw [map_sub,sub_nonpos]
      exact (hu i p).2 _ (lift_mem h hr)
    have he := hf.closed i (mid i) ht hW ha
    rwa [map_sub,sub_nonpos] at he
  refine ⟨k,f,u,c,hf,best,?_⟩
  intro i t ht p y hy hn
  have xbest := best i t (Set.Ioo_subset_Icc_self ht) p
  have hW : u i p - y ∈ liftTieSet D I h :=
    (mem_liftTieSet h).mpr ⟨p,p.property,_,xbest.1,_,hy,hn,rfl⟩
  have he : Mix a b t (u i p - y) ≠ 0 := hf.avoids i t ht _ hW
  rw [map_sub,sub_ne_zero] at he
  refine lt_of_le_of_ne (xbest.2 _ ?_) he
  obtain ⟨r,hr,rfl⟩ := hy
  exact lift_mem h hr

end GroupOptimization.TrimodularIP.Linkage
