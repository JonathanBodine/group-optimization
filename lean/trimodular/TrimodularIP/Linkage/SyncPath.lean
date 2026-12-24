import TrimodularIP.Linkage.ComparisonCone
import TrimodularIP.Linkage.PathSelection
import TrimodularIP.Linkage.CostEndpoint

/-!
# Constancy of the common mask along the refining path in Lemma 6.5

First transfer a reading along a single ordered segment. The two generic
endpoint costs can then be joined through a common intermediate cost,
preserving the strict comparisons of the original objective throughout.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {a b P Q : Form n} {p : τ → ι} {u v : τ → Fin n → ℝ}
  {h : LocalData D F γ I} {x y : Fin n → ℝ}

/-- The initial and final selections have the same reading. The two
lifts can belong to different sites of the synchronized family. -/
theorem Synchronized.route (hh : Synchronized D I p P Q)
    (hp : ∀ t, p t ∈ I) (hi : Injective p) (hP : Free D I P)
    (ha : LiftRoute h a b)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, PreservesOrder (liftTieSet D I h) P (Mix a b t))
    (s t : τ) (hx : Best D I a (p s) x) (hy : Best D I b (p t) y) :
    Q x = Q y := by
  obtain ⟨k,hk,f,w,c,hstart,hend,_⟩ := ha
  rw [(hstart ⟨p s,hp s⟩ x).mp hx,(hend ⟨p t,hp t⟩ y).mp hy]
  exact hh.along c hp hi hP (fun t ht ↦ (hr t ht).refines hP) s t _ _

/-- The path proof of the synchronization step, with the same hypotheses
and conclusion as the alternative by successive position refinements. -/
theorem Synchronized.constantByPath (hh : Synchronized D I p P Q) (h : LocalData D F γ I)
    (hu : Simultaneous D I p u P) (hv : Simultaneous D I p v P) (s t : τ) :
    Q (u s) = Q (v t) := by
  obtain ⟨a,ga,pa,ha,oa,ua⟩ := hu.endpoint h
  obtain ⟨b,gb,pb,hb,ob,vb⟩ := hv.endpoint h
  have hp := hu.1.1.inside
  have hi := hu.1.1.distinct
  have hP := hu.1.2.1
  obtain ⟨c,_,hc,hc',hr⟩ := orderedPath h _ a b hP ga gb pa pb ha hb oa ob
  have hf : Free D I c := by
    simpa [Mix] using (hc.2.2.2 1 ⟨zero_le_one,le_rfl⟩).1.free
  obtain ⟨z,hz⟩ := best_exists h hf (hp s)
  exact (hh.route hp hi hP hc.route (fun t ht ↦ (hr t ht).1) s s (ua.best s) hz).trans
    (hh.route hp hi hP hc'.route (fun t ht ↦ (hr t ht).2) s t hz (vb.best t))

end GroupOptimization.TrimodularIP.Linkage
