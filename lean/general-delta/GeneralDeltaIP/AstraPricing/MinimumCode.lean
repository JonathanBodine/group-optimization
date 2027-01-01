import GeneralDeltaIP.AstraPricing.PlaneCode
import GeneralDeltaIP.AstraPricing.PeakCode

/-! # A uniform strongly polynomial program at every fixed multiplier dimension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace FM

variable {m k : ℕ}

variable {Ω : Type} {E : Env Ω} {M : Ω → ℕ}
theorem restoreCode {S : ∀ i, System (M i) (k+1)} {P : Ω → Point k}
    (x : SP E (fun i ↦ encode (S i))) (p : SP E (fun i ↦ (P i).encode)) :
    SP E (fun i ↦ (restore (S i) (P i)).encode) := by
  have u : SP E (fun i ↦ .integerVector fun j ↦ (S i j).u) :=
    x.len.vector fun _ l j ↦ uCode ((x.pull l).get (i := fun i ↦ i.2) j)
  have w : SP E (fun i ↦ .integerVector fun j ↦ (S i j).tail.slack (P i)) := by
    refine x.len.vector fun _ l j ↦ ?_
    have a := tailCode ((x.pull l).get (i := fun i ↦ i.2) j)
    have b := p.pull l
    exact (((b.snd.snd.mulQ a.snd.snd).subQ (a.snd.fst.mulQ b.snd.fst)).subQ
      (a.fst.dot b.fst)).congr fun _ ↦ by simp [Plane.slack,dotProduct]
  have r : SP E (fun i ↦ (extend (S i) (P i)).encode) := betweenCode u w
  have v : SP E (fun i ↦ .integerVector (fun j ↦ (extend (S i) (P i)).d * (P i).w j)) := by
    refine p.fst.len.vector fun _ l j ↦ ?_
    exact ((r.snd.pull l).mulQ ((p.fst.pull l).entry j)).congr fun _ ↦ by simp
  exact ((Paper.S1.Slice.prependZ r.fst v).both
    ((r.snd.mulQ p.snd.fst).both (r.snd.mulQ p.snd.snd))).congr fun _ ↦ by simp [restore,Point.encode]

theorem solveCode {S : ∀ i, System (M i) k} (x : SP E (fun i ↦ encode (S i))) :
    SP E (fun i ↦ (solve k (S i)).encode) := by
  induction k generalizing M with
  | zero =>
    have u : SP E (fun i ↦ .integerVector fun j ↦ (S i j).b) :=
      x.len.vector fun _ l j ↦ ((x.pull l).get (i := fun i ↦ i.2) j).snd.fst
    have w : SP E (fun i ↦ .integerVector fun j ↦ (S i j).r) :=
      x.len.vector fun _ l j ↦ ((x.pull l).get (i := fun i ↦ i.2) j).snd.snd
    have z : SP E (fun _ ↦ .integerVector (0 : Vec ℤ 0)) := by
      refine (Run.zero E).vector fun F _ _ ↦ ?_
      exact (Run.zeroQ F).congr fun _ ↦ by simp
    exact z.both (peakCode u w)
  | succ k ih =>
    simp only [solve]
    exact restoreCode x (ih (dropCode x))

end FM

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
