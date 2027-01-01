import GeneralDeltaIP.AstraPricing.Minimum

/-! # Computing all paired inequalities, including absent pivots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace FM

variable {m k : ℕ}

variable {Ω : Type} {E : Env Ω} {M : Ω → ℕ}
def Plane.encode (A : Plane k) : Value :=
  .pair (.integerVector A.a) (.pair (.rat A.b) (.rat A.r))

def encode (S : System m k) : Value := .vec m fun j ↦ (S j).encode

def Point.encode (P : Point k) : Value :=
  .pair (.integerVector P.w) (.pair (.rat P.z) (.rat P.d))

variable {A B : Ω → Plane (k+1)}

theorem uCode (x : SP E (fun i ↦ (A i).encode)) :
    SP E (fun i ↦ .rat (A i).u) :=
  x.fst.entry (j := fun _ ↦ 0) (Run.zero E)

theorem tailCode (x : SP E (fun i ↦ (A i).encode)) :
    SP E (fun i ↦ (A i).tail.encode) := by
  refine Run.both (P := fun _ _ ↦ True) ?_ x.snd
  exact (Run.const E k).vector fun F l j ↦ (x.fst.pull l).entry
    (j := fun i : Steps (fun _ : Ω ↦ k) ↦ i.2.succ) (j.add (Run.one F))

theorem mixCode (x : SP E (fun i ↦ (A i).encode)) (y : SP E (fun i ↦ (B i).encode)) :
    SP E (fun i ↦ ((A i).mix (B i)).encode) := by
  have u := uCode x
  have v := uCode y
  have a := tailCode x
  have b := tailCode y
  have arr : SP E fun i ↦ .integerVector (fun j : Fin k ↦
      -(B i).u * (A i).tail.a j + (A i).u * (B i).tail.a j) := by
    refine (Run.const E k).vector fun _ l j ↦ ?_
    exact (((v.negQ.pull l).mulQ ((a.fst.pull l).entry j)).addQ
      ((u.pull l).mulQ ((b.fst.pull l).entry j))).congr fun _ ↦ by simp
  have h := (v.negQ.mulQ x.snd.fst).addQ (u.mulQ y.snd.fst)
  have t := (v.negQ.mulQ x.snd.snd).addQ (u.mulQ y.snd.snd)
  have d : SP E (fun _ ↦ .integerVector (0 : Vec ℤ k)) := by
    refine (Run.const E k).vector fun F _ _ ↦ ?_
    exact (Run.zeroQ F).congr fun _ ↦ by simp
  have z := Run.zeroQ E
  refine ((u.eqQ z).ite a (((z.ltQ u).conj (v.ltQ z)).ite
    (arr.both (h.both t)) (d.both ((Run.oneQ E).both z)))).congr fun i ↦ ?_
  by_cases e : (A i).u = 0
  · simp [Plane.mix,e]
  by_cases f : 0 < (A i).u ∧ (B i).u < 0 <;> simp [Plane.mix,e,f,Plane.encode]

theorem dropCode {S : ∀ i, System (M i) (k+1)} (x : SP E (fun i ↦ encode (S i))) :
    SP E (fun i ↦ encode (drop (S i))) := by
  refine (x.len.mul x.len).vec fun _ l j ↦ ?_
  have a := x.pull l
  exact mixCode (a.get (a.len.gridRow a.len j)) (a.get (a.len.unpackVertex a.len j))

end FM

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
