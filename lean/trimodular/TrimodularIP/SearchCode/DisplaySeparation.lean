import TrimodularIP.SearchCode.Display
import TrimodularIP.SearchCode.FractionSeparation

/-!
# Lemma 3.1 for arbitrary rational displays and fractional queries

The input carries fractions for the LP, the projection list, the ordinary
machine units, and the enclosing data. No representation of S is used.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin.Problem

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates

variable (I : Problem) (p : I.P.Presentation)

def displayInput := Value.pair (.pair (Seed.seed true) I.data) p.encode

/-- Only the explicit LP changes. In particular, the data consulted by
the oracle are identical, and no oracle reply has to be translated. -/
def scaled : Problem where
  k := I.k
  P := p.scaled
  data := I.data
  S := I.S
  accept := I.accept
  box := by rw [p.points_eq]; exact I.box
  sub := by rw [p.points_eq]; exact I.sub

variable {Ω : Type} {F : Ω → Problem}

theorem FractionOracle.scaled (h : FractionOracle F) (r : ∀ i, (F i).P.Presentation) :
    FractionOracle (fun i ↦ (F i).scaled (r i)) := by
  obtain ⟨q,d,e,hq⟩ := h
  refine ⟨q,d,e,fun i x hx ↦ hq i x ?_⟩
  rw [← (r i).points_eq]
  exact hx

theorem scaleInput (r : ∀ i, (F i).P.Presentation) :
    Binary (fun i ↦ (F i).displayInput (r i)) (fun i ↦ ((F i).scaled (r i)).source) := by
  have a := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (r i).encode)
  exact a.fst.pair (Binary.map a.fst.fst a.snd fun _ g ↦ Shadow.Presentation.program (r := r) g)

theorem presentedSeparation (h : FractionOracle F) (r : ∀ i, (F i).P.Presentation) :
    Procedure (fun i ↦ (F i).displayInput (r i)) (fun i ↦ (F i).result) := by
  obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp (fractionSeparation
    (h.scaled r) (fun i ↦ (r i).integral))
  exact Procedure.iff_binary.mpr ⟨v,(scaleInput r).seq hv,ok⟩

/-- A single integer program for all instances and all exact presentations
of their rational rows. Includes empty projections and zero dimensions. -/
theorem displaySeparation (h : FractionOracle F) :
    ∃ (q : ICode) (d e : ℕ), ∀ i (p : (F i).P.Presentation),
      Runs q d e (size ((F i).displayInput p)) ((F i).displayInput p) (F i).result := by
  let J := (i : Ω) × (F i).P.Presentation
  let π : J → Ω := Sigma.fst
  obtain ⟨q,d,e,run⟩ := presentedSeparation (h.pull π) (fun j ↦ j.2)
  exact ⟨q,d,e,fun i p ↦ run ⟨i,p⟩⟩

end GroupOptimization.TrimodularIP.Margin.Problem
