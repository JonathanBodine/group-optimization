import GeneralDeltaIP.SiteOracle.Equations
import GeneralDeltaIP.DisplayRational.Results
import GeneralDeltaIP.CoreFind.Active
import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaIP.ReadingLabels.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

namespace SitePricing

open TrimodularIP.Margin TrimodularIP.Program

open private independent sameRows dualInput from GeneralDeltaIP.DisplayRational.Results

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n k p : Ω → ℕ}
  {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ}

theorem equations (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (D i).input)) :
    ∃ (r : Ω → ℕ) (H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      Binary src (fun i ↦ .integerMatrix (H i)) ∧
      ∀ i, Cap.Presents (H i) (Binary.dual (Cap.rowSpace (D i).T)) := by
  have prog : Computes (binaryEnv src) (fun i v ↦
      ∃ r, ∃ H : Matrix (Fin r) (Fin (n i)) ℤ, v = .integerMatrix H ∧
        Cap.Presents H (Binary.dual (Cap.rowSpace (D i).T))) := by
    refine Reading.Core.chooseAct seed data fun F x ↦ ?_
    obtain ⟨K,d,ok⟩ := dualInput (H := fun i ↦ (D i).T) (x.snd.fst.len.both x.fst)
    have mat : SP F (fun i ↦ .mat (overQ (K i))) := d.snd
    have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
    refine ⟨_,mat.pickRows ids,fun i ↦ ⟨_,independent (K i),rfl,?_⟩⟩
    rw [← ok]
    exact sameRows (K i)
  obtain ⟨_,out,proof⟩ := prog
  choose r H enc ok using proof
  exact ⟨r,H,actCongr out enc,ok⟩

theorem shiftCode (data : SP E (fun i ↦ (D i).input))
    (key : SP E (fun i ↦ .integerVector (h i))) :
    SP E (fun i ↦ .integerVector (shift (D i).a (D i).b (D i).c 1 (h i))) := by
  have first := key.entry (j := fun _ ↦ 0) (Run.zero E)
  have second := key.entry (j := fun _ ↦ 1) (Run.one E)
  have third := key.entry (j := fun _ ↦ 2) (Run.const E 2)
  have r := first.subQ second
  have s := second.subQ third
  refine data.snd.fst.len.vector fun _ l j ↦ ?_
  have a := (data.snd.fst.pull l).entry j
  have b := (data.snd.snd.fst.pull l).entry j
  have c := (data.snd.snd.snd.fst.pull l).entry j
  refine ((c.addQ ((r.pull l).mulQ a)).addQ ((s.pull l).mulQ b)).congr fun i ↦ ?_
  simp [shift]

theorem call {r : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i, Fin (n i) → (L i).G} {a : ∀ i, (L i).G}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (D i).input))
    (key : Binary src (fun i ↦ .integerVector (h i)))
    (lab : Binary src (fun i ↦ (L i).input))
    (tags : Binary src (fun i ↦ .labels (L i).e (γ i)))
    (rhs : Binary src (fun i ↦ .groupIndex (L i).e (a i)))
    (mat : Binary src (fun i ↦ .integerMatrix (H i))) :
    Binary src (fun i ↦ (request (D i) (h i) (L i) (γ i) (a i) (H i)).input (D i).I (-(D i).w)) := by
  have labels := lab.fst.pair (tags.pair rhs)
  have costs : Binary src (fun i ↦ .integerVector (-(D i).w)) := by
    refine Binary.map seed data fun _ z ↦ ?_
    exact negProgram z.snd.snd.snd.snd.snd
  have right : Binary src (fun i ↦ .integerVector
      (H i *ᵥ shift (D i).a (D i).b (D i).c 1 (h i))) := by
    refine Binary.map seed (mat.pair (data.pair key)) fun _ x ↦ ?_
    exact x.fst.matrixVecZ (shiftCode (D := D) (h := h) x.snd.fst x.snd.snd)
  have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
  exact seed.pair ((mat.pair right).pair
    (no.pair (labels.pair (data.snd.snd.snd.snd.fst.pair costs))))

end SitePricing
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
