import GeneralDeltaIP.SiteOracle.Marked
import GeneralDeltaIP.FactorTable.Residues

/-! A query family indexed by all valid sites fixes one deterministic choice
of optimizer, including when several words have the same profit. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

namespace SitePricing

open TrimodularIP.Margin TrimodularIP.Program

private structure Query where
  n : ℕ
  k : ℕ
  D : Site n k
  h : Fin 3 → ℤ
  valid : D.Valid

private def source (i : Query) :=
  Value.pair (Seed.seed true) (.pair i.D.input (.integerVector i.h))

private def trivial : Labelling.{0} 0 := FactorTable.basis 0 1 (by decide)

open private constant from GeneralDeltaIP.FactorTable.Residues

private theorem universal : ∃ r : ∀ i : Query, Site.Result i.n,
    Binary source (fun i ↦ (r i).input) ∧
    ∀ i : Query, i.D.Optimal i.h (fun _ ↦ True) (r i) := by
  have arg : Binary source source := Binary.arg _ _
  have lab : Binary source (fun _ ↦ trivial.input) :=
    Binary.map arg.fst arg.fst fun _ _ ↦ constant _
  have tags : Binary source (fun i ↦ .labels trivial.e (0 : Fin i.n → trivial.G)) := by
    refine Binary.map arg.fst arg.snd.fst fun _ d ↦ d.snd.fst.len.vec fun F _ _ ↦ ?_
    exact Run.const F (trivial.e.symm 0).val
  obtain ⟨r,code,ok⟩ := siteOracle (D := Query.D) (h := Query.h) (g := trivial.m)
    (L := fun _ ↦ trivial) (γ := fun _ ↦ 0) (a := fun _ ↦ trivial.r)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst) (bitData_iff.mpr arg.snd.snd)
    (bitData_iff.mpr lab) (bitData_iff.mpr tags) (bitData_iff.mpr lab.snd.snd)
    Query.valid (fun _ ↦ le_rfl)
  have eq (i : Query) : (fun x ↦ Gain.label (0 : Fin i.n → trivial.G) x = trivial.r) =
      (fun _ ↦ True) := by
    funext x
    apply propext
    exact iff_true_intro (by change Gain.label (0 : Fin i.n → trivial.G) x = 0; simp [Gain.label])
  exact ⟨r,bitData_iff.mp code,fun i ↦ eq i ▸ ok i⟩

end SitePricing

open TrimodularIP.Margin SitePricing

theorem plainSiteOracle : PlainSiteOracle := by
  obtain ⟨r,code,ok⟩ := universal
  let chooseWord : Site.Selector := fun {n k} D h ↦
    if v : D.Valid then r ⟨n,k,D,h,v⟩ else ⟨false,0⟩
  refine ⟨chooseWord,?_,?_⟩
  · intro n k D h v
    simpa only [chooseWord,dite_eq_left v] using ok ⟨n,k,D,h,v⟩
  intro Ω src n k D h seed data key valid
  let query (i : Ω) : Query := ⟨n i,k i,D i,h i,valid i⟩
  have arg : Binary src (fun i ↦ source (query i)) :=
    (bitData_iff.mp seed).pair ((bitData_iff.mp data).pair (bitData_iff.mp key))
  refine bitData_iff.mpr ((arg.seq (code.pull query)).congr fun i ↦ ?_)
  simp only [chooseWord,dite_eq_left (valid i),query]

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
