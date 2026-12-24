import TrimodularChallenges.Toolkit
import TrimodularIP.Toolkit.Graph
import TrimodularIP.Toolkit.Section
import TrimodularIP.Toolkit.IntegralOutput
import TrimodularIP.Representatives.Integral

/-! # Lemma 2.1 · All five clauses and the rational program -/

namespace GroupOptimization.TrimodularIP

open Circuits Function Matrix Representatives Sites Toolkit
open scoped Classical

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] {T : Matrix ρ ι ℤ}
  {V : Submodule ℝ (ι → ℝ)}

namespace KernelFacts

theorem forms (hv : UnitSpace V) (hc : Connected V) : FormSplitting V := by
  intro f hf
  refine ⟨fun g hg ↦ bothForms hv hc hf hg,fun q hq h0 ↦ splitForm hv hc hf hq h0,?_⟩
  intro z
  rw [← generatesForm hv hc hf]
  rfl

theorem bases (ht : T.IsTotallyUnimodular) : BasisAndForms (null T) := by
  have hv := UnitSpace.of_null ht
  refine ⟨fun B h ↦ any_basis hv (B := B) h,?_,
    fun x a hx ha ↦ tuIntegralRepresentations ht (a := a) (x := x) ha hx⟩
  intro q hq
  obtain ⟨B,H,j,e⟩ := circuit_column hv hq
  refine ⟨hv.unit q hq,B,coord H,j,(coord_iff hv).mp H,
    ⟨coord_tu H hv,coord_range H,?_,fun i ↦ (coord_spec H i).1,fun _ ↦ rebuild H⟩,e⟩
  ext i j
  rw [Matrix.one_apply]
  exact Toolkit.identity H i j

theorem sections (hv : UnitSpace V) : Sections V := by
  intro S
  obtain ⟨ht,hp⟩ := subspaces hv S
  refine ⟨ht,hp,fun B h ↦ ?_⟩
  have H : CoordBasis (inside V S) B :=
    (coord_iff (B := B) (unit_inside hv S)).mpr h
  exact section_preserves H hv

theorem conformal (hv : UnitSpace V) : ConformalSums V := by
  refine ⟨fun x hx ↦ decomposition hv.stable hx,
    fun z hz ↦ integralDecomposition hv (z := z) hz,?_⟩
  intro x hx hn z
  rw [positiveGenerators hv hx hn]
  change realVec z ∈ inside V (support x) ↔ _
  rw [mem_inside]
  simp

theorem lifts (ht : T.IsTotallyUnimodular) : SignedLifts (null T) := by
  intro x hx hn q hq
  obtain ⟨⟨a,ha,e,sa⟩,⟨b,hb,f,sb⟩⟩ := signedLifts ht hx hn (q := q) hq
  refine ⟨⟨a,ha,?_,sa⟩,b,hb,?_,sb⟩
  · intro i hi
    rw [← e,hide_of_notMem _ hi]
  intro i hi
  rw [← f,hide_of_notMem _ hi]

theorem components (ht : T.IsTotallyUnimodular) : Components T := by
  intro ha S hlin he
  have h : ColumnBasis T S := ⟨hlin,he⟩
  refine ⟨fun U hu x hx ↦ fundamental_direct ht h ha (U := U) hu hx,?_⟩
  intro i
  obtain ⟨htu,hc⟩ := fundamental_connected ht h ha i
  exact ⟨fundamental_components ht h ha i,htu,hc,forms (unit_inside (.of_null ht) _) hc⟩

end KernelFacts

theorem kernelToolkit : KernelToolkit := by
  refine ⟨?_,timedIntegralDecomposition⟩
  intro ι ρ _ _ T ht
  have hv := UnitSpace.of_null ht
  exact ⟨KernelFacts.bases ht,KernelFacts.sections hv,KernelFacts.conformal hv,
    KernelFacts.lifts ht,KernelFacts.components ht,KernelFacts.forms hv⟩

end GroupOptimization.TrimodularIP
