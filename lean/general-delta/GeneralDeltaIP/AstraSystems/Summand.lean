import GeneralDeltaIP.AstraSystems.Portion
import GeneralDeltaIP.Paper6.Oracles

/-! # Theorem 18.2. Each component is a coordinate summand on both sides. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading
open Catalogue


variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}

namespace Portion

variable {V : Finset (Fin F.t)} {i : Fin n} {x : Fin n → ℚ}


theorem cap (g : Coupled F) (c : Closed F V)
    (p : PackOn F V q) (hb : (blocks F V).Nonempty) :
    Cap.rho (Cap.rowSpace F.M ⊔ Cap.rowSpace (mask F V)) ≤ 2^q := by
  refine limit (B := blocks F V) g.tu ?_ (fun _ b ↦ (mem_filter.mp b).2) p
  rintro z a ⟨j,h⟩
  rcases clean g c a h with ⟨i,b,u,hu,v,hv,e,_⟩ | ⟨_,e⟩
  · exact ⟨i,b,u,hu,v,hv,e⟩
  obtain ⟨i,hi⟩ := hb
  have m : 0 ∈ F.terminals i := Set.mem_insert _ _
  exact ⟨i,hi,0,m,0,m,by rw [e]; ext; simp [intVec]⟩

theorem cutting (g : Coupled F) (c : Closed F V)
    (z : Fin n → ℚ) (mem : overQ F.M *ᵥ z = 0) :
    overQ F.M *ᵥ (coords F V).indicator z = 0 ∧
    overQ F.P *ᵥ (coords F V).indicator z = overQ (mask F V) *ᵥ z := by
  let H := ((overQ F.M).mulVecLin.comp (PortSign.clip (coords F V))).ker ⊓
    ((overQ F.P).mulVecLin.comp (PortSign.clip (coords F V)) - (overQ (mask F V)).mulVecLin).ker
  have sub : dependencies (overQ F.M) ≤ H := by
    apply DetectionProof.of_atoms
    intro x hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx.2.1
    change x j ≠ 0 at hj
    let y := (x j)⁻¹ • x
    have a : atom (dependencies (overQ F.M)) y := hx.scale (inv_ne_zero hj)
    have part : y ∈ H := by
      change overQ F.M *ᵥ (coords F V).indicator y = 0 ∧
        overQ F.P *ᵥ (coords F V).indicator y - overQ (mask F V) *ᵥ y = 0
      rcases clean g c a (j := j) (inv_mul_cancel₀ hj) with ⟨_,_,_,_,_,_,_,l,r⟩ | ⟨l,r⟩
      · rw [l,r,sub_self]
        exact ⟨a.1,rfl⟩
      simp [l,r]
    simpa [y,smul_smul,hj] using H.smul_mem (x j) part
  have h := sub (show z ∈ dependencies (overQ F.M) from mem)
  exact ⟨h.1,sub_eq_zero.mp h.2⟩

def localSpace (F : Frame n) (V : Finset (Fin F.t)) :=
  Cap.rowSpace F.M ⊔ Cap.rowSpace (mask F V)

theorem local_le (F : Frame n) (V : Finset (Fin F.t)) : localSpace F V ≤ F.space := by
  apply sup_le_sup le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases h : i ∈ V
  · refine Submodule.subset_span ⟨i,?_⟩
    ext j
    simp [Matrix.row,mask,h]
  have eq : (overQ (mask F V)).row i = 0 := by ext; simp [Matrix.row,mask,overQ,h]
  exact eq.symm ▸ (Submodule.zero_mem _)

theorem kernel (g : Coupled F) (c : Closed F V) (z : Fin n → ℚ)
    (hz : z ∈ dual (localSpace F V)) : (coords F V).indicator z ∈ dual F.space := by
  rw [localSpace,dual_sup,Cap.dual_rowSpace,Cap.dual_rowSpace] at hz
  rw [Frame.space,dual_sup,Cap.dual_rowSpace,Cap.dual_rowSpace]
  have e := cutting g c z hz.1
  exact ⟨e.1,e.2.trans hz.2⟩

theorem rows (g : Coupled F) (c : Closed F V) (z : Fin n → ℚ)
    (hz : z ∈ F.space) : (coords F V).indicator z ∈ localSpace F V := by
  rw [← dual_dual (localSpace F V),mem_dual]
  intro w hw
  have h := mem_dual.mp (kernel g c w hw) z hz
  rw [dotProduct_comm]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  by_cases m : j ∈ coords F V <;> simp [m]

theorem summand (g : Coupled F) (c : Closed F V) (p : Bool) :
    Summand (polar p F.space) (coords F V) := by
  intro z hz
  cases p
  · exact local_le _ _ (rows g c z hz)
  exact kernel g c z (dual_antitone (local_le _ _) hz)

theorem projection (g : Coupled F) (c : Closed F V) (p : PackOn F V q)
    (hb : (blocks F V).Nonempty) (b : Bool) :
    Cap.AtMost (project (polar b F.space) (coords F V)) (2^q) := by
  have row : Cap.AtMost (project F.space (coords F V)) (2^q) := by
    have eq : project F.space (coords F V) = project (localSpace F V) (coords F V) := by
      apply le_antisymm
      · rintro _ ⟨z,hz,rfl⟩
        exact ⟨_,rows g c z hz,funext fun j ↦ Set.indicator_of_mem j.2 z⟩
      exact Submodule.map_mono (local_le F V)
    rw [eq]
    exact (Cap.rho_le_iff.mp (cap g c p hb)).project _
  cases b
  · exact row
  have eq : project (dual F.space) (coords F V) = dual (project F.space (coords F V)) := by
    rw [dual_project]
    apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      refine mem_sectionSpace.mpr ⟨_,summand g c true _ hz,?_,funext fun j ↦
        Set.indicator_of_mem j.2 z⟩
      exact funext fun j ↦ Set.indicator_of_notMem j.2 z
    exact Submodule.map_mono inf_le_left
  exact eq.symm ▸ Cap.atMost_dual_iff.mpr row

end Portion

end GroupOptimization.GeneralDeltaIP.Astra.Systems
