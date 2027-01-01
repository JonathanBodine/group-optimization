import GeneralDeltaIP.AstraSystems.Atoms
import GeneralDeltaIP.AstraSystems.Switch

/-! # Lemma 18.1. The normalized cap from a catalogue on a specified vertex set. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading
open Catalogue

variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}


variable {N : ℕ} {A : Frame N} {B : Finset (Fin N)} {V : Finset (Fin A.t)}

/-- Terminal differences can be read from a subfamily of blocks. This
also applies when some rows are dependent, including all-zero systems. -/
def Exports (A : Frame N) (B : Finset (Fin N))
    (M : Matrix (Fin h) (Fin n) ℤ) (P : Matrix (Fin A.t) (Fin n) ℤ) :=
  ∀ x, atom (dependencies (overQ M)) x → (∃ j, x j = 1) →
    ∃ i ∈ B, ∃ u ∈ A.terminals i, ∃ v ∈ A.terminals i,
      overQ P *ᵥ x = intVec ℚ (u - v)

theorem limit {W : Matrix (Fin A.t) (Fin n) ℤ} (tu : M.IsTotallyUnimodular)
    (emit : Exports A B M W) (inc : ∀ i ∈ B, A.sites i ⊆ V) (hp : PackOn A V q) :
    Cap.rho (Cap.rowSpace M ⊔ Cap.rowSpace W) ≤ 2^q := by
  obtain ⟨r,s,a,f,_,inj,privateEq,full⟩ := selection M W
  obtain ⟨m,L,allowed,realize⟩ := Catalogue.build B f inj
  let X := M.submatrix a id
  let Y := W.submatrix f id
  let U := combine X Y
  have present : Nonempty (SignedPresentation U q) := by
    refine ⟨⟨r,s,m,finSumFinEquiv.symm,X,Y,L,rfl,full.1,tu.submatrix _ _,?_,
      Catalogue.packing inj allowed inc hp,?_⟩⟩
    · intro j
      obtain ⟨_,_,_,_,l,r,e⟩ := allowed j
      rw [e]
      exact Catalogue.simple l r
    intro x g z
    have same : dependencies (overQ X) = dependencies (overQ M) := by
      exact (Cap.dual_rowSpace X).symm.trans ((congrArg dual privateEq).trans (Cap.dual_rowSpace M))
    rw [same] at g
    obtain ⟨i,hi,u,hu,v,hv,eq⟩ := emit _ g z
    obtain ⟨j,hj⟩ := realize _ hi _ hu _ hv
    refine .inr (.inl ⟨j,?_⟩)
    ext k
    change (L j k : ℚ) = (overQ W *ᵥ x) (f k)
    rw [eq,hj]
    rfl
  rw [← full.2]
  exact Cap.rho_le_iff.mpr (signedCap U present.some).1

theorem minorBound : MinorBound := by
  intro n q F g pack
  refine ⟨(Cap.rho_dual F.space).symm,limit (A := F) (V := univ) (B := univ)
    g.tu ?_ (fun _ _ ↦ subset_univ _) (fun U pair _ bad ↦ pack U pair bad)⟩
  rintro x a ⟨j,one⟩
  obtain ⟨i,_,u,v,w,z,h⟩ := g.emit x a one
  exact ⟨i,mem_univ _,u,v,w,z,h⟩

end GroupOptimization.GeneralDeltaIP.Astra.Systems
