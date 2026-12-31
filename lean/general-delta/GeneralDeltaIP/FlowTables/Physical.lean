import GeneralDeltaIP.FlowTables.Lift
import GeneralDeltaIP.PanelSites.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open PortMap Terrain.Sorted Gain

variable {n t f : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Terminals.Path t}
    {e : Fin n ≃ Shore.Cells S}

open Terrain.Sorted.SiteProof
open private chosen backEntry from GeneralDeltaIP.PanelSites.Physical
open private sum_parts from GeneralDeltaIP.PanelSites.Assigned

def pad {n m : ℕ} (π : Fin m → Fin n) (t : Fin m → ℤ) (l : Fin n) : ℤ :=
  ∑ k, if π k = l then t k else 0

theorem pad_dot {m : ℕ} (π : Fin m → Fin n) (v : Fin m → ℤ) (x : Fin n → ℤ) :
    pad π v ⬝ᵥ x = v ⬝ᵥ (x ∘ π) := by
  simp only [dotProduct,pad,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem private_matrix (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports n) e F) :
    ∃ ρ : Fin f ≃ PortMinor.Rows p,
      ∀ z, F.M (ρ.symm z) = pad (Shore.label S z.1) ((D z.1).T z.2) := by
  obtain ⟨ρ,hρ⟩ := hm.1
  refine ⟨ρ,?_⟩
  rintro ⟨i,j⟩
  funext l
  obtain ⟨⟨a,b⟩,eq⟩ := (panelBijective part).2 l
  change Shore.label S a b = l at eq
  subst l
  simp only [hρ,submatrix_apply,Equiv.apply_symm_apply,chosen he,pad]
  have key (k) : Shore.label S i k = Shore.label S a b ↔
      (⟨i,k⟩ : Σ l, Shore.Domain S l) = ⟨a,b⟩ := (panelBijective part).1.eq_iff (a := ⟨i,k⟩) (b := ⟨a,b⟩)
  by_cases h : i = a
  · subst a
    have same (k) : Shore.label S i k = Shore.label S i b ↔ k = b := by
      rw [key]; simp
    simp [PortMinor.privateMat,base,same]
  have ne (k) : Shore.label S i k ≠ Shore.label S a b := fun e ↦ h (congrArg Sigma.fst ((key k).mp e))
  simp [PortMinor.privateMat,base,ne,h]

private theorem back (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (l : Fin t) (i) (j : Shore.Domain S i) :
    F.back A l (Shore.label S i j) =
      rows A i 0 l * (D i).a j + rows A i 1 l * (D i).b j := by
  simpa [mulVec,dotProduct,Pi.single_apply] using
    backEntry (A := A) he hm (Pi.single l 1) i j

theorem public_matrix (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports n) e F)
    (ok : ∀ i, Placed (rows A i) (P i)) (x : Fin n → ℤ) (v : Fin t) :
    (F.back A *ᵥ x) v =
      ∑ i, Tables.emit (P i) (FlowPrivate.trace (D i) (x ∘ Shore.label S i)) v := by
  change (∑ l, F.back A v l * x l) = _
  rw [← sum_parts part]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [back he hm,← (ok i).first,← (ok i).second,Pi.sub_apply,
    Tables.emit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,FlowPrivate.trace,Fin.sum_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,
    Finset.sum_add_distrib,add_mul,mul_assoc,← Finset.mul_sum,dotProduct,Function.comp_apply]
  ring!

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
