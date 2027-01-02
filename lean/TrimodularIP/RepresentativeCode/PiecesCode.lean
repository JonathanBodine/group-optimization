import TrimodularIP.RepresentativeCode.Pieces
import GroupOptimization.Graphic.GridProgram

/-! # Computing the union of character-trivial components -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites
namespace Pieces

variable {Ω : Type} {E : Env Ω} {m n p : Ω → ℕ}
  {C : ∀ u, Mat ℤ (n u) (m u)} {f : ∀ u, Fin (m u) → Fin (n u)}
  {A : ∀ u, Mat ℚ (n u) (m u)} {h : ∀ u, Fin (n u) → ℤ}

theorem edgesCode (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (hf : SP E (fun u ↦ .indices fun a ↦ (f u a).val)) :
    SP E (fun u ↦ .mat (edges (C u) (f u))) := by
  have c : SP E (fun u ↦ .mat (overQ (C u))) := hc
  refine (hf.len.mul c.len).vec fun D l ht ↦ (c.len.pull l).vector fun U s hi ↦ ?_
  have a := (hf.len.pull l).gridRow (c.len.pull l) ht
  have b := (c.len.pull l).unpackVertex (hf.len.pull l) ht
  have z := ((((c.pull l).line b).entry a).eqQ (Run.zeroQ D)).pull s
  have x := (hi.eqFin (b.pull s)).iteQ (Run.oneQ U) (Run.zeroQ U)
  have y := (hi.eqFin (((hf.pull l).indexAt a).pull s)).iteQ (Run.oneQ U) (Run.zeroQ U)
  exact (z.iteQ (Run.zeroQ U) (x.subQ y)).congr fun u ↦ by
    simp [edges,overQ,Graphic.Grid.row]

theorem checkCode {z : Ω → ℤ} (hp : SP E (fun u ↦ .idx (p u)))
    (hz : SP E (fun u ↦ .rat (z u))) (hm : ∀ u, p u = 2 ∨ p u = 3)
    (hb : ∀ u, |z u| ≤ 3) : SP E (fun u ↦ .bit (decide ((p u : ℤ) ∣ z u))) := by
  refine ((hz.eqQ (Run.zeroQ E)).disj ((hz.eqQ hp.castQ).disj (hz.eqQ hp.castQ.negQ))).iff
    fun u ↦ ?_
  have h := abs_le.mp (hb u)
  rcases hm u with e|e <;> rw [e] <;> norm_cast <;> omega


theorem oneCode {a : ∀ u, Fin (m u)}
    (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (ha : SP E (fun u ↦ .idx (a u).val))
    (hp : SP E (fun u ↦ .idx (p u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hmod : ∀ u, p u = 2 ∨ p u = 3)
    (hb : ∀ u a, |h u ⬝ᵥ (C u).col a| ≤ 3) :
    SP E (fun u ↦ .bit (decide ((p u : ℤ) ∣ h u ⬝ᵥ (C u).col (a u)))) := by
  have c : SP E (fun u ↦ .mat (overQ (C u))) := hc
  have d := hh.dot (c.matrixColumn ha)
  exact checkCode hp (z := fun u ↦ h u ⬝ᵥ (C u).col (a u))
    (d.congr fun u ↦ by simp [dotProduct,overQ]) hmod (fun u ↦ hb u (a u))

theorem columnCode {L : ∀ u, Fin (n u) → Fin (n u)} (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (hf : SP E (fun u ↦ .indices fun a ↦ (f u a).val))
    (hk : SP E (fun u ↦ .indices fun i ↦ (L u i).val))
    (hp : SP E (fun u ↦ .idx (p u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hmod : ∀ u, p u = 2 ∨ p u = 3)
    (hb : ∀ u a, |h u ⬝ᵥ (C u).col a| ≤ 3) :
    SP E (fun u ↦ .mask (univ.filter fun i ↦ (∃ a, C u i a ≠ 0) ∧ ∀ a,
      L u i = L u (f u a) → (p u : ℤ) ∣ h u ⬝ᵥ (C u).col a)) := by
  have c : SP E (fun u ↦ .mat (overQ (C u))) := hc
  refine hc.len.mask fun D l hi ↦ ?_
  have e := (hf.len.pull l).any (R := fun (i : Steps n) a ↦
      C i.1 i.2 a ≠ 0) fun F r h' ↦
    (((((c.pull l).line hi).pull r).entry h').eqQ (Run.zeroQ F)).neg.iff fun u ↦ by
      simp [overQ]
  refine (e.conj ((hf.len.pull l).all (R := fun (i : Steps n) a ↦
    L i.1 i.2 = L i.1 (f i.1 a) →
      (p i.1 : ℤ) ∣ h i.1 ⬝ᵥ (C i.1).col a) ?_)).iff fun u ↦ by simp
  intro F r h'
  have t := (((hk.pull l).indexAt hi).pull r).eqFin
    ((hk.pull (r.trans l)).indexAt ((hf.pull (r.trans l)).indexAt h'))
  have ok := oneCode (hc.pull (r.trans l)) h' (hp.pull (r.trans l)) (hh.pull (r.trans l))
    (fun u ↦ hmod u.1.1) (fun u ↦ hb u.1.1)
  exact (t.neg.disj ok).iff fun u ↦ by rw [imp_iff_not_or]

theorem removalCode (ha : SP E (fun u ↦ .mat (A u))) (hm : SP E (fun u ↦ .idx (m u)))
    (hp : SP E (fun u ↦ .idx (p u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hv : ∀ u, UnitSpace (image (A u))) (hmod : ∀ u, p u = 2 ∨ p u = 3)
    (hb : ∀ u q, Circuits.Circuit (image (A u)) q → |h u ⬝ᵥ q| ≤ 3) :
    SP E (fun u ↦ .mask (trivialPositions (image (A u)) (p u) (h u)).toFinset) := by
  have hc := integralCode ha hm hv
  have c : SP E (fun u ↦ .mat (overQ (integralColumns (hv u)))) := hc
  have hf : SP E (fun u ↦ .indices fun a ↦ (pivot (A u) a).val) :=
    ha.greedyOrder ha.len.empty (fun _ ↦ rfl)
  have hk : SP E (fun u ↦ .indices fun i ↦ (key (hv u) i).val) := namesCode (edgesCode hc hf) ha.len
  refine (columnCode hc hf hk hp hh hmod fun u a ↦ hb u _ (column (hv u) a)).congr fun u ↦ ?_
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,Set.mem_toFinset,trivial_iff (hv u)]

end Pieces
end GroupOptimization.TrimodularIP.RepresentativeCode
