import TrimodularIP.RepresentativeCode.Slots
import TrimodularIP.RepresentativeCode.MinCode

/-! # Generating and reading the signed-copy array -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Toolkit GroupConstrainedIP.Certificates
namespace Slots

variable {Ω : Type} {E : Env Ω} {k m n p : Ω → ℕ}
    {D : ∀ u, Finset (Fin (n u))} {r x : ∀ u, Fin (n u) → ℤ}
    {A : ∀ u, Mat ℚ (n u) (m u)} {J : ∀ u, Finset (Fin (k u))}
    {F : ∀ u, Fin (k u) → Fin (n u) → ℤ} {g : ∀ u, Fin (n u + k u) → ℤ}

theorem activeCode (hd : SP E (fun u ↦ .mask (D u))) (hr : SP E (fun u ↦ .integerVector (r u))) :
    SP E (fun u ↦ .mask (active (D u) (r u))) := by
  refine (hd.len.mul (Run.const E 3)).mask fun U l ht ↦ ?_
  have i := (hd.len.pull l).gridRow (Run.const U 3) ht
  have j := (Run.const U 3).unpackVertex (hd.len.pull l) ht
  have a := absProgram ((hr.pull l).entry i)
  exact (((hd.pull l).mem i).conj (j.castQ.ltQ a)).iff fun u ↦ by
    simp only [active,mem_filter,mem_univ,true_and,Graphic.Grid.row]
    norm_cast

theorem rowsCode (hd : SP E (fun u ↦ .mask (D u))) (hr : SP E (fun u ↦ .integerVector (r u))) :
    SP E (fun u ↦ .integerMatrix (of (rows (D u) (r u)))) := by
  have ha := activeCode hd hr
  refine (hd.len.mul (Run.const E 3)).vec fun U l ht ↦ (hr.len.pull l).vector fun V s hj ↦ ?_
  have i := (hd.len.pull l).gridRow (Run.const U 3) ht
  have hp := (Run.zeroQ U).ltQ ((hr.pull l).entry i)
  have hn := (((ha.pull l).mem ht).pull s).conj (hj.eqFin (i.pull s))
  refine (hn.iteQ ((hp.pull s).iteQ (Run.oneQ V) (Run.oneQ V).negQ) (Run.zeroQ V)).congr
    fun u ↦ ?_
  simp [rows,sign,Graphic.Grid.row]
  split_ifs <;> simp_all

theorem joinedCode (ha : SP E (fun u ↦ .mat (A u))) (hm : SP E (fun u ↦ .idx (m u)))
    (hd : SP E (fun u ↦ .mask (D u))) (hf : SP E (fun u ↦ .integerMatrix (of (F u)))) :
    SP E (fun u ↦ .mat (joined (A u) (D u) (F u))) := by
  have hq : SP E (fun u ↦ .mat (overQ (of (F u)))) := hf
  exact Run.concat (U := fun u ↦ Vec ℚ (m u)) (encode := fun _ ↦ Value.rats)
    (x := fun u ↦ erased (A u) (D u)) (y := fun u ↦ overQ (of (F u)) * A u)
    (eraseCode ha hd hm) (hq.matrixMul ha hm)

theorem marksCode (hn : SP E (fun u ↦ .idx (n u))) (hj : SP E (fun u ↦ .mask (J u))) :
    SP E (fun u ↦ .mask (marks (n u) (J u))) := by
  refine (hn.empty.appendArray hj).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  cases i using Fin.addCases <;> simp

theorem extractCode (hd : SP E (fun u ↦ .mask (D u))) (hg : SP E (fun u ↦ .integerVector (g u))) :
    SP E (fun u ↦ .integerVector (extract (D u) (g u))) := by
  refine hideCode hd ?_
  exact hd.len.vector fun U l hi ↦ (hg.pull l).entry (j := fun u : Steps n ↦
    u.2.castAdd (k u.1)) hi

theorem extendCode {b : ∀ u, Fin (n u) → ℚ}
    (hk : SP E (fun u ↦ .idx (k u))) (hb : SP E (fun u ↦ .rats (b u))) :
    SP E (fun u ↦ .rats (extendZeros (k u) (b u))) := by
  exact Run.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat)
    (x := b) (y := fun u ↦ (0 : Fin (k u) → ℚ))
    hb (hk.vector fun U _ _ ↦ Run.zeroQ U)

theorem omittedRowsCode {R : ∀ u, Finset (Fin (n u + k u))}
    (hd : SP E (fun u ↦ .mask (D u))) (hR : SP E (fun u ↦ .mask (R u))) :
    SP E (fun u ↦ .mask (omittedRows (D u) (R u))) := by
  refine hd.len.mask fun U l hi ↦ ?_
  have hm := (hR.pull l).mem (i := fun u : Steps n ↦ u.2.castAdd (k u.1)) hi
  exact (((hd.pull l).mem hi).disj hm).iff fun _ ↦ by simp [omittedRows]

/-- The color form is returned with its actual omitted-coordinate mask.
The first estimate holds on the entire projected box used by the final LP. -/
theorem projectedExpansionCode {h a : ∀ u, Fin (n u) → ℤ} {b : ∀ u, Fin (n u) → ℚ}
    (ha : SP E (fun u ↦ .mat (A u))) (hm : SP E (fun u ↦ .idx (m u)))
    (hd : SP E (fun u ↦ .mask (D u))) (hf : SP E (fun u ↦ .integerMatrix (of (F u))))
    (hj : SP E (fun u ↦ .mask (J u))) (hp : SP E (fun u ↦ .idx (p u)))
    (hr : SP E (fun u ↦ .integerVector (r u))) (hb : SP E (fun u ↦ .rats (b u)))
    (hx : SP E (fun u ↦ .integerVector (x u)))
    (e : ∀ u, ExpansionData (A u) (D u) (F u) (J u) (p u) (r u) (h u) (a u))
    (hb' : ∀ u, 0 ≤ b u)
    (hc : ∀ u, Covers (project (image (A u)) (D u)) (p u) (a u) (fun i ↦ (b u i : ℝ)) 18)
    (hx' : ∀ u, realVec (x u) ∈ image (A u)) (hn : ∀ u, 0 ≤ x u) :
    ∃ (R : ∀ u, Finset (Fin (n u + k u))) (w : ∀ u, Fin (n u) → ℤ),
      (∀ u, R u = ((e u).start (hb' u) (hc u) (hx' u) (hn u)).D) ∧
      SP E (fun u ↦ .mask (omittedRows (D u) (R u))) ∧
      SP E (fun u ↦ .integerVector (w u)) ∧
      ∀ u, (∀ v, realVec v ∈ image (A u) → w u ⬝ᵥ v ≡ h u ⬝ᵥ v [ZMOD p u]) ∧
        (∀ i ∈ omittedRows (D u) (R u), w u i = 0) ∧
        (∀ v ∈ project (image (A u)) (omittedRows (D u) (R u)),
          -realVec (x u) ≤ v → v ≤ realVec (x u) →
          realVec (w u) ⬝ᵥ v ≤ 3 * cost (realVec (r u)) (realVec (hide (D u) (x u))) +
            36 * charge (b u) (realVec (hide (D u) (x u)))) ∧
        ∀ v ∈ image (A u), -realVec (x u) ≤ v → v ≤ realVec (x u) →
          realVec (w u) ⬝ᵥ v ≤ 3 * cost (realVec (r u)) (realVec (hide (D u) (x u))) +
            36 * charge (b u) (realVec (hide (D u) (x u))) := by
  let B := fun u ↦ (e u).start (hb' u) (hc u) (hx' u) (hn u)
  have hz := zeroProgram hj.len
  have H : BatchAvailable E B :=
    ⟨hm,hp,joinedCode ha hm hd hf,marksCode hd.len hj,appendProgram hr hz,
      extendCode hj.len hb,appendProgram (hideCode hd hx) hz⟩
  obtain ⟨hR,g,hg,hg'⟩ := projectedBatchCode H
  refine ⟨fun u ↦ (B u).D,_,fun _ ↦ rfl,omittedRowsCode (k := k) hd hR,
    extractCode hd (k := k) hg,fun u ↦ ?_⟩
  obtain ⟨hres,hzero,hlim⟩ := hg' u
  exact ⟨(e u).extracted (hb' u) (hc u) (hx' u) (hn u) hres,
    extract_vanish hzero, (e u).projectedLimit (hn u) hlim,
    (e u).limit (hb' u) (hc u) (hx' u) (hn u) hres⟩

theorem expansionCode {h a : ∀ u, Fin (n u) → ℤ} {b : ∀ u, Fin (n u) → ℚ}
    (ha : SP E (fun u ↦ .mat (A u))) (hm : SP E (fun u ↦ .idx (m u)))
    (hd : SP E (fun u ↦ .mask (D u))) (hf : SP E (fun u ↦ .integerMatrix (of (F u))))
    (hj : SP E (fun u ↦ .mask (J u))) (hp : SP E (fun u ↦ .idx (p u)))
    (hr : SP E (fun u ↦ .integerVector (r u))) (hb : SP E (fun u ↦ .rats (b u)))
    (hx : SP E (fun u ↦ .integerVector (x u)))
    (e : ∀ u, ExpansionData (A u) (D u) (F u) (J u) (p u) (r u) (h u) (a u))
    (hb' : ∀ u, 0 ≤ b u)
    (hc : ∀ u, Covers (project (image (A u)) (D u)) (p u) (a u) (fun i ↦ (b u i : ℝ)) 18)
    (hx' : ∀ u, realVec (x u) ∈ image (A u)) (hn : ∀ u, 0 ≤ x u) :
    ∃ w : ∀ u, Fin (n u) → ℤ, SP E (fun u ↦ .integerVector (w u)) ∧
      ∀ u, (∀ v, realVec v ∈ image (A u) → w u ⬝ᵥ v ≡ h u ⬝ᵥ v [ZMOD p u]) ∧
        ∀ v ∈ image (A u), -realVec (x u) ≤ v → v ≤ realVec (x u) →
          realVec (w u) ⬝ᵥ v ≤ 3 * cost (realVec (r u)) (realVec (hide (D u) (x u))) +
            36 * charge (b u) (realVec (hide (D u) (x u))) := by
  obtain ⟨_,w,_,_,hw,hg⟩ := projectedExpansionCode ha hm hd hf hj hp hr hb hx e hb' hc hx' hn
  exact ⟨w,hw,fun u ↦ ⟨(hg u).1,(hg u).2.2.2⟩⟩

end Slots
end GroupOptimization.TrimodularIP.RepresentativeCode
