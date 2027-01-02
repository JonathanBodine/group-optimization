import TrimodularIP.RepresentativeCode.SignedDual

/-! # Program for the signed LP and its rational output rows -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates
namespace SignedLP

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {A B : ∀ u, Mat ℤ (m u) (n u)}
    {x c : ∀ u, Vec ℚ (m u)} {h : ∀ u, Vec ℤ (m u)}

theorem sumCode (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hb : SP E (fun u ↦ .integerMatrix (B u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .integerMatrix (A u + B u)) := by
  refine ha.len.vec fun U l hi ↦ (hn.pull l).vector fun V s hj ↦ ?_
  exact (((((ha.pull l).line hi).pull s).entry hj).addQ
    ((((hb.pull l).line hi).pull s).entry hj)).congr fun u ↦ by simp

theorem systemCode (ha : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .integerMatrix (system (A u))) := by
  have t := Minimum.transposeCode ha hn
  have z : SP E (fun u ↦ .integerMatrix (0 : Mat ℤ (n u) (m u))) :=
    hn.vec fun U l _ ↦ zeroProgram (ha.len.pull l)
  have y := Minimum.transposeCode (stackProgram t z) ha.len
  have w := Minimum.transposeCode (stackProgram z t) ha.len
  exact stackProgram (sumCode y w (hn.add hn)) (stackProgram (minus y) (minus w))

theorem append {y : ∀ u, Vec ℚ (n u)}
    (hx : SP E (fun u ↦ .rats (x u))) (hy : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .rats (Fin.append (x u) (y u))) :=
  Run.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat) (x := x) (y := y) hx hy

theorem solveCode (ha : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hx : SP E (fun u ↦ .rats (x u))) (hc : SP E (fun u ↦ .rats (c u)))
    (hh : SP E (fun u ↦ .integerVector (h u))) :
    SP E (fun u ↦ (answer (A u) (x u) (c u) (h u)).encode) := by
  have hm : SP E (fun u ↦ .mat (overQ (system (A u)))) := systemCode ha hn
  have hr : SP E (fun u ↦ .rats (rhs (x u))) :=
    append hx ((hx.len.add hx.len).vector fun U _ _ ↦ Run.zeroQ U)
  have hl : SP E (fun u ↦ .rats ((-30 : ℚ) • c u)) := by
    refine hc.len.vector fun U l hi ↦ ?_
    exact ((Run.const U 30).castQ.negQ.mulQ ((hc.pull l).entry hi)).congr fun u ↦ by norm_num
  have hs : SP E (fun u ↦ .rats (scores (h u) (c u))) := by
    refine append hl (append ?_ hh)
    exact hh.len.vector fun U l hi ↦ ((hh.pull l).entry hi).negQ
  exact call_program Toolkit.certified.2 hm hr ((hm.transposed (hn.add hn)).mulVec hs)

variable {v : ∀ u, Vec ℚ (m u + (m u + m u))} {z : ∀ u, Vec ℚ (n u + n u)}

theorem halves (hn : SP E (fun u ↦ .idx (n u))) (hz : SP E (fun u ↦ .rats (z u))) :
    SP E (fun u ↦ .rats (head (z u))) ∧ SP E (fun u ↦ .rats (tail (z u))) := by
  constructor
  · exact hn.vector fun U l hi ↦ (hz.pull l).entry
      (j := fun i : Steps n ↦ i.2.castAdd (n i.1)) hi
  exact hn.vector fun U l hi ↦ (hz.pull l).entry
    (j := fun i : Steps n ↦ i.2.natAdd (n i.1)) ((hn.pull l).add hi)

theorem readRows (hm : SP E (fun u ↦ .idx (m u))) (hv : SP E (fun u ↦ .rats (v u))) :
    SP E (fun u ↦ .rats (rowA (v u))) ∧ SP E (fun u ↦ .rats (rowB (v u))) := by
  have hw : SP E (fun u ↦ .rats (fun i : Fin (m u+m u) ↦ v u (i.natAdd (m u)))) :=
    (hm.add hm).vector fun U l hi ↦ (hv.pull l).entry
      (j := fun i : Steps (fun u ↦ m u + m u) ↦ i.2.natAdd (m i.1)) ((hm.pull l).add hi)
  obtain ⟨ha,hb⟩ := halves hm hw
  constructor
  · refine hm.vector fun U l hi ↦ ?_
    exact (((hb.pull l).entry hi).subQ ((ha.pull l).entry hi)).divQ
      ((Run.oneQ U).addQ (Run.oneQ U)) (fun _ ↦ by norm_num) |>.congr fun u ↦ by
        norm_num [rowA,mid,bot,head,tail]
  refine hm.vector fun U l hi ↦ ?_
  exact (((ha.pull l).entry hi).addQ ((hb.pull l).entry hi)).divQ
    ((Run.oneQ U).addQ (Run.oneQ U)) (fun _ ↦ by norm_num) |>.congr fun u ↦ by
      norm_num [rowB,mid,bot,head,tail]

theorem signsCode (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .mask (Minimum.plus (LP.toReal (x u)))) ∧
    SP E (fun u ↦ .mask (Minimum.negative (LP.toReal (x u)))) := by
  constructor
  · exact hx.len.mask fun U l hi ↦ ((Run.zeroQ U).ltQ ((hx.pull l).entry hi)).iff
      fun u ↦ by simp [Minimum.plus,LP.toReal,ratVec]
  exact hx.len.mask fun U l hi ↦ (((hx.pull l).entry hi).ltQ (Run.zeroQ U)).iff
    fun u ↦ by simp [Minimum.negative,LP.toReal,ratVec]

theorem unionCode (hx : SP E (fun u ↦ .rats (x u))) (hc : SP E (fun u ↦ .rats (c u))) :
    SP E (fun u ↦ .mask (Function.support (LP.toReal (x u)) ∪
      Function.support (LP.toReal (c u))).toFinset) := by
  refine hx.len.mask fun U l hi ↦ ?_
  have hy := (((hx.pull l).entry hi).eqQ (Run.zeroQ U)).neg
  have hz := (((hc.pull l).entry hi).eqQ (Run.zeroQ U)).neg
  exact (hy.disj hz).iff fun u ↦ by simp [LP.toReal,ratVec]

end SignedLP
end GroupOptimization.TrimodularIP.RepresentativeCode
