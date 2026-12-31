import GeneralDeltaIP.Uniform.Program
import GroupOptimization.GroupConstrainedIP.EquationsWithVariableBounds
import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds

/-! # Strongly polynomial pricing for cap one

The finite bound on the degrees adapts the argument in Paper II,
`GroupConstrainedIP/RegularRows.lean`. The same equation program runs
for all tables. The bound is used only in the analysis.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

private theorem enlarge {q : ICode} {d e s d' e' s' : ℕ} {x : Value} {P : Value → Prop}
    (run : Runs q d e s x P) (hd : d ≤ d') (he : e ≤ e') (hs : s ≤ s') :
    Runs q d' e' s' x P := by
  obtain ⟨t,out,ht,hc,time,bits,ok⟩ := run
  refine ⟨t,out,ht,hc,time.trans (Nat.mul_le_mul_left 1 ?_),
    bits.trans (Nat.mul_le_mul_left 1 ?_),ok⟩
  · exact (Nat.pow_le_pow_left (by omega : s + 2 ≤ s' + 2) d).trans
      (Nat.pow_le_pow_right (by omega) hd)
  exact (Nat.pow_le_pow_left (by omega : s + x.width + 2 ≤ s' + x.width + 2) e).trans
    (Nat.pow_le_pow_right (by omega) he)

/-- Take the maximum over all group laws on sets of size at most `g`.
The numbering in each input transports its law to one of these sets. -/
theorem rankOrderBounded :
    ∃ q : ICode, ∀ g : ℕ, ∃ d e : ℕ, ∀ J : Center.Data, J.L.m ≤ g →
      RankOrderPromise J.sys.T → Solves q d e J.size J.input J.problem.Correct := by
  obtain ⟨q,hq⟩ := equationsWithVariableBounds
  refine ⟨q,fun g ↦ ?_⟩
  let law (m : ℕ) : Finite (AddCommGroup (Fin m)) := Finite.of_injective
    (fun H : AddCommGroup (Fin m) ↦ H.toAdd.add)
    (fun _ _ he ↦ AddCommGroup.ext he)
  let Family := Σ m : Fin (g+1), AddCommGroup (Fin m.val)
  choose d e run using fun M : Family ↦ @hq (Fin M.1.val) M.2 _
  obtain ⟨b,hb⟩ := Finite.exists_le (fun M : Family ↦ d M + e M)
  refine ⟨b,b,fun J hm h ↦ ?_⟩
  let M : Family := ⟨⟨J.L.m,Nat.lt_succ_of_le hm⟩,J.L.e.addCommGroup⟩
  have iso := @AddEquiv.symm _ _ J.L.e.add J.L.add.toAdd J.L.e.addEquiv
  have bd := hb M
  exact enlarge (run M J iso h) (by omega) (by omega) le_rfl

theorem uniformEquations : UniformEquations := by
  intro g
  obtain ⟨q,hq⟩ := rankOrderBounded
  obtain ⟨d,e,run⟩ := hq g
  let Ω := {J : Center.Data // LinearIndependent ℚ (overQ J.sys.T).row ∧
    Cap.AtMost (Cap.rowSpace J.sys.T) 1 ∧ J.L.m ≤ g}
  let J : Ω → Center.Data := Subtype.val
  let N := fun i ↦ (J i).size
  let src := fun i ↦ (J i).input
  have words : Time N (fun i ↦ (src i).words) := centerInputWords.pull J
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have data := tripleEquations_act (J := J) arg (fun i ↦ i.property.1)
  let valid := fun i out ↦ ∃ z, out = Value.ipAnswer z ∧ (J i).problem.Correct z
  have answers : Computes E valid := by
    obtain ⟨out,hout,ok⟩ := subroutine data (s := N) Small.base fun i ↦
      run (tripleEquations (J i)) i.property.2.2
        (uniform_rank_order i.property.1 i.property.2.1)
    refine ⟨out,hout,fun i ↦ ?_⟩
    obtain ⟨z,hz,h⟩ := ok i
    exact ⟨z,hz,(tripleEquations_correct (J i) z).mp h⟩
  obtain ⟨out,hout,ok⟩ := answers
  obtain ⟨p,b,c,h⟩ := Act.finish (N := N) (src := src) (h := words) (accept := valid) hout ok
  exact ⟨p,b,c,fun K hf hc hm ↦ h ⟨K,hf,hc,hm⟩⟩

theorem uniformBinary : UniformBinary := by
  intro g a
  obtain ⟨q,d,e,run⟩ := uniformEquations g
  exact ⟨q,d,e,fun J h ↦ enlarge (run J h.full h.cap h.order) le_rfl le_rfl (Nat.le_add_right ..)⟩

end GroupOptimization.GeneralDeltaIP.Pricing
