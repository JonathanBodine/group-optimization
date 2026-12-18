import GroupOptimization.CongruencySubmodular.MonomialScore
import GroupOptimization.Minimization.Seed.Simulation
import GroupOptimization.Minimization.Seed.Counter
import GroupOptimization.Minimization.Seed.Silent

namespace GroupOptimization.GroupSFM.Machine.Seed.Panel

def selectedCode := (right.comp right).comp left

def testCode : Code :=
  let k := selectedCode.comp (.prim .len)
  (k.pair (binary k .sub)).comp (.prim .eq)

def trivialCode : Code := .pair testCode selectedCode

private theorem test_short {x y z : Value} {N B m : ℕ} {A : Finset (Fin m)}
    (hw : (x.pair (y.pair ((Value.mask A).pair z))).words ≤ N)
    (hb : (x.pair (y.pair ((Value.mask A).pair z))).width ≤ B) :
    let src := x.pair (y.pair ((Value.mask A).pair z))
    Short silent N B src testCode (.bit (decide (m = 0))) 29 ∧
    Short silent N B src selectedCode (.mask A) 5 := by
  intro src
  let u := y.pair ((Value.mask A).pair z)
  let v := (Value.mask A).pair z
  simp only [Value.words,Value.width] at hw hb
  have a : Short silent N B src right u 1 := by
    apply Short.prim rfl <;> simp only [src,u,Value.words,Value.width] <;> omega
  have b : Short silent N B u right v 1 := by
    apply Short.prim rfl <;> simp only [u,v,Value.words,Value.width] <;> omega
  have c : Short silent N B v left (.mask A) 1 := by
    apply Short.prim rfl <;> (try simp only [v,Value.words,Value.width]) <;> omega
  have sel := (a.comp b).comp c
  have hm : m ≤ N := by simp only [Value.mask,Value.words] at hw; omega
  have le : Short silent N B (.mask A) (.prim .len) (.idx m) 1 := by
    apply Short.prim rfl <;> (try simp only [Value.words,Value.width]) <;> omega
  have k := sel.comp le
  have sub : Short silent N B (.pair (.idx m) (.idx m)) (.prim .sub) (.idx 0) 1 := by
    apply Short.prim (by simp [Prim.eval]) <;> simp only [Value.words,Value.width] <;> omega
  have zero := (k.pair k (by simp only [Value.words]; omega) (Nat.zero_le _) (Nat.zero_le _)).comp sub
  have eq : Short silent N B (.pair (.idx m) (.idx 0)) (.prim .eq) (.bit (decide (m = 0))) 1 := by
    apply Short.prim rfl <;> simp only [Value.words,Value.width] <;> omega
  have r := (k.pair zero (by simp only [Value.words]; omega) (Nat.zero_le _) (Nat.zero_le _)).comp eq
  exact ⟨r,sel⟩

theorem uniform :
    ∃ (p : Code) (c k : ℕ), ∀ I : Panel, (I.m = 0 → I.r ≤ 1) →
    ∃ t, Exec silent p I.input t (.signedBinary I.score) ∧
      t.time ≤ (I.size+2)^c ∧ t.bits ≤ (I.size+2)^k := by
  obtain ⟨p,t,h,fit,_⟩ := program
  have hu : Time size (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have bound : Time size (fun u ↦
      (t u).time * factor (t u).time + (6*(t u).time+100) * unitCost (t u).time) :=
    (fit.time.mul ((Small.const 64).mul hu)).add
      ((((Small.const 6).mul fit.time).add (.const 100)).mul hu)
  obtain ⟨c,hc⟩ := bound.bound
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.branch testCode trivialCode (.comp prepare p),c,b,fun I hem ↦ ?_⟩
  have hi : Trace silent false p I.input (t I) (.signedBinary I.score) := h I
  let N := (t I).time
  let B := max (t I).bits 3
  have hw : I.input.words ≤ N := hi.sized.2.1
  have hk : I.input.width ≤ B := hi.sized.2.2.1.trans (le_max_left _ 3)
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t I).bits 3) le_rfl (le_max_left _ _)
  have hz : (t I).seen = 0 := rs.symm.trans (noQueries hr).2
  have hb' : B ≤ (I.size+2)^b := by
    simpa only [env,Nat.add_zero] using hb I 0 ⟨trivial,hz.le⟩
  have pair : Short silent N B I.input testCode (.bit (decide (I.m = 0))) 29 ∧
      Short silent N B I.input selectedCode (.mask I.selected) 5 := test_short hw hk
  have hu := positiveCost N
  by_cases he : I.m = 0
  · simp only [he,decide_true] at pair
    have small : (Value.mask I.selected).words ≤ N := by
      simp only [input,Value.words] at hw
      omega
    have h0 := pair.1.pair pair.2 (by simp only [Value.words]; omega) (Nat.zero_le _)
      (by simp)
    obtain ⟨q,hq,qt,qb,_⟩ := pair.1
    obtain ⟨s,hs,st,sb,_⟩ := h0
    have hy : Value.pair (.bit true) (.mask I.selected) = .signedBinary I.score := by
      rw [I.empty_score he (hem he)]
      congr 1
      exact Value.vec_eq he fun i _ _ ↦ by have := i.isLt; omega
    rw [hy] at hs
    refine ⟨_,.branchT hq hs,le_trans ?_ (hc I),(max_le qb sb).trans hb'⟩
    simp only [Cost.join,Nat.add_mul] at st ⊢
    unfold N at *
    omega
  · have prep : Short silent N B I.input prepare (.pair (seed false) I.input) (6*N+52) :=
      prepare_short (Nat.pos_of_ne_zero he) hw hk
    simp only [he,decide_false] at pair
    obtain ⟨q,hq,qt,qb,_⟩ := pair.1
    obtain ⟨s,hs,st,sb,_⟩ := prep
    refine ⟨_,.branchF hq (.comp hs hr),le_trans ?_ (hc I),(max_le qb (max_le sb rb)).trans hb'⟩
    rw [Nat.add_mul] at st
    simp only [Cost.join,Nat.add_mul]
    unfold N at *
    omega

end GroupOptimization.GroupSFM.Machine.Seed.Panel
