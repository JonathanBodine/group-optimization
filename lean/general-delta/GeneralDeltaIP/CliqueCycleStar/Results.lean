import GeneralDeltaChallenges.CliqueDoubles
import GeneralDeltaIP.CliqueUnpin.Results
import GeneralDeltaIP.CliqueLimit.Results

/-! # An even list with a common independent difference violates the two-star bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Wing

theorem cycleStar : CycleStar := by
  rintro E _ U m ⟨r,s,upper,lower⟩
  refine ⟨{r 0},s 0,r (Fin.succ 0),fun i ↦ r i.succ.succ,fun i ↦ s i.succ.succ,?_,?_,0,?_⟩
  · intro u v
    let w : Bits (Fin (m+2)) := Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.cons (α := fun _ ↦ ZMod 2) (∑ i, v i) v)
    have hw : ∑ i, w i = 0 := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp [w,CharTwo.add_self_eq_zero]
    obtain ⟨x,hx,val⟩ := lower w hw u
    refine ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,?_,?_⟩
    · rintro _ rfl
      simpa [w] using (val 0).1
    · simpa [w] using (val 0).2
    · intro i
      simpa [w] using (val i.succ.succ).1
  · intro x hx i
    obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
    obtain ⟨t,val⟩ := (upper _ mem).2
    rw [val,val,pin _ (Set.mem_singleton _),add_zero]
  intro x hx
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  have z := (upper _ mem).1
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,pin _ (Set.mem_singleton _),zero_add] at z
  rw [zero_mul,zero_add]
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ z

theorem noDoubles_of_cycle (cycle : DoubleToCycle) : NoDoubles := by
  intro D k hD
  obtain ⟨h,_,limit⟩ := twoStar D hD
  obtain ⟨n,hne,extract⟩ := cycle k (2*(h+1)+2) (by omega) ⟨h+2,by omega⟩
  refine ⟨n,hne,fun {E} _ U cap large ↦ ?_⟩
  obtain ⟨P,hP⟩ := extract U large
  obtain ⟨J,a,x,r,q,chart⟩ := cycleStar _ (2*(h+1)) hP
  obtain ⟨L,bound,eq⟩ := pinCap _ D J (pinCap _ D P cap)
  rw [← eq] at chart
  have small := limit L bound (modTwo L)
    ⟨E,modTwo L,.refl,Equiv.refl _,Replication.copies_id _⟩ a x r q chart
  omega

end GroupOptimization.GeneralDeltaIP.Clique
