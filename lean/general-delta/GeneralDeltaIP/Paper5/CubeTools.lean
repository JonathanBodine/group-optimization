import GeneralDeltaIP.Paper5.TensorMany
import GeneralDeltaIP.Paper5.Common
import GeneralDeltaIP.Paper5.Indicators

/-! # Lemma 5.6 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

theorem nonvanishing : Nonvanishing := by
  intro p d D qs hp hd _ nodup pr
  have : Fact p.Prime := ⟨hp⟩
  have out := (List.nodup_cons.mp nodup).1
  by_cases one : qs.length = 1
  · obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp one
    have : Fact q.Prime := ⟨pr q (by simp)⟩
    have ne : p ≠ q := by simpa using out
    refine ⟨_,fun _ ↦ rfl,?_⟩
    intro V _ _ many A g diag good
    obtain ⟨deg,start⟩ := good q (by simp)
    obtain ⟨z,h,k⟩ := tensorTwo ne d hd many A (g q) diag deg start
    exact ⟨z,h,by simpa using k⟩
  let S := qs.toFinset
  have ps : ∀ q ∈ S, Nat.Prime q := fun q h ↦ pr q (List.mem_toFinset.mp h)
  let G := (q : S) → ZMod q.val
  let m := ∏ q ∈ S, q
  letI : ∀ q : S, NeZero q.val := fun q ↦ ⟨(ps q q.property).ne_zero⟩
  have co : p.Coprime m := avoidPrime hp S ps (fun h ↦ out (List.mem_toFinset.mp h))
  have kill (y : G) : m • y = 0 := by
    funext q
    obtain ⟨b,h⟩ := show q.val ∣ m from dvd_prod_of_mem (fun q ↦ q) q.property
    rw [Pi.smul_apply,h,mul_comm,mul_smul,killedPrime,smul_zero,Pi.zero_apply]
  obtain ⟨n,law⟩ := separate (ZMod p) G p m (max D d) co (killedPrime p) kill
  refine ⟨n,fun h ↦ (one h).elim,?_⟩
  intro V _ _ many A g diag good
  let f (X : Finset V) := tensor A (univ ×ˢ X)
  let a (X : Finset V) : G := fun q ↦ g q.val (univ ×ˢ X)
  have degree : Degree (max D d) a := by
    apply multiDegree (f := fun q : S ↦ fun X ↦ g q.val (univ ×ˢ X))
    intro q
    exact (substitution (good _ (List.mem_toFinset.mp q.property)).1 (sameBits d)).weaken
      (le_max_left _ _)
  obtain ⟨T,_,same,change⟩ := law univ (by simpa using many) f a
    ((tensorDegree A).weaken (le_max_right _ _)) degree (fun i _ ↦ tensorChange hd A diag i)
  have e : f ∅ = 0 := by
    apply sum_eq_zero
    intro u _
    exact ite_eq_right fun h ↦ notMem_empty _ (mem_product.mp (h ⟨0,hd⟩)).2
  refine ⟨univ ×ˢ T,fun h ↦ change (h.trans e.symm),?_⟩
  intro q hq
  have he := congrFun same (⟨q,List.mem_toFinset.mpr hq⟩ : S)
  exact he.trans_ne (by simpa [a] using (good q hq).2)

theorem cubeTools : CubeTools := ⟨nonvanishing,commonValue,groupIndicator⟩

end GroupOptimization.GeneralDeltaIP.Paper.S5
