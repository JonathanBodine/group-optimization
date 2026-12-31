import GeneralDeltaIP.DeviceStarSlots.Tests

/-! # Three physical slots in a connected block -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Function Relations Binary Block Matrix Module StarSlots
open scoped Classical

theorem starSlots : StarSlots := by
  intro E M C _ _ _ t s Y f fr c a _ fiber ev B sub comp i j ne one two
  obtain ⟨u,eu,readU,su⟩ := one
  obtain ⟨v,ev',readV,sv⟩ := two
  choose z hz out using lift_pair fr ev
  let X := center (equations Y f) Bᶜ
  have hu : Pair.Elementary X u :=
    ⟨Pair.mem_onSet.mpr ⟨eu.1,su⟩,eu.2.1,fun x hx ↦ eu.2.2 x hx.1⟩
  have hv : v ∈ X := Pair.mem_onSet.mpr ⟨ev'.1,sv⟩
  have first := test_mask hz out readU
  have full (k : Fin 3) : mask k ∈ X.map (tests z) :=
    all_masks (V := X.map (tests z)) ne ⟨u,hu.1,first⟩ ⟨v,hv,test_mask hz out readV⟩ k
  obtain ⟨D,db,sec⟩ := Clique.findSection _ B comp (tests z)
    (rank_tests fr fiber sub hz out) u hu (first ▸ mask_ne i)
  have contact (k : Fin 3) : k ∈ Clique.contacts X (tests z) := by
    obtain ⟨l,lk⟩ := exists_ne k
    exact ⟨_,full l,by simp [mask,lk]⟩
  choose slot inside read using fun k ↦ sec.slot k (contact k)
  have pair (k) : ∃ x ∈ center X Dᶜ, tests z x = mask k := by
    have h := full k
    rw [← sec.equal] at h
    exact h
  have same (x) (hx : x ∈ center X Dᶜ) : x ∘ slot = tests z x :=
    funext fun k ↦ read k x hx
  refine ⟨D,db,slot,?_,Set.range_subset_iff.mpr inside,?_⟩
  · intro k l eq
    obtain ⟨x,hx,maskEq⟩ := pair k
    have vals := (same x hx).trans maskEq
    have h : mask k k = mask k l :=
      (congrFun vals k).symm.trans ((congrArg x eq).trans (congrFun vals l))
    by_contra diff
    simp [mask,diff] at h
  intro y hy w
  constructor
  · intro test
    have fixed : omitOne id (f y ∘ a) = f y ∘ a := by
      have zero : parity id (f y ∘ a) = 0 := ev _ hy
      funext k
      rw [omitOne_apply,zero,zero_mul,add_zero]
    funext k
    obtain ⟨x,hx,maskEq⟩ := pair k
    have value := evaluate fr fiber sub hz out hy fixed hx.1
    rw [test x hx.1.1 (Pair.mem_onSet.mp hx).2,same _ hx,maskEq,mask_dot,mask_dot,fixed] at value
    exact value
  intro eq x hx sx
  have mem : x ∈ X := Pair.mem_onSet.mpr ⟨hx,sx.trans db⟩
  rw [same x (Pair.mem_onSet.mpr ⟨mem,sx⟩)]
  exact evaluate fr fiber sub hz out hy eq mem

end GroupOptimization.GeneralDeltaIP.Device
