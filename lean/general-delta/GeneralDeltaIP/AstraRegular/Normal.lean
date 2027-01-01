import GeneralDeltaChallenges.AstraRegularDevice
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.DeviceDetect.Results

/-! # Constructing normal coordinates on the zero fiber -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget

open Binary Relations Device Function Block
open scoped Classical

variable {E I : Type} {R : Relations.Rel E I}

open PairRepair

theorem ext_word {v w : Bits (E ⊕ I)} (eq : phys E I v = phys E I w)
    (eq' : marks E I v = marks E I w) : v = w := by
  funext e
  cases e with
  | inl i => exact congrFun eq i
  | inr i => exact congrFun eq' i

theorem normal [Fintype E] (full : R.map (marks E I) = ⊤) : Nonempty (Normal R) := by
  let W := fiberZero R
  obtain ⟨P,_,basis,_⟩ := chartOn W Set.univ
    (fun x _ h ↦ funext fun i ↦ h i trivial)
  let F := restrictCoords (ZMod 2) P
  let f := ((marks E I).prod (F.comp (phys E I))).comp R.subtype
  have top : LinearMap.range f = ⊤ := by
    refine eq_top_iff.mpr ?_
    rintro ⟨z,t⟩ _
    have lift : z ∈ R.map (marks E I) := by rw [full]; exact Submodule.mem_top
    obtain ⟨v,hv,rfl⟩ := lift
    obtain ⟨x,_,val⟩ := exists_zero_extension P (t - F (phys E I v))
    obtain ⟨_,⟨w,⟨hw,hz⟩,rfl⟩,agree⟩ := basis.2 x
    have read : F (phys E I w) = t - F (phys E I v) :=
      (show F (phys E I w) = F x from funext fun i ↦ agree i i.property).trans val
    refine ⟨⟨w+v,R.add_mem hw hv⟩,Prod.ext ?_ ?_⟩
    · change marks E I (w+v) = _
      rw [map_add,LinearMap.mem_ker.mp hz,zero_add]
    change F (phys E I (w+v)) = t
    rw [map_add,map_add,read,sub_add_cancel]
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective top
  let u := R.subtype.comp s
  let S := (phys E I).comp u
  let α := S.comp (LinearMap.inl (ZMod 2) (Bits I) (Bits P))
  let β := S.comp (LinearMap.inr (ZMod 2) (Bits I) (Bits P))
  have output (z t) : F (S (z,t)) = t := congrArg Prod.snd (DFunLike.congr_fun hs (z,t))
  have input (z t) : marks E I (u (z,t)) = z := congrArg Prod.fst (DFunLike.congr_fun hs (z,t))
  have split (z t) : α z + β t = S (z,t) := by
    change S (z,0) + S (0,t) = _
    rw [← map_add]
    simp
  refine ⟨P,α,β,fun z p hp ↦ congrFun (output z 0) ⟨p,hp⟩,
    fun t p ↦ congrFun (output 0 t) p,fun v ↦ ?_⟩
  constructor
  · intro hv
    let z := marks E I v
    let t := F (phys E I v)
    have mem : phys E I (v - u (z,t)) ∈ W :=
      ⟨_,⟨R.sub_mem hv (s _).property,LinearMap.mem_ker.mpr
        (by rw [map_sub]; exact sub_eq_zero.mpr (input z t).symm)⟩,rfl⟩
    rw [map_sub] at mem
    refine ⟨t,?_⟩
    rw [split]
    apply sub_eq_zero.mp
    apply basis.1 _ mem
    intro i hi
    exact sub_eq_zero.mpr (congrFun (output z t) ⟨i,hi⟩).symm
  rintro ⟨t,ht⟩
  rw [split] at ht
  have eq : v = u (marks E I v,t) := ext_word ht (input _ _).symm
  exact eq.symm ▸ (s _).property

variable (D : Normal R)

theorem word (z : Bits I) (t : Bits D.P) : Sum.elim (D.α z + D.β t) z ∈ R :=
  (D.mem _).mpr ⟨t,rfl⟩

theorem out (z : Bits I) (Q : Set E) (x : Bits E) :
    x ∈ outputAt R z Q ↔ (∃ t, x = D.α z + D.β t) ∧ ∀ i ∈ Q, x i = 0 :=
  and_congr_left' (D.mem _)

theorem attain (z : Bits I) (Q : Set E) :
    z ∈ attainable R Q ↔ (outputAt R z Q).Nonempty := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hv
    have eq : Sum.elim (phys E I v) (marks E I v) = v := ext_word rfl rfl
    exact ⟨phys E I v,eq.symm ▸ mem,fun i hi ↦ pin _ ⟨i,hi,rfl⟩⟩
  rintro ⟨x,hx,zero⟩
  refine ⟨Sum.elim x z,Wing.mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact zero i hi

theorem private_eq : fiberZero R = LinearMap.range D.β := by
  ext x
  constructor
  · rintro ⟨v,⟨hv,hz⟩,rfl⟩
    obtain ⟨t,eq⟩ := (D.mem _).mp hv
    rw [LinearMap.mem_ker.mp hz,map_zero,zero_add] at eq
    exact ⟨t,eq.symm⟩
  rintro ⟨t,rfl⟩
  have h := word D 0 t
  rw [map_zero,zero_add] at h
  exact ⟨_,⟨h,LinearMap.mem_ker.mpr rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget
