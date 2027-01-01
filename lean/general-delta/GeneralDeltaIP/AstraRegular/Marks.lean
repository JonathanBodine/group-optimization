import GeneralDeltaIP.AstraRegular.Normal

/-! # Detecting marks on a prescribed set of pins -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget

open Binary Relations Device Function Block
open scoped Classical

variable {E I : Type} {R : Relations.Rel E I}

variable (D : Normal R)

theorem quiet (z : Bits I) : Sum.elim (D.α z) z ∈ R := by simpa using word D z 0

theorem forced {z : Bits I} {Q : Set E} {x : Bits E} (sub : D.P ⊆ Q)
    (hx : x ∈ outputAt R z Q) : x = D.α z := by
  obtain ⟨⟨t,rfl⟩,pin⟩ := (out D _ _ _).mp hx
  have zero : t = 0 := by
    funext i
    have eq := pin _ (sub i.property)
    rwa [Pi.add_apply,D.zero z _ i.property,zero_add,D.slots] at eq
  rw [zero,map_zero,add_zero]

theorem part_mark (e : E) (ne : part D e ≠ 0) : part D e ∈ marked R := by
  refine ⟨ne,insert e D.P,Set.subset_univ _,?_⟩
  ext z
  rw [attain,LinearMap.mem_ker]
  constructor
  · rintro ⟨x,hx⟩
    rw [forced D (Set.subset_insert _ _) hx] at hx
    exact hx.2 _ (Set.mem_insert _ _)
  intro h
  refine ⟨_,quiet D z,?_⟩
  rintro i (rfl|hi)
  · exact h
  exact D.zero _ _ hi

theorem agree (z z' : Bits I) (same : ∀ a ∈ marked R, a z = a z') :
    D.α z = D.α z' := by
  funext e
  change part D e z = part D e z'
  by_cases zero : part D e = 0
  · simp [zero]
  exact same _ (part_mark D _ zero)

variable [Fintype E]

theorem gives {x : Bits E} (hx : x ∈ dual (fiberZero R)) : Gives R x (signal D x) := by
  intro v hv
  obtain ⟨t,eq⟩ := (D.mem v).mp hv
  have priv : D.β t ∈ fiberZero R := by rw [private_eq D]; exact ⟨t,rfl⟩
  have zero := mem_dual.mp hx _ priv
  rw [dotProduct_comm] at zero
  rw [eq,dotProduct_add,zero,add_zero]
  rfl

theorem signal_mark [Fintype I] (full : R.map (marks E I) = ⊤) {a} (ha : a ∈ marked R) :
    ∃ x, signal D x = a := by
  obtain ⟨x,hx,_,read⟩ := (detection R full _ a ha.1).mp ha
  exact ⟨x,LinearMap.ext fun z ↦ read _ (quiet D z)⟩

theorem common (Q : Set E) (z : Bits I) :
    z ∈ attainable R Q ↔ ∀ a ∈ sigma D Q, a z = 0 := by
  unfold sigma
  rw [← private_eq D]
  constructor
  · rintro hz _ ⟨x,hx,rfl⟩
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hx
    exact Detection.test (quiet D z) hz mem sub
  intro h
  exact Detection.lift (quiet D z) fun x hx sub ↦
    h _ ⟨x,Pair.mem_onSet.mpr ⟨hx.1,sub⟩,rfl⟩

theorem span [Fintype I] (full : R.map (marks E I) = ⊤) (Q : Set E) :
    sigma D Q = Submodule.span (ZMod 2) ((sigma D Q : Set (Form I)) ∩ marked R) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (fun _ h ↦ h.1))
  let L := Pair.onSet (dual (fiberZero R)) Q
  have eq : sigma D Q = L.map (signal D) := by unfold sigma; rw [← private_eq D]; rfl
  rw [eq]
  apply Submodule.map_le_iff_le_comap.mpr
  refine (span_elementary L).trans (Submodule.span_le.mpr ?_)
  intro x hx
  apply Submodule.mem_comap.mpr
  by_cases ne : signal D x = 0
  · rw [ne]; exact Submodule.zero_mem _
  have el := Pair.elementary_of_onSet hx
  exact Submodule.subset_span ⟨⟨x,hx.1,rfl⟩,(detection R full _ _ ne).mpr
    ⟨x,el,Set.subset_univ _,gives D el.1⟩⟩

theorem pins : Pins := by
  intro E I _ _ R full
  refine ⟨normal full,fun D ↦ ⟨fun Q ↦ ⟨common D Q,span D full Q⟩,part_mark D,
    fun _ h ↦ signal_mark D full h,?_⟩⟩
  intro z z' same Q
  ext x
  rw [out D,out D,agree D z z' same]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget
