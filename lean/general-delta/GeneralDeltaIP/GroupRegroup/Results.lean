import GeneralDeltaIP.GroupRegroup.Transfer

/-! # Regrouping the relation after a physical pivot -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Block Wing

namespace Regroup

variable {E M : Type} [Fintype M] {L : Rel E M} {F : Set M} {d : E}
  {x y : Bits (E ⊕ M)}

theorem old (read : Reads L d F) (res : residual d F y = 1)
    (hx : x ∈ pivot L y d) (clear : parity F (marks E M x) = 0) : x ∈ L := by
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  have zero : residual d F x = 0 := by
    change x (.inl d) + parity F (marks E M x) = 0
    rw [pin _ rfl,clear,zero_add]
  rcases mem_bump.mp mem with h|⟨u,hu,rfl⟩
  · exact h
  have hu0 : residual d F u = 0 := by
    change u (.inl d) + parity F (marks E M u) = 0
    rw [read u hu,CharTwo.add_self_eq_zero]
  rw [map_add,res,hu0,add_zero] at zero
  exact (one_ne_zero zero).elim

end Regroup

theorem regroup : Regroup := by
  intro E M I _ _ _ T L s r g C y d i F grp all more lit res x hx _ a ha b hb pairEq
  let P := pivot L y d
  let g' := transfer g F (g b)
  let adjust (z : Bits M) := z - parity F z • pair a b
  have clear (z) : parity F (adjust z) = 0 := by
    unfold adjust
    rw [map_sub,map_smul,Regroup.crosses ha hb,smul_eq_mul,mul_one,sub_self]
  have same (z) : collapse g' z = collapse g (adjust z) :=
    Regroup.corrected lit.1.2.1 ha b z
  have lift (z) (code : collapse g' z ∈ C) : ∃ w ∈ P, marks E M w = z := by
    rw [same] at code
    obtain ⟨u,hu,eq⟩ := grp.lift (by rw [all]; exact Set.subset_univ _) code
    have pin : u ∈ P := by
      refine mem_center_iff.mpr ⟨mem_bump.mpr (.inl hu),?_⟩
      rintro _ rfl
      rw [lit.2 u hu,eq,clear]
    refine ⟨_,P.add_mem pin (P.smul_mem (parity F z) hx),?_⟩
    rw [map_add,map_smul,pairEq,eq]
    exact sub_add_cancel ..
  have surj : Surjective g' := by
    apply Regroup.onto lit.1
    intro j
    obtain ⟨m,_,h⟩ := grp.cover j
    exact ⟨m,h⟩
  have full := Regroup.all_active P C surj grp.full lift
  refine ⟨⟨more.2.2.pin _,grp.count,?_,grp.rank,grp.full,grp.weight,?_,?_⟩,full⟩
  · intro j
    obtain ⟨m,eq⟩ := surj j
    exact ⟨m,full.symm ▸ Set.mem_univ _,eq⟩
  · intro u hu v hv eq
    have zero : marks E M (u-v) = 0 := by rw [map_sub,eq,sub_self]
    have mem := Regroup.old lit.2 res (P.sub_mem hu hv) (by rw [zero,map_zero])
    exact sub_eq_zero.mp (grp.inj mem L.zero_mem (zero.trans (map_zero _).symm))
  intro z
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun _ h ↦ ⟨u,hu,h⟩,?_⟩
    let v := u - parity F (marks E M u) • x
    have mv : v ∈ P := P.sub_mem hu (P.smul_mem _ hx)
    have eq : marks E M v = adjust (marks E M u) := by
      unfold v adjust
      rw [map_sub,map_smul,pairEq]
    have old := Regroup.old lit.2 res mv (by rw [eq,clear])
    rw [same,← eq]
    exact grp.code old
  exact fun h ↦ lift z h.2

end GroupOptimization.GeneralDeltaIP.Relations
