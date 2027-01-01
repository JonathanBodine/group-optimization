import GeneralDeltaIP.AstraHost.Basis

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical
open Terminal Relations Function BinaryMatroids findingSeparation_aux_search

/-! # The trace condition for reduction modulo two -/

variable {m : ℕ}

namespace Chart

variable {B : Board m} (D : Chart B)

theorem profile {J T : Set (Bits (Fin B.d))} (jt : J ⊆ T) (tv : T \ J ⊆ B.V)
    (sub : T ⊆ Set.range D.b) (span : B.V ⊆ lin T)
    {z} (hz : z ∈ B.V) :
    z ∈ lin J ∨ ∃ w ∈ T \ J, z - w ∈ lin J := by
  have mem := (D.support_iff sub z).mp (span hz)
  have js := jt.trans sub
  by_cases h : z ∈ lin J
  · exact .inl h
  rw [D.support_iff js] at h
  push Not at h
  obtain ⟨i,hi,miss⟩ := h
  have good : D.b i ∈ T \ J := ⟨mem i hi,miss⟩
  refine .inr ⟨_,good,(D.support_iff js _).mpr fun j hj ↦ ?_⟩
  rw [map_sub,D.unit_read,Pi.sub_apply] at hj
  by_cases e : j = i
  · have eq := (show ∀ a : (ZMod 2), a ≠ 0 → a = 1 by decide) _ hi
    subst j
    simp [eq] at hj
  rw [Pi.single_eq_of_ne e,sub_zero] at hj
  by_contra ne
  exact e (D.unique (tv ⟨mem j hj,ne⟩) (tv good) hz hj hi)

theorem separate {J T : Set (Bits (Fin B.d))} (jt : J ⊆ T) (sub : T ⊆ Set.range D.b)
    {z} (a : z ∈ lin J) (b : z ∈ lin (T \ J)) : z = 0 := by
  rw [← D.rebuild z]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have e : D.read z i = 0 := by
    by_contra h
    exact ((D.support_iff (Set.sdiff_subset.trans sub) z).mp b i h).2
      ((D.support_iff (jt.trans sub) z).mp a i h)
  rw [e,zero_smul]

end Chart

theorem pair_bound {M : Type} [Fintype M] (a b : M) : wt (pair a b) ≤ 2 := by
  have sub : support (pair a b) ⊆ {a,b} := by
    intro i hi
    by_contra miss
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at miss
    exact hi (by simp [pair,miss.1,miss.2])
  exact (Set.ncard_le_ncard sub).trans (by simpa using Set.ncard_insert_le a ({b} : Set M))

namespace Board

variable (B : Board m)

theorem traces {t : Bits (Fin B.d) →ₗ[(ZMod 2)] Bits (Fin (m+1))}
    (read : ∀ i, t (B.w i) = pair i.succ 0) : Terminal.Traces B.S B.Q t := by
  intro X sub
  obtain ⟨J,jx,sp,ind⟩ := exists_linearIndependent (ZMod 2) X
  obtain ⟨T,tc,jt,span,li⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn (ZMod 2) id J from ind) (Set.subset_union_left (t := B.V))
  obtain ⟨R,rs,tr,all,ir⟩ := exists_linearIndepOn_extension li
    (tc.trans (Set.union_subset (jx.trans sub) B.contains))
  rw [Set.image_id,Set.image_id] at span all
  have full : lin R = ⊤ := top_unique (B.spans ▸ (Submodule.span_le.mpr all : lin B.S ≤ lin R))
  obtain ⟨D,dr⟩ := Chart.pick rs full ir
  have td : T ⊆ Set.range D.b := dr.symm ▸ tr
  have tv : T \ J ⊆ B.V := fun _ h ↦ (tc h.1).resolve_left h.2
  have vs : B.V ⊆ lin T := Set.subset_union_right.trans span
  change lin J = lin X at sp
  rw [← sp]
  let P := lin J ⊓ B.Q
  let U := P ⊓ (lin (light (P.map t))).comap t
  have first {z} (hz : z ∈ B.V) (a : z ∈ lin J) : z ∈ U := by
    have p : z ∈ P := ⟨a,Submodule.subset_span hz⟩
    refine ⟨p,Submodule.subset_span (show t z ∈ light (P.map t) from
      ⟨Submodule.mem_map_of_mem p,?_⟩)⟩
    obtain ⟨i,rfl⟩ := hz
    rw [read]
    exact pair_bound _ _
  have second {z w} (hz : z ∈ B.V) (hw : w ∈ B.V) (a : z - w ∈ lin J) : z - w ∈ U := by
    have p : z - w ∈ P := ⟨a,Submodule.sub_mem _ (Submodule.subset_span hz) (Submodule.subset_span hw)⟩
    refine ⟨p,Submodule.subset_span (show t (z - w) ∈ light (P.map t) from
      ⟨Submodule.mem_map_of_mem p,?_⟩)⟩
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨j,rfl⟩ := hw
    have e : -pair j.succ 0 = pair 0 j.succ := by
      ext a
      simp only [Pi.neg_apply,ZMod.neg_eq_self_mod_two]
      exact congrFun (add_comm _ _) _
    rw [map_sub,sub_eq_add_neg,read,read,e,pair_chain]
    exact pair_bound _ _
  have le : B.Q ≤ U ⊔ lin (T \ J) := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases D.profile jt tv td vs hz with h|⟨w,hw,h⟩
    · exact (show U ≤ U ⊔ lin (T \ J) from le_sup_left) (first hz h)
    exact Submodule.mem_sup.mpr ⟨_,second hz (tv hw) h,_,Submodule.subset_span hw,sub_add_cancel _ _⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (le hx.2)
  have z := D.separate jt td (show b ∈ lin J by
    rw [eq_sub_of_add_eq' eq]
    exact Submodule.sub_mem _ hx.1 ha.1.1) hb
  rw [z,add_zero] at eq
  exact eq ▸ (show t a ∈ lin (light (P.map t)) from ha.2)

end Board

end GroupOptimization.GeneralDeltaIP.Astra.Host
