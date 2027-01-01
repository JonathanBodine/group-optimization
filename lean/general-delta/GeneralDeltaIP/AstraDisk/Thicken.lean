import GeneralDeltaIP.AstraDisk.GrowPath

/-! # Thickening all disjoint paths with the prescribed boundary contacts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma rootOnLip (h : PDomain U) (a : Arm x y B) (hit : B ∩ shade U = {x}) : x ∈ lip U := by
  rw [h.lip]
  refine ⟨(hit.ge rfl).2,?_⟩
  intro m
  have cl : (x : Sphere) ∈ closure ((OnePoint.some '' B) \ {(x : Sphere),(y : Sphere)}) := by
    rw [a.remove.2]
    exact Arc.left a
  obtain ⟨_,hu,⟨p,hp,rfl⟩,off⟩ := _root_.mem_closure_iff.mp cl _ h.openSide m
  have eq : p = x := hit.le ⟨hp,subset_closure hu⟩
  exact off (.inl (congrArg OnePoint.some eq))

lemma growAll {I : Type} (s : Set I) (fin : s.Finite) (P : I → Set Plane) (a b : I → Plane)
    (poly : PolySet A) (h : PDomain U) (old : shade U ∩ A ⊆ lip U)
    (paths : ∀ i ∈ s, PolySet (P i) ∧ Arm (a i) (b i) (P i) ∧
      P i ∩ shade U = {a i} ∧ P i ∩ A = {b i})
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j))
    (openN : IsOpen V) (sub : closure U ⊆ V) (cover : ∀ i ∈ s, OnePoint.some '' P i ⊆ V) :
    ∃ T, PDomain T ∧ closure U ⊆ closure T ∧ (∀ i ∈ s, P i ⊆ shade T) ∧
      closure T ⊆ V ∧ shade T ∩ A = (shade U ∩ A) ∪ b '' s ∧ shade T ∩ A ⊆ lip T := by
  induction s,fin using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨U,h,Subset.rfl,by simp,sub,by simp,old⟩
  | @insert i s fresh fin ih =>
    have mi : i ∈ insert i s := mem_insert _ _
    obtain ⟨p,arc,hit,avoid⟩ := paths i mi
    obtain ⟨C,chain⟩ := Arm.asChain arc p
    let B := ⋃ j ∈ s, P j
    have obs : PolySet B := PolySet.biUnion fin fun j hj ↦ (paths j (mem_insert_of_mem _ hj)).1
    have clear : Disjoint (P i) B := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp hz'
      exact Set.disjoint_left.mp (dis i mi j (mem_insert_of_mem _ hj)
        (fun e ↦ fresh (e.symm ▸ hj))) hz mem
    have last : P i ∩ (A ∪ B) ⊆ {b i} := by
      rw [inter_union_distrib_left,avoid,Set.disjoint_iff_inter_eq_empty.mp clear,union_empty]
    obtain ⟨W,k⟩ := growPath h (finitePart_open openN) chain (PolySet.union poly obs)
      (rootOnLip h arc hit) hit.le last (image_subset_iff.mp (cover i mi))
    have nb : closure W ⊆ V := k.nbhd.trans (union_subset sub (image_preimage_subset _ _))
    have same : shade W ∩ A = shade U ∩ A ∪ {b i} := by
      refine Subset.antisymm ?_ (union_subset
        (inter_subset_inter_left _ (preimage_mono k.previous))
        (singleton_subset_iff.mpr ⟨lip_sub k.last,(avoid.ge rfl).2⟩))
      rintro z ⟨hw,ha⟩
      rcases k.limit ⟨hw,.inl ha⟩ with m|e
      · exact .inl ⟨m.1,ha⟩
      exact .inr e
    have kept : shade W ∩ A ⊆ lip W := by
      rw [same]
      exact union_subset (fun _ m ↦ k.preserve ⟨old m,.inl m.2⟩) (singleton_subset_iff.mpr k.last)
    have rest : ∀ j ∈ s, P j ∩ shade W = {a j} := by
      intro j hj
      have eq := (paths j (mem_insert_of_mem _ hj)).2.2.1
      refine Subset.antisymm ?_ (eq.ge.trans (inter_subset_inter_right _ (preimage_mono k.previous)))
      rintro z ⟨hz,hw⟩
      have bz : z ∈ B := mem_iUnion₂.mpr ⟨j,hj,hz⟩
      rcases k.limit ⟨hw,.inr bz⟩ with m|e
      · exact eq.le ⟨hz,m.1⟩
      exact (Set.disjoint_left.mp clear (avoid.ge e).1 bz).elim
    obtain ⟨T,t,prev,all,inc,eq,bd⟩ := ih k.disk kept
      (fun j hj ↦ by
        obtain ⟨p,q,_,z⟩ := paths j (mem_insert_of_mem _ hj)
        exact ⟨p,q,rest j hj,z⟩)
      (fun j hj l hl ↦ dis j (mem_insert_of_mem _ hj) l (mem_insert_of_mem _ hl)) nb
      (fun j hj ↦ cover j (mem_insert_of_mem _ hj))
    refine ⟨T,t,k.previous.trans prev,forall_mem_insert.mpr
      ⟨k.path.trans (preimage_mono prev),all⟩,inc,?_,bd⟩
    rw [eq,same,image_insert_eq,union_assoc,singleton_union]

theorem thickenPaths : ThickenPaths := by
  intro U h A poly old I _ P x y path dis N ho sub inc
  obtain ⟨T,t,prev,all,w,eq,hit⟩ := growAll univ finite_univ P x y poly h old
    (fun i _ ↦ path i) (fun i _ j _ ↦ dis i j) ho sub (fun i _ ↦ inc i)
  exact ⟨T,t,prev,fun i ↦ all i trivial,w,by rwa [image_univ] at eq,hit⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
