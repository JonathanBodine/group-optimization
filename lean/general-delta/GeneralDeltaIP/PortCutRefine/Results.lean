import GeneralDeltaChallenges.PortCutRefine
import GeneralDeltaIP.PortCutErase.Results
import GeneralDeltaIP.TableParts.Results
import GeneralDeltaIP.TableParity.Results
import GeneralDeltaIP.TableRestore.Results

/-! # Refining the physical tags while preserving old contacts -/

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Relations TableEdit TableRegion PotentialTable
open scoped Classical

variable {F V I H : Type} {p : I → F} {f : Chart I (F ⊕ V)} {q : F → H}

/-- Keeping a pivot's tag preserves all pivot entries of that row, hence
its entire physical part. -/
private theorem physical_tag (ident : Identity (Sum.inl ∘ p) f)
    (parts : Supports (LinearMap.range f) q) (i : I) (e : F)
    (hit : entry f i (.inl e) ≠ 0) : q (p i) = q e := by
  obtain ⟨_,⟨y,rfl⟩,eq⟩ := parts (q (p i)) (entry f i) (LinearMap.mem_range_self f _)
  have same : y = Pi.single i 1 := by
    funext j
    rw [← ident y j]
    refine (congrFun eq (p j)).trans ?_
    by_cases mem : p j ∈ q ⁻¹' {q (p i)}
    · rw [Set.indicator_of_mem mem]
      exact ident _ j
    have ne : j ≠ i := by rintro rfl; exact mem rfl
    rw [Set.indicator_of_notMem mem,Pi.single_eq_of_ne ne]
  subst y
  by_contra ne
  exact hit ((congrFun eq e).trans (Set.indicator_of_notMem
    (show e ∉ q ⁻¹' {q (p i)} from Ne.symm ne) _))

private theorem pivot_contact [Fintype I] {h : H} {v : V}
    (ident : Identity (Sum.inl ∘ p) f) (hit : meets (LinearMap.range f) q h v) :
    ∃ i, q (p i) = h ∧ entry f i (.inr v) ≠ 0 := by
  obtain ⟨_,⟨x,rfl⟩,off,live⟩ := hit
  have units : (∑ i, x i • (Pi.single i 1 : Bits I)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  by_contra! miss
  apply live
  rw [← units,map_sum,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [map_smul,Pi.smul_apply]
  by_cases eq : q (p i) = h
  · exact (congrArg (x i • ·) (miss i eq)).trans (smul_zero _)
  have zero : x i = 0 := (ident x i).symm.trans (off _ eq)
  rw [zero,zero_smul]

theorem refineCut : Refine := by
  intro F V W H I _ _ _ own X Y k o q p f B L R ident parts cut
  obtain ⟨_,_,dis,cover,left,right,budget⟩ := cut
  let d := rectified (Sum.inl ∘ p) f L R
  let t : F → H × Bool := fun e ↦ (q e,decide (Sum.inl e ∈ L))
  have cost : loss f d ≤ k :=
    eraseCost _ _ L R k ident (by rintro _ ⟨i,rfl⟩; exact cover ⟨p i,rfl⟩) budget
  obtain ⟨idD,entries⟩ := eraseEntries _ _ L R ident dis
  obtain ⟨g,idG,even,one,away⟩ := parityFix o p d idD
  have agree (i e) (ne : e ≠ Sum.inr o) (live : entry g i e ≠ 0) :=
    entries i e (fun zero ↦ live ((away _ e ne).trans zero))
  have physTag (i e) (live : entry g i (.inl e) ≠ 0) : t (p i) = t e := by
    obtain ⟨old,inL,inR⟩ := agree i _ Sum.inl_ne_inr live
    refine Prod.ext (physical_tag ident parts i e old) ?_
    change decide (Sum.inl (p i) ∈ L) = decide (Sum.inl e ∈ L)
    rcases cover (show Sum.inl e ∈ physical F V from ⟨e,rfl⟩) with l | r
    · exact (decide_eq_true (inL l)).trans (decide_eq_true l).symm
    exact (decide_eq_false (Set.disjoint_right.mp dis (inR r))).trans
      (decide_eq_false (Set.disjoint_right.mp dis r)).symm
  have supports : Supports (LinearMap.range g) t :=
    (toParts own ∅ ∅ (fun _ _ ↦ True) ∅ p g t idG
      ⟨physTag,fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩).1
  refine ⟨g,t,idG,even,(loss_triangle f d g).trans (Nat.add_le_add cost one),
    ⟨supports,fun _ ↦ rfl,?_⟩,?_⟩
  · intro j v ne touch
    obtain ⟨i,rfl,live⟩ := pivot_contact idG touch
    have old := (agree i _ (fun eq ↦ ne (Sum.inr.inj eq)) live).1
    refine ⟨entry f i,LinearMap.mem_range_self f _,?_,old⟩
    intro e diff
    exact by_contra fun nz ↦ diff (physical_tag ident parts i e nz).symm
  intro j v ne touch
  obtain ⟨i,rfl,live⟩ := pivot_contact idG touch
  obtain ⟨_,inL,inR⟩ := agree i _ (fun eq ↦ ne (Sum.inr.inj eq)) live
  exact ⟨fun hv ↦ decide_eq_true (inL (left ⟨v,hv,rfl⟩)),fun hv ↦
    decide_eq_false (Set.disjoint_right.mp dis (inR (right ⟨v,hv,rfl⟩)))⟩

end GroupOptimization.GeneralDeltaIP.PortCut
