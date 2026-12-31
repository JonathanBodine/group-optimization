import GeneralDeltaChallenges.RegularPiece
import GeneralDeltaIP.RegularShore.Results

/-! # Joining disjoint regular pieces -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary Block.Replacement Module
open scoped Classical

variable {n : ℕ} {U V W : Space n} {S T : Finset (Fin n)}

private theorem upper_le (U V : Space n) (S : Finset (Fin n)) :
    codimSum (upper U S) (upper V S) ≤ codimSum U V := by
  have h := shoreCost U V Sᶜ
  rw [compl_compl] at h
  exact (Nat.le_add_left _ _).trans h

private theorem upper_fixed (h : onSet V S) : upper V S = V := by
  have fix (x) (hx : x ∈ V) : PathCube.keep S x = x := by
    funext i
    by_cases hi : i ∈ S
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (h x hx i hi).symm
  ext x
  rw [mem_upper]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [fix y hy]
  exact fun hx ↦ ⟨x,hx,(fix x hx).symm⟩

theorem sectionPiece : SectionPiece := by
  intro n h U V S reg approx
  refine ⟨((shores V S).2.2.2.2.2 reg).1,(shores V S).1,?_⟩
  have fixed := upper_fixed (shores U S).2.1
  apply le_trans _ (show codimSum (lower U S) V ≤ h + order U S from ?_)
  · simpa only [fixed] using upper_le (lower U S) V S
  rcases approx with hi | lo
  · have triangle := codimSum_triangle (lower U S) (upper U S) V
    rw [(shores U S).2.2.2.2.1] at triangle
    omega
  exact lo.trans (Nat.le_add_right _ _)

private theorem sumCost {A B : Space n} (d : Disjoint S T)
    (ha : onSet A S) (hb : onSet B T) (hv : onSet V S) (hw : onSet W T) :
    codimSum (A ⊔ B) (V ⊔ W) ≤ codimSum A V + codimSum B W := by
  have ds : Disjoint (↑S : Set (Fin n)) (↑T : Set (Fin n)) := Finset.disjoint_coe.mpr d
  rw [On.cut ha hb ds,On.cut hv hw ds,codimSum_cutSum]
  apply Nat.add_le_add
  · have h := codimSum_section_project_le A V (↑S : Set (Fin n))ᶜ
    rw [compl_compl] at h
    exact (Nat.le_add_left _ _).trans h
  exact (Nat.le_add_left _ _).trans (codimSum_section_project_le B W (↑S))

private theorem sub_lower (U : Space n) (h : S ⊆ T) : lower U S ≤ lower U T := by
  intro x hx
  obtain ⟨mem,zero⟩ := mem_lower.mp hx
  exact mem_lower.mpr ⟨mem,fun i hi ↦ zero i (fun hs ↦ hi (h hs))⟩

/-- Projection of the section on the union to the first shore has kernel
contained in the second section. Thus only the first cut order is charged. -/
private theorem sectionGap (U : Space n) (d : Disjoint S T) :
    codimSum (lower U (S ∪ T)) (lower U S ⊔ lower U T) ≤ order U S := by
  let L := lower U (S ∪ T)
  let f := restrictCoords (ZMod 2) (↑S : Set (Fin n))
  have ker : L ⊓ LinearMap.ker f ≤ lower U T := by
    intro x hx
    obtain ⟨mem,zero⟩ := mem_lower.mp hx.1
    refine mem_lower.mpr ⟨mem,?_⟩
    intro i hi
    by_cases hs : i ∈ S
    · exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hs⟩
    exact zero i (by simp [hi,hs])
  have inc : lower U S ⊔ lower U T ≤ L :=
    sup_le (sub_lower U Finset.subset_union_left) (sub_lower U Finset.subset_union_right)
  have ds : Disjoint (↑S : Set (Fin n)) (↑T : Set (Fin n)) := Finset.disjoint_coe.mpr d
  have sum := On.rank (P := lower U S) (Q := lower U T)
    (shores U S).2.1 (shores U T).2.1 ds
  have proj : L.map f ≤ project U (↑S) := project_mono (shores U (S ∪ T)).2.2.1 _
  have cost : order U S + finrank (ZMod 2) (lower U S) = finrank (ZMod 2) (project U (↑S)) := by
    unfold lower order
    rw [finrank_cutSum,finrank_bot,add_zero,cutOrder_add_finrank_sectionSpace]
  rw [codimSum_comm,codimSum_of_le inc,sum]
  have := finrank_map_add_finrank_inf_ker L f
  have := Submodule.finrank_mono proj
  have := Submodule.finrank_mono ker
  omega

theorem unionPiece : UnionPiece := by
  intro n a b U V W S T d left right
  obtain ⟨rv,hv,cv⟩ := left
  obtain ⟨rw,hw,cw⟩ := right
  have ds : Disjoint (↑S : Set (Fin n)) (↑T : Set (Fin n)) := Finset.disjoint_coe.mpr d
  have vs : On V (↑S : Set (Fin n)) := hv
  have wt : On W (↑T : Set (Fin n)) := hw
  refine ⟨vs.regular wt ds rv rw,?_,?_⟩
  · have h := vs.sup wt
    rw [← Finset.coe_union] at h
    exact h
  have together := sumCost d (shores U S).2.1 (shores U T).2.1 hv hw
  have gap := sectionGap U d
  apply (codimSum_triangle _ (lower U S ⊔ lower U T) _).trans
  omega

theorem bothSides : BothSides := by
  intro n a b U V W S left right
  obtain ⟨reg,_,cost⟩ := unionPiece disjoint_compl_right left right
  have eq : lower U Finset.univ = U := by
    ext x
    simp [mem_lower]
  rw [show S ∪ Sᶜ = Finset.univ by ext i; simp,eq] at cost
  exact ⟨reg,cost⟩

theorem split_ok : Split := by
  intro n a b c U V W X S Y sub left right other
  have joined := unionPiece Finset.disjoint_sdiff left right
  rw [Finset.union_sdiff_of_subset sub] at joined
  obtain ⟨reg,cost⟩ := bothSides joined other
  exact ⟨reg,by omega⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
