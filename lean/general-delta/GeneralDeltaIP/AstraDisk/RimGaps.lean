import GeneralDeltaIP.AstraDisk.StarDisk

/-! # A polygonal circle realizes a clique on at most three marks -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma avoidThird {I : Type} [Fintype I] (le : Fintype.card I ≤ 3)
    (f : I → Plane) (meet : A ∩ B ⊆ {x,y}) (ax : x ∈ range f) (ay : y ∈ range f) (ne : x ≠ y) :
    A ∩ range f ⊆ {x,y} ∨ B ∩ range f ⊆ {x,y} := by
  by_contra! bad
  obtain ⟨p,⟨pa,pf⟩,pno⟩ := Set.not_subset.mp bad.1
  obtain ⟨q,⟨qb,qf⟩,qno⟩ := Set.not_subset.mp bad.2
  have pq : p ≠ q := fun e ↦ pno (meet ⟨pa,e.symm ▸ qb⟩)
  have sub : ({p,q,x,y} : Set Plane) ⊆ range f := by
    exact insert_subset pf (insert_subset qf (insert_subset ax (singleton_subset_iff.mpr ay)))
  have bound : (range f).ncard ≤ 3 := by
    rw [← image_univ]; exact (ncard_image_le (s := (univ : Set I)) (f := f) finite_univ).trans (by simpa using le)
  have m := (ncard_le_ncard sub (finite_range f)).trans
    bound
  have count : ({p,q,x,y} : Set Plane).ncard = 4 := by
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at pno qno
    simp [Set.ncard_insert_of_notMem,pq,pno,qno,ne]
  omega

lemma rimArc {I : Type} [Fintype I] (le : Fintype.card I ≤ 3)
    (h : PDomain U) (f : I → Plane) (eq : lip U ∩ A = range f)
    (fx : x ∈ range f) (fy : y ∈ range f) (ne : x ≠ y) :
    ∃ B ⊆ lip U, PolySet B ∧ Arm x y B ∧ B ∩ A = {x,y} := by
  have j : Jordan (OnePoint.some '' lip U) := by rw [h.front]; exact h.2.1
  obtain ⟨S,T,s,t,cover,hit⟩ := j.twoArcs ⟨_,(eq.ge fx).1,rfl⟩ ⟨_,(eq.ge fy).1,rfl⟩
    (OnePoint.coe_injective.ne ne)
  obtain ⟨B,rfl⟩ := sub_plane (subset_union_left.trans cover.le)
  obtain ⟨C,rfl⟩ := sub_plane (subset_union_right.trans cover.le)
  have un : B ∪ C = lip U :=
    OnePoint.coe_injective.image_injective (by rw [image_union,cover])
  have meet : B ∩ C = {x,y} :=
    OnePoint.coe_injective.image_injective (by rw [image_inter OnePoint.coe_injective,hit,image_pair])
  have cases := avoidThird le f meet.le fx fy ne
  have extract : ∀ D E, D ∪ E = lip U → D ∩ E = {x,y} →
      Arm x y D → Arm x y E → D ∩ range f ⊆ {x,y} →
      D ⊆ lip U ∧ PolySet D ∧ Arm x y D ∧ D ∩ A = {x,y} := by
    intro D E u m a b off
    have sub : D ⊆ lip U := subset_union_left.trans u.le
    have poly : PTrace (OnePoint.some '' D ∪ OnePoint.some '' E) := by
      rw [← image_union,u,h.front]; exact h.1
    have p : PolySet D := poly.clip a.closed b.closed (by
      rw [← image_inter OnePoint.coe_injective,m,image_pair]; simp)
    exact ⟨sub,p,a,Subset.antisymm (fun _ v ↦ off ⟨v.1,eq.le ⟨sub v.1,v.2⟩⟩)
      (insert_subset ⟨Arm.left a,(eq.ge fx).2⟩
        (singleton_subset_iff.mpr ⟨Arm.right a,(eq.ge fy).2⟩))⟩
  rcases cases with a|b
  · exact ⟨B,extract _ _ un meet s t a⟩
  exact ⟨C,extract _ _ ((union_comm ..).trans un) ((inter_comm ..).trans meet) t s b⟩

lemma gapApart {u v : Plane} (h : PDomain U) (b : B ⊆ lip U) (c : C ⊆ lip U)
    (a : Arm x y B) (a' : Arm u v C)
    (m : B ∩ A = {x,y}) (n : C ∩ A = {u,v})
    (ne : ({x,y} : Set Plane) ≠ {u,v}) : B ∩ C ⊆ A := by
  let X := OnePoint.some '' A
  have gap : Gap X (frontier U) (OnePoint.some '' C) := by
    refine ⟨image_subset_iff.mpr c,_,⟨u,(n.ge (.inl rfl)).2,rfl⟩,_,
      ⟨v,(n.ge (.inr rfl)).2,rfl⟩,a',?_⟩
    unfold X
    rw [← image_inter OnePoint.coe_injective,n,image_pair]
  obtain ⟨t,un,hit⟩ := h.2.1.arcComplement a (image_subset_iff.mpr b)
  rw [← un] at gap
  have sub : (OnePoint.some '' B) ∩ closure (frontier U \ OnePoint.some '' B) ⊆ X := by
    rw [hit,← image_pair,← m]
    exact image_mono inter_subset_right
  rcases gap.split a.closed t.closed sub with k|k
  · have l : C ⊆ B := fun z hz ↦ OnePoint.coe_injective.mem_set_image.mp (k.1 ⟨_,hz,rfl⟩)
    have inc := n.ge.trans ((inter_subset_inter_left _ l).trans m.le)
    have neq := Arm.ne a'
    have u' := inc (show u ∈ ({u,v} : Set Plane) from by simp)
    have v' := inc (show v ∈ ({u,v} : Set Plane) from by simp)
    simp only [mem_insert_iff,mem_singleton_iff] at u' v'
    grind [pair_comm]
  exact fun z hz ↦ OnePoint.coe_injective.mem_set_image.mp (sub ⟨⟨_,hz.1,rfl⟩,k.1 ⟨_,hz.2,rfl⟩⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
