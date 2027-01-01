import GeneralDeltaIP.AstraDisk.Seam

/-! # Combining disk decompositions along one or two spokes -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma Fan.stitch (h : Fan X A c U Y G) (g : Fan X B c V Y G)
    (s : Seam X A B U V W Y) : Fan X (A ∪ B) c W Y G := by
  have split : ∀ D, Gap X (A ∪ B) D → Gap X A D ∨ Gap X B D :=
    fun _ gap ↦ gap.split s.closed s.closed' s.joint
  have dis : Disjoint U V := s.avoid.mono_right subset_closure
  refine ⟨(union_subset_union h.rim g.rim).trans s.cover.le,?_,?_,?_,?_,?_,?_⟩
  · rintro x ⟨hx|hx,mem⟩
    · exact h.extend g s ⟨hx,mem⟩
    rw [union_comm A]
    exact g.extend h s.swap ⟨hx,mem⟩
  · rintro x ⟨hx|hx,mx⟩ y ⟨hy|hy,my⟩ ne
    · exact h.meet x ⟨hx,mx⟩ y ⟨hy,my⟩ ne
    · exact h.across g s ⟨hx,mx⟩ ⟨hy,my⟩ ne
    · rw [inter_comm]
      exact h.across g s ⟨hy,my⟩ ⟨hx,mx⟩ ne.symm
    exact g.meet x ⟨hx,mx⟩ y ⟨hy,my⟩ ne
  · intro D gap
    rcases split D gap with a|b
    · obtain ⟨p,j,d,sub⟩ := h.disk D a
      exact ⟨p,j,d,sub.trans (subset_union_left.trans s.sub)⟩
    obtain ⟨p,j,d,sub⟩ := g.disk D b
    exact ⟨p,j,d,sub.trans (subset_union_right.trans s.sub)⟩
  · intro D gap x hx
    rcases split D gap with a|b
    · exact h.miss g s a hx
    rw [union_comm] at hx
    exact g.miss h s.swap b hx
  · intro D E gd ge ne
    rcases split D gd with a|b <;> rcases split E ge with e|e
    · exact h.apart D E a e ne
    · exact dis.mono (h.disk D a).2.2.2 (g.disk E e).2.2.2
    · exact dis.symm.mono (g.disk D b).2.2.2 (h.disk E e).2.2.2
    exact g.apart D E b e ne
  rw [← s.cover,h.cover,g.cover]
  ext z
  simp only [mem_union,mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro (⟨D,d,m⟩|⟨D,d,m⟩)
    · exact ⟨_,d.mono subset_union_left,m⟩
    exact ⟨_,d.mono subset_union_right,m⟩
  rintro ⟨D,d,m⟩
  exact (split D d).imp (fun a ↦ ⟨D,a,m⟩) (fun b ↦ ⟨D,b,m⟩)

lemma Fan.merge (h : Fan X A c U Y G) (g : Fan X B c V F H)
    (s : Seam X A B U V W Y) (agree : ∀ z ∈ A ∩ B, Y z = F z) :
    ∃ Z K, Fan X (A ∪ B) c W Z K ∧
      (∀ z ∈ A ∩ X, Z z = Y z) ∧ (∀ z ∈ B ∩ X, Z z = F z) := by
  let Z := fun z ↦ if z ∈ A then Y z else F z
  let K := fun D ↦ if D ⊆ A then G D else H D
  have za : ∀ z ∈ A ∩ X, Z z = Y z := fun _ hz ↦ ite_eq_left hz.1
  have zb : ∀ z ∈ B ∩ X, Z z = F z := by
    intro z hz
    by_cases ha : z ∈ A
    · exact (za z ⟨ha,hz.2⟩).trans (agree z ⟨ha,hz.1⟩)
    exact ite_eq_right ha
  have ka : ∀ D, Gap X A D → K D = G D := fun _ d ↦ ite_eq_left d.1
  have kb : ∀ D, Gap X B D → K D = H D := by
    intro D d
    obtain ⟨z,hz,no⟩ := d.mid
    exact ite_eq_right (fun sub ↦ no (s.joint ⟨sub hz,d.1 hz⟩))
  refine ⟨Z,K,(h.replace za ka).stitch (g.replace zb kb) ?_,za,zb⟩
  refine ⟨s.closed,s.closed',s.joint,s.sub,s.avoid,s.avoid',s.cover,?_⟩
  rw [show (⋃ p ∈ A ∩ B, Z p) = ⋃ p ∈ A ∩ B, Y p from iUnion₂_congr
    (fun p hp ↦ za p ⟨hp.1,s.joint hp⟩)]
  exact s.shared

end GroupOptimization.GeneralDeltaIP.Astra.Disk
