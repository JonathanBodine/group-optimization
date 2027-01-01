import GeneralDeltaChallenges.AstraDiskShrink
import GeneralDeltaIP.AstraDisk.Pitch

/-! # Agreement of sides outside a disk containing the replacement -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma Splits.same {D : Set Plane} (s : Splits (OnePoint.some '' D)ᶜ U V) :
    SameSide D x y ↔ (x ∈ U ∧ y ∈ U) ∨ (x ∈ V ∧ y ∈ V) := by
  constructor
  · rintro ⟨W,h,u,v⟩
    rcases s.classify h with rfl|rfl
    · exact .inl ⟨u,v⟩
    exact .inr ⟨u,v⟩
  rintro (⟨u,v⟩|⟨u,v⟩)
  · exact ⟨_,s.region,u,v⟩
  exact ⟨_,s.symm.region,u,v⟩

lemma localSides {D : Set Plane} (j : Jordan (OnePoint.some '' D))
    (h : IsOpen U) (hit : (U ∩ OnePoint.some '' D).Nonempty)
    (s : Splits (U \ OnePoint.some '' D) V W) (hx : x ∈ U) (hy : y ∈ U) :
    SameSide D x y ↔ (x ∈ V ∧ y ∈ V) ∨ (x ∈ W ∧ y ∈ W) := by
  have inc : V ∪ W ⊆ (OnePoint.some '' D)ᶜ := fun _ m ↦ (s.cover.le m).2
  obtain ⟨z,hz,m⟩ := hit
  have meets : ∀ R, Region (OnePoint.some '' D)ᶜ R → (R ∩ (V ∪ W)).Nonempty := by
    intro R r
    have cl : z ∈ closure R := (j.closure r).ge (.inr m)
    obtain ⟨p,hu,hr⟩ := _root_.mem_closure_iff.mp cl _ h hz
    exact ⟨p,hr,s.cover.ge ⟨hu,r.2.1 hr⟩⟩
  obtain ⟨P,Q,k⟩ := j.partition
  obtain ⟨p,hp,v⟩ := meets P k.region
  obtain ⟨q,hq,w⟩ := meets Q k.symm.region
  have pair : ∃ P Q, Splits (OnePoint.some '' D)ᶜ P Q ∧ V ⊆ P ∧ W ⊆ Q := by
    rcases k.determine s.region.1.2 (subset_union_left.trans inc) with l|l <;>
      rcases k.determine s.symm.region.1.2 (subset_union_right.trans inc) with r|r
    · exact (Set.disjoint_left.mp k.apart (union_subset l r w) hq).elim
    · exact ⟨_,_,k,l,r⟩
    · exact ⟨_,_,k.symm,l,r⟩
    exact (Set.disjoint_left.mp k.apart hp (union_subset l r v)).elim
  obtain ⟨L,R,t,l,r⟩ := pair
  have loc : ∀ p ∈ U, (p ∈ L ↔ p ∈ V) ∧ (p ∈ R ↔ p ∈ W) := by
    intro p m
    exact ⟨⟨fun n ↦ (s.cover.ge ⟨m,t.region.2.1 n⟩).resolve_right
        (fun a ↦ Set.disjoint_left.mp t.apart n (r a)),fun n ↦ l n⟩,
      ⟨fun n ↦ (s.cover.ge ⟨m,t.symm.region.2.1 n⟩).resolve_left
        (fun a ↦ Set.disjoint_left.mp t.apart (l a) n),fun n ↦ r n⟩⟩
  rw [t.same,(loc x hx).1,(loc x hx).2,(loc y hy).1,(loc y hy).2]

lemma exteriorSides {D E : Set Plane} {a' b' : Sphere} (p : PDomain U) (hx : x ∈ frontier U)
    (hy : y ∈ frontier U) (a : Arc x y A) (sub : A \ {x,y} ⊆ (closure U)ᶜ)
    (d : Jordan (OnePoint.some '' D)) (e : Jordan (OnePoint.some '' E))
    (old : (closure U)ᶜ ∩ OnePoint.some '' D = A \ {x,y})
    (new : (closure U)ᶜ ∩ OnePoint.some '' E = A \ {x,y}) (ha : a' ∉ closure U)
    (hb : b' ∉ closure U) : SameSide D a' b' ↔ SameSide E a' b' := by
  obtain ⟨B,C,b,c,un,hit⟩ := p.2.1.twoArcs hx hy a.ne
  have side : Region (B ∪ C)ᶜ (closure U)ᶜ := by rw [un]; exact p.outside.symm.region
  obtain ⟨V,W,s,_⟩ := crosscuts a.ne a b c hit side sub
  have same : ∀ T : Set Plane, Jordan (OnePoint.some '' T) →
      (closure U)ᶜ ∩ OnePoint.some '' T = A \ {x,y} →
      (SameSide T a' b' ↔ (a' ∈ V ∧ b' ∈ V) ∨ (a' ∈ W ∧ b' ∈ W)) := by
    intro T j eq
    have diff : (closure U)ᶜ \ OnePoint.some '' T = (closure U)ᶜ \ A := by
      ext z
      have hz := Set.ext_iff.mp eq z
      have ends : ({x,y} : Set Sphere) ⊆ closure U := insert_subset
        (frontier_subset_closure hx) (singleton_subset_iff.mpr (frontier_subset_closure hy))
      simp only [mem_sdiff,mem_inter_iff,mem_compl_iff] at hz ⊢
      grind
    exact localSides j isClosed_closure.isOpen_compl (a.middle.mono eq.ge)
      (by rw [diff]; exact s) ha hb
  exact (same D d old).trans (same E e new).symm

end GroupOptimization.GeneralDeltaIP.Astra.Disk
