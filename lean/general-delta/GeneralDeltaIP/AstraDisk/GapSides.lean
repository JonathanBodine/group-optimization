import GeneralDeltaIP.AstraDisk.Wheels

/-! # Sectors of a polygonal fan as subsets of faces -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V I B : Type} {n m k : ℕ} {a b : E → V}
    {v : V → Plane} {p : I → V} {t : I → B} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {A : Set Plane}
    {U W C : Set Sphere} {x : Fin (n+1) → Plane}
    {w : Plane} {Y : Fin (n+1) → Set Plane} {G : Set Sphere → Set Sphere}
    {F : Sphere → Set Sphere} {X : Set Sphere}
    {S : Fin (n+1) → Set Sphere} {L R : Fin (n+1) → Set Plane}

structure Gaps (U : Set Sphere) (x : Fin (n+1) → Plane) (w : Plane)
    (Y : Fin (n+1) → Set Plane) (S : Fin (n+1) → Set Sphere) : Prop where
  wheel : Wheel U x w Y
  openSet : ∀ i, IsOpen (S i)
  conn : ∀ i, IsConnected (S i)
  sub : ∀ i, S i ⊆ U
  avoid : ∀ i j, Disjoint (finitePart (S i)) (Y j)
  cover : U ⊆ ⋃ i, closure (S i)
  rule : ∀ i z, z ∈ finitePart U → ((z : Sphere) ∈ closure (S i) ↔
    z ∈ finitePart (S i) ∨ z ∈ Y i ∨ z ∈ Y (finRotate _ i))

lemma Wheel.gaps (h : Wheel U x w Y) (hn : 0 < n) : ∃ S, Gaps U x w Y S := by
  obtain ⟨K,k,all⟩ := h.contacts.order hn
  obtain ⟨F,G,d,e⟩ := h.sectors hn
  have g (i) : Gap (range (rimPoint x)) (frontier U) (K i) :=
    ⟨(k i).1,_,mem_range_self i,_,mem_range_self _,(k i).2⟩
  have cl (i) := (d.disk _ (g i)).2
  refine ⟨G ∘ K,h,fun i ↦ (cl i).1.isOpen (cl i).2.1.1,fun i ↦ (cl i).2.1.1.1,
    fun i ↦ (cl i).2.2,?_,?_,?_⟩
  · intro i j
    exact disjoint_left.mpr fun _ m l ↦ disjoint_left.mp
      (d.avoid _ (g i) _ ⟨h.contacts.onRim j,mem_range_self j⟩) m ((e j).le ⟨_,l,rfl⟩)
  · intro z hz
    have m : z ∈ closure U := subset_closure hz
    rw [d.cover] at m
    obtain ⟨D,hD,hz⟩ := mem_iUnion₂.mp m
    obtain ⟨i,rfl⟩ := all D hD
    exact mem_iUnion.mpr ⟨i,hz⟩
  intro i z hz
  simp only [comp_apply,(cl i).1.closure (cl i).2.1.1]
  have iff (j) : (z : Sphere) ∈ F (rimPoint x j) ↔ z ∈ Y j := by
    rw [← e j,OnePoint.coe_injective.mem_set_image]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro (p|p)
    · exact (h.contacts.side.2.1 hz ((k i).1 p)).elim
    obtain ⟨j,q,m⟩ := mem_iUnion₂.mp p
    rcases (k i).2.2 q with eq|eq
    · exact Or.inl ((iff i).mp ((show j = _ from eq) ▸ m))
    exact Or.inr ((iff _).mp ((show j = _ from eq) ▸ m))
  rintro (p|p)
  · exact Or.inr (mem_iUnion₂.mpr ⟨_,⟨(k i).2.1.left,mem_range_self _⟩,(iff i).mpr p⟩)
  exact Or.inr (mem_iUnion₂.mpr ⟨_,⟨(k i).2.1.right,mem_range_self _⟩,(iff _).mpr p⟩)

lemma Gaps.faces (h : Gaps U x w Y S)
    (meet : ∀ z ∈ finitePart U, z ∈ A ↔ ∃ i, z ∈ Y i) :
    ∃ q : Fin (n+1) → Set Plane, ∀ i, (∃ z ∈ Aᶜ, q i = faceAt A z) ∧
      finitePart (S i) ⊆ q i ∧ ∃ z ∈ finitePart U, z ∈ q i := by
  have ex (i) : (finitePart (S i)).Nonempty := by
    obtain ⟨z,hz⟩ := (h.conn i).1
    obtain ⟨_,m,x,rfl⟩ := _root_.mem_closure_iff.mp (OnePoint.denseRange_coe z) _ (h.openSet i) hz
    exact ⟨x,m⟩
  choose p m using ex
  have sub (i) : finitePart (S i) ⊆ Aᶜ := by
    intro z hz a
    obtain ⟨j,p⟩ := (meet z (h.sub i hz)).mp a
    exact disjoint_left.mp (h.avoid i j) hz p
  exact ⟨fun i ↦ faceAt A (p i),fun i ↦ ⟨⟨_,sub i (m i),rfl⟩,
    (finitePart_connected (h.openSet i) (h.conn i).2).subset_connectedComponentIn (m i) (sub i),
    _,h.sub i (m i),mem_connectedComponentIn (sub i (m i))⟩⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
