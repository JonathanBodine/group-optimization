import GeneralDeltaIP.AstraDisk.ErrorSites

/-! # Using a cut without changing any physical entries -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Cap Saturation Replication
open Subdivision Tracks Wall Perimeter PortCut PotentialTable TableRegion TableEdit
open scoped Classical

namespace Patch

variable {F H I V : Type} {r x y n t k h b a : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Tracks.Mark D)} {q : F → H} {z : F → H × Bool}
    {B C X : Set (Site r)} {o : Site r}

variable {p : I → F} {f d g : Chart I (F ⊕ Tracks.Mark D)}
    {L R : Set (F ⊕ Tracks.Mark D)}

lemma protect [Fintype I] [Fintype F]
    (id : Identity (Sum.inl ∘ p) f)
    (parts : Supports (LinearMap.range f) q)
    (cut : Isolates (LinearMap.range f) (owner D) X (owner D ⁻¹' B) k C L R)
    (eq : d = rectified (Sum.inl ∘ p) f L R) (small : loss f d ≤ k)
    (o : Site r) :
    ∃ T' z, Faithful T' ∧ EvenMarks T' ∧
      Change (LinearMap.range f) T' (insert (.inl o) (owner D ⁻¹' B)) (k+1) ∧
      distance (LinearMap.range f) T' ≤ k+1 ∧
      Keeps (LinearMap.range f) T' q z (.inl o) ∧
      Separates T' z (owner D) (X \ (C ∪ bad D q p f d X)) (owner D ⁻¹' B) (.inl o) := by
  obtain ⟨_,_,dis,cover,left,right,_⟩ := cut
  have live := (eraseEntries _ _ _ _ id dis).2
  rw [← eq] at live
  let clean := fun j ↦ ∀ i, q (p i) = j → ∀ e ∈ observed F (owner D ⁻¹' X),
    entry f i e = entry d i e
  let z : F → H × Bool := fun e ↦ (q e,decide (clean (q e) ∧ Sum.inl e ∈ L))
  obtain ⟨g,id',ev,cost,away,erase⟩ := correct (.inl o) (owner D ⁻¹' B) id small
  have phys (i e) (hit : entry g i (.inl e) ≠ 0) : z (p i) = z e := by
    have k : entry f i (.inl e) ≠ 0 := fun t ↦ hit ((away _ _ (by simp)).trans t)
    have same := physical_tag id parts i e k
    refine Prod.ext same ?_
    change decide (clean (q (p i)) ∧ Sum.inl (p i) ∈ L) = decide (clean (q e) ∧ Sum.inl e ∈ L)
    rw [same]
    by_cases w : clean (q e)
    · rw [w i same _ (.inl (Set.mem_range_self e))] at k
      obtain ⟨_,a,b⟩ := live i _ k
      rcases cover (show Sum.inl e ∈ physical F (Tracks.Mark D) from Set.mem_range_self e) with l|r
      · simp [l,show Sum.inl (p i) ∈ L from a l]
      simp [Set.disjoint_right.mp dis r,Set.disjoint_right.mp dis (show Sum.inl (p i) ∈ R from b r)]
    simp [w]
  have supp : Supports (LinearMap.range g) z :=
    (toParts (owner D) ∅ ∅ (fun _ _ ↦ True) ∅ p g z id'
      ⟨phys,fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩).1
  have prior (i v) (ne : v ≠ Sum.inl o) (hit : entry g i (.inr v) ≠ 0) :
      entry f i (.inr v) ≠ 0 := by
    by_cases y : owner D v ∈ B
    · exact (live _ _ (fun m ↦ hit ((erase _ v ne y).trans m))).1
    exact fun m ↦ hit ((away _ _ (by simpa using And.intro ne y)).trans m)
  refine ⟨_,z,full p g id',ev,⟨I,inferInstance,p,f,g,id,id',rfl,rfl,cost,away⟩,
    (spaceCost f g).trans cost,⟨supp,fun _ ↦ rfl,?_⟩,?_⟩
  · intro j v ne m
    obtain ⟨i,rfl,u⟩ := pivot_contact id' m
    exact contact id parts i (prior i v ne u)
  intro j v ne m
  obtain ⟨i,rfl,u⟩ := pivot_contact id' m
  constructor
  · rintro ⟨inside,n⟩
    have old := prior i v ne u
    have w : clean (q (p i)) := by
      intro j eq e he
      by_contra k
      have act : Active D (LinearMap.range f) q (q (p j)) (owner D v) :=
        eq.symm ▸ (show Active D (LinearMap.range f) q (q (p i)) (owner D v) from
          ⟨v,rfl,contact id parts i old⟩)
      exact n (.inr ⟨inside,j,act,e,he,k⟩)
    rw [w i rfl _ (.inr ⟨v,inside,rfl⟩)] at old
    exact decide_eq_true ⟨w,(live i _ old).2.1 (left ⟨v,⟨inside,fun h ↦ n (.inl h)⟩,rfl⟩)⟩
  intro y
  have a := (live i _ (fun k ↦ u ((erase _ v ne y).trans k))).2.2 (right ⟨v,y,rfl⟩)
  exact decide_eq_false (fun s ↦ Set.disjoint_right.mp dis a s.2)

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
