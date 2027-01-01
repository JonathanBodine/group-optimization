import GeneralDeltaIP.AstraDisk.PivotTags
import GeneralDeltaIP.AstraDisk.Trial

/-! # Few active sites are associated with changed physical or local entries -/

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

def observed {V : Type} (F : Type) (X : Set V) := physical F V ∪ Sum.inr '' X

def bad (D : Link r → ℕ) (q : F → H) (p : I → F) (f d : Chart I (F ⊕ Tracks.Mark D))
    (X : Set (Site r)) :=
  {P ∈ X | ∃ i, Active D (LinearMap.range f) q (q (p i)) P ∧
    ∃ e ∈ observed F (owner D ⁻¹' X), entry f i e ≠ entry d i e}

def count (a k : ℕ) := 2^k * Fintype.card (Shade (2*a))

lemma errorSites [Fintype I] [Fintype F] (id : Identity (Sum.inl ∘ p) f)
    (locality : Local D (LinearMap.range f) q B a)
    (win : X ⊆ window r) (clear : Disjoint X B)
    (agree : ∀ i e, entry d i e ≠ 0 → entry f i e ≠ 0)
    (small : loss f d ≤ k) : (bad D q p f d X).ncard ≤ count a k := by
  let E := LinearMap.range (f - d)
  let Y := fun u : E ↦ {P ∈ X | ∃ i, Active D (LinearMap.range f) q (q (p i)) P ∧
      entry (f-d) i = u.val ∧ ∃ e ∈ observed F (owner D ⁻¹' X), u.val e ≠ 0}
  have sub : bad D q p f d X ⊆ ⋃ u, Y u := by
    rintro P ⟨m,i,h,e,k,ne⟩
    exact Set.mem_iUnion.mpr ⟨⟨entry (f-d) i,LinearMap.mem_range_self _ _⟩,m,i,h,rfl,e,k,
      sub_ne_zero.mpr ne⟩
  have live (u : E) (i) (l : entry (f-d) i = u.val) (e) (ne : u.val e ≠ 0) :
      entry f i e ≠ 0 := by
    rw [← l] at ne
    intro h
    have m := not_ne_iff.mp (fun n ↦ agree i e n h)
    exact ne (sub_eq_zero.mpr (h.trans m.symm))
  have near (u : E) (P Q) (m : P ∈ Y u) (n : Q ∈ Y u) : far (2*a) P Q := by
    obtain ⟨hp,i,w,eq,e,t,ne⟩ := m
    obtain ⟨hq,j,z,r',_⟩ := n
    have bound {h} {P Q} (m : P ∈ X) (n : Q ∈ X)
        (l : Active D (LinearMap.range f) q h P) (k : Active D (LinearMap.range f) q h Q) :
        far a P Q := locality.2 h ⟨P,win m,Set.disjoint_left.mp clear m,l⟩ _ _
          (Set.disjoint_left.mp clear m) (Set.disjoint_left.mp clear n) l k
    rcases t with ⟨v,rfl⟩|⟨v,hv,rfl⟩
    · rw [physical_tag id locality.1 i v (live _ _ eq _ ne)] at w
      rw [physical_tag id locality.1 j v (live _ _ r' _ ne)] at z
      have l := bound hp hq w z
      unfold far within close at l ⊢
      omega
    have l := bound hp (show owner D v ∈ X from hv) w
      ⟨v,rfl,contact id locality.1 i (live _ _ eq _ ne)⟩
    have g := bound hq (show owner D v ∈ X from hv) z
      ⟨v,rfl,contact id locality.1 j (live _ _ r' _ ne)⟩
    unfold far within close at l g ⊢
    omega
  have bound (u : E) : (Y u).ncard ≤ Fintype.card (Shade (2*a)) := by
    have c := colors r (2*a)
    have inj : Set.InjOn (shade (2*a)) (Y u) :=
      fun _ m _ n ↦ c.unique (c.self _) (near u _ _ m n)
    rw [← inj.ncard_image]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Nat.card_eq_fintype_card])
  refine (Set.ncard_le_ncard sub).trans ((family Y bound).trans (Nat.mul_le_mul_right _ ?_))
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) small

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
