import GeneralDeltaIP.AstraDisk.FlagGraph
import GeneralDeltaIP.AstraDisk.FourNecklace

/-! # Discarding the four rim edges leaves a drawing of the incidence graph -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph Paper.S3
open scoped Classical

namespace Village

variable {E V : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V} {t : E → Set V}
    {C U : Set Sphere} {v : Flap.Node V → Sphere} {J : Flag H t → Set Sphere}
    {X Y : Set V} {i j : Flag H t}
open Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings
variable {A : List (Port (Wire H t))}

def place (p : Fin 4 → V) (A : List (Port (Wire H t))) (x : Flap.Node V) : Sphere := upper A (left p) (right p) x

def edge (p : Fin 4 → V) (A : List (Port (Wire H t))) (i : Flag H t) :=
  OnePoint.some '' strand (Book.bend A (left p) (right p)) (.inl i)

lemma wire (d : Divides a b H (range p) t) (f : Fold (left p) (right p) A)
    (s : Sheet (left p) (right p) (point p) Sum.inr (upper A (left p) (right p))
      (lower A) (Book.bend A (left p) (right p)) U) :
    Net H t p (frontier U) (closure U)ᶜ (place p A) (edge p A) := by
  have side := s.order.circle.outside s.order.side
  have sub (i) : OnePoint.some '' strand (Book.bend A (left p) (right p)) i ⊆ closure (closure U)ᶜ := by
    intro z m
    by_contra miss
    exact disjoint_left.mp (s.free i) m
      ((side.symm.outside (s.order.circle.frontier side.symm.region)).le miss)
  refine ⟨s.order.circle,side.symm.region,?_,?_,?_,?_,fun i ↦ sub (.inl i),?_,?_⟩
  · rw [s.boundary]
    exact four_order (f.loop s.rim (by decide))
  · intro x k
    obtain ⟨i,rfl⟩ := owner_exists ((joined_flags d).le k)
    refine sub i.1 ⟨_,?_,rfl⟩
    rcases i with ⟨e,flag⟩
    cases flag
    · exact .inl (Arm.left (bend_arm A (left p) (right p) (e,false)).2)
    exact .inr (Arm.left (bend_arm A (left p) (right p) (e,true)).2)
  · exact fun _ m _ n eq ↦ f.upper ((joined_flags d).le m) ((joined_flags d).le n)
      (OnePoint.coe_injective eq)
  · intro i
    exact f.arm (e := .inl i) (by change Sum.inr _ ≠ Sum.inl _; simp)
  · intro i x m k
    have h : upper A (left p) (right p) x ∈ strand (Book.bend A (left p) (right p)) (.inl i) :=
      OnePoint.coe_injective.mem_set_image.mp k
    rcases h with h|h
    · exact .inl (f.up ((joined_flags d).le m) h).symm
    exact .inr (f.up ((joined_flags d).le m) h).symm
  rintro i j ne _ ⟨⟨z,m,rfl⟩,k⟩
  have n : z ∈ strand (Book.bend A (left p) (right p)) (.inl j) := OnePoint.coe_injective.mem_set_image.mp k
  have hit (l r : Bool) (m : z ∈ Book.bend A (left p) (right p) (.inl i,l))
      (n : z ∈ Book.bend A (left p) (right p) (.inl j,r)) : (z : Sphere) ∈ place p A '' population H t := by
    have eq := f.meet (by intro e; exact ne (Sum.inl.inj (congrArg Prod.fst e))) m n
    have atV := (eq.resolve_right (fun k ↦ ne (Sum.inl.inj k.1))).2
    exact ⟨_,(joined_flags d).ge (owner_mem ..),congrArg OnePoint.some atV.symm⟩
  rcases m with m|m <;> rcases n with n|n <;> exact hit _ _ m n

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
