import GeneralDeltaIP.AstraDisk.Branch

/-! # Cyclic successor on the finite fan of directions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

open Schoenflies.Plane

lemma compareTurns (hd : IsDirection d) (hx : IsDirection x) (hy : IsDirection y)
    (xd : x ≠ d) (yd : y ≠ d) (xy : x ≠ y) : x ∈ arcCCW d y ∨ y ∈ arcCCW d x :=
  mem_arcCCW_total hd.ne_zero hx hy xy (by rwa [dir_self hd]) (by rwa [dir_self hd])

lemma consecutive.same (p : consecutive (directions A x) d y)
    (q : consecutive (directions A x) d z) : y = z := by
  by_contra ne
  rcases compareTurns p.1.1 p.2.1.1 q.2.1.1 p.2.2.1.symm q.2.2.1.symm ne with h|h
  · exact q.2.2.2 _ p.2.1 h
  exact p.2.2.2 _ q.2.1 h

lemma consecutive.prev (p : consecutive (directions A x) y d)
    (q : consecutive (directions A x) z d) : y = z := by
  by_contra ne
  rcases compareTurns p.2.1.1 p.1.1 q.1.1 p.2.2.1 q.2.2.1 ne with h|h
  · exact p.2.2.2 _ q.1 (mem_arcCCW_rotate.mp h)
  exact q.2.2.2 _ p.1 (mem_arcCCW_rotate.mp h)

lemma consecutive.next (fin : (directions A x).Finite) (many : (directions A x).Nontrivial)
    (hd : d ∈ directions A x) : ∃ w, consecutive (directions A x) d w := by
  let S := directions A x \ {d}
  have non : S.Nonempty := by
    obtain ⟨a,ha,b,hb,ne⟩ := many
    by_cases e : a = d
    · exact ⟨b,hb,e ▸ ne.symm⟩
    exact ⟨a,ha,e⟩
  obtain ⟨w,⟨hw,ne⟩,m⟩ := Schoenflies.exists_greatest_of_finite
    (R := fun a b ↦ b ∈ arcCCW d a) (fin.sdiff (t := {d})) non
    (fun a ha b hb ab ↦ (compareTurns hd.1 ha.1.1 hb.1.1 ha.2 hb.2 ab).symm)
    (fun _ _ _ _ _ _ p q ↦ arcCCW_trans q p)
  refine ⟨w,hd,hw,Ne.symm ne,?_⟩
  intro y hy h
  have yd : y ≠ d := by rintro rfl; exact left_notMem_arcCCW _ _ h
  have yw : y ≠ w := by rintro rfl; exact right_notMem_arcCCW _ _ h
  exact notMem_arcCCW_asymm h (m y ⟨hy,yd⟩ yw)

lemma consecutive.perm (fin : (directions A x).Finite) (many : (directions A x).Nontrivial) :
    ∃ σ : Equiv.Perm ↥(directions A x), ∀ d : ↥(directions A x), consecutive (directions A x) d (σ d) := by
  let := fin.fintype
  choose f h using fun d : ↥(directions A x) ↦ consecutive.next fin many d.property
  let g : ↥(directions A x) → ↥(directions A x) := fun d ↦ ⟨_,(h d).2.1⟩
  have inj : Injective g := by
    intro d w e
    have eq : f d = f w := congrArg Subtype.val e
    exact Subtype.ext ((h d).prev (eq.symm ▸ h w))
  exact ⟨Equiv.ofBijective g (_root_.Finite.injective_iff_bijective.mp inj),h⟩

lemma consecutive.touch {v : Plane} (p : consecutive (directions A x) d w)
    (hv : v ∈ directions A x) (ht : 0 < t) (lt : t < r) :
    x + t • v ∈ closure (wedge x d w r) ↔ v = d ∨ v = w := by
  constructor
  · intro hz
    by_contra! no
    have rev := mem_arcCCW_rev_of_notMem p.1.1 p.2.1.1 p.2.2.1 hv.1 no.1 no.2 (p.2.2.2 _ hv)
    have inside : x + t • v ∈ wedge x w d r := by
      refine ⟨?_,mem_ball.mpr (by rw [radialPoint hv.1 ht]; exact lt)⟩
      change x + t • v - x ∈ arcCCW w d
      rw [add_sub_cancel_left]
      apply (dir_mem_arcCCW_iff (smul_ne_zero ht.ne' (IsDirection.ne_zero hv.1))).mp
      rwa [Schoenflies.dir_smul_of_isDirection hv.1 ht]
    obtain ⟨z,hw,hd⟩ := _root_.mem_closure_iff.mp hz (wedge x w d r)
      (Schoenflies.isOpen_cone_arcCCW ..) inside
    exact notMem_arcCCW_swap hd.1 (mem_arcCCW_rotate.mp hw.1)
  rintro (rfl|rfl)
  · exact (radiusTouches p.1.1 p.2.1.1 p.2.2.1 ht lt).1
  exact (radiusTouches p.2.1.1 p.1.1 p.2.2.1.symm ht lt).2

end GroupOptimization.GeneralDeltaIP.Astra.Disk
