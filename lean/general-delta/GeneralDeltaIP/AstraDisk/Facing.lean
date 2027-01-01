import GeneralDeltaIP.AstraDisk.Turn

/-! # Read both global faces of a radius from its adjacent sectors -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

def facing (A B : Set Plane) : Set Plane :=
  faceAt A (if h : B.Nonempty then h.choose else 0)

lemma sector.facing (fin : (directions A x).Finite) (hr : radial A x r)
    (h : sector A x r B) : ∃ p ∈ B, Disk.facing A B = faceAt A p := by
  have ex := (h.properties fin hr).2.1.1
  exact ⟨ex.choose,ex.choose_spec,by simp [Disk.facing,ex]⟩

lemma sector.face (fin : (directions A x).Finite) (hr : radial A x r)
    (h : sector A x r B) (hy : y ∈ B) : Disk.facing A B = faceAt A y := by
  obtain ⟨p,hp,e⟩ := h.facing fin hr
  exact e.trans (connectedComponentIn_eq (h.inFace fin hr hp hy))

lemma sector.atSide (fin : (directions A x).Finite) (hr : radial A x r)
    (h : sector A x r B) (hy : y ∈ ball x r) (cl : y ∈ closure B) :
    Disk.facing A B ∈ sides A y :=
  (sides_iff fin hr hy).mpr ⟨_,h,cl,h.facing fin hr⟩

lemma onRadius (fin : (directions A x).Finite) (hr : radial A x r)
    (ht : 0 < t) (lt : t < r) (hd : d ∈ directions A x)
    (p : consecutive (directions A x) z d) (q : consecutive (directions A x) d w) :
    sides A (x + t • d) = {facing A (wedge x z d r),facing A (wedge x d w r)} := by
  have h : x + t • d ∈ ball x r := mem_ball.mpr (by rw [radialPoint hd.1 ht]; exact lt)
  have left : sector A x r (wedge x z d r) := .inr ⟨_,_,p,rfl⟩
  have right : sector A x r (wedge x d w r) := .inr ⟨_,_,q,rfl⟩
  refine Subset.antisymm ?_ (insert_subset
    (left.atSide fin hr h ((p.touch hd ht lt).mpr (.inr rfl)))
    (singleton_subset_iff.mpr (right.atSide fin hr h ((q.touch hd ht lt).mpr (.inl rfl)))))
  intro F mem
  obtain ⟨B,b,cl,v,hv,rfl⟩ := (sides_iff fin hr h).mp mem
  rw [← b.face fin hr hv]
  rcases b with ⟨sub,_⟩|⟨u,v,s,rfl⟩
  · exact (q.2.2.1 (sub hd q.2.1)).elim
  rcases (s.touch hd ht lt).mp cl with e|e
  · subst u
    rw [s.same q]
    exact .inr rfl
  subst v
  rw [s.prev p]
  exact .inl rfl

lemma onSlit (fin : (directions A x).Finite) (hr : radial A x r)
    (ht : 0 < t) (lt : t < r) (hd : d ∈ directions A x)
    (sub : (directions A x).Subsingleton) :
    (sides A (x + t • d)).Subsingleton := by
  have h : x + t • d ∈ ball x r := mem_ball.mpr (by rw [radialPoint hd.1 ht]; exact lt)
  have eq : ∀ F ∈ sides A (x + t • d), F = facing A (ball x r \ A) := by
    intro F mem
    obtain ⟨B,b,_,v,hv,rfl⟩ := (sides_iff fin hr h).mp mem
    rw [← b.face fin hr hv]
    rcases b with ⟨_,rfl⟩|⟨_,_,p,_⟩
    · rfl
    exact (p.2.2.1 (sub p.1 p.2.1)).elim
  exact fun _ h₁ _ h₂ ↦ (eq _ h₁).trans (eq _ h₂).symm

end GroupOptimization.GeneralDeltaIP.Astra.Disk
