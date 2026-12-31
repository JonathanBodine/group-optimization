import GeneralDeltaIP.GroupLaws.Bump

/-! # Pinning one coordinate in an extension by fresh marks

After pinning the unwanted old marks, every remaining word can be
adjusted uniquely along the new direction to vanish at the chosen
coordinate. The resulting map preserves all old mark readings.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations.FreshGraph

open Block Function Wing
open scoped Classical

variable {E M : Type} {T L : Rel E M} {y : Bits (E ⊕ M)} {j : E ⊕ M}

def adjust (y : Bits (E ⊕ M)) (j : E ⊕ M) :
    Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.id - (LinearMap.proj j).smulRight y

theorem apply (x : Bits (E ⊕ M)) (i : E ⊕ M) :
    adjust y j x i = x i - x j * y i := rfl

theorem old (van : ∀ a ∈ active L, y (.inr a) = 0)
    (x : Bits (E ⊕ M)) {a : M} (ha : a ∈ active L) :
    adjust y j x (.inr a) = x (.inr a) := by
  rw [apply,van _ ha,mul_zero,sub_zero]

theorem sectioned (more : OneMore T L y) (van : ∀ a ∈ active L, y (.inr a) = 0)
    (yj : y j = 1) (D : Set M) :
    Section T ((restricted L D).map (adjust y j)) := by
  let P : Set (E ⊕ M) := insert j (Sum.inr '' (active L \ D))
  suffices (restricted L D).map (adjust y j) = center (bump L y) P by
    rw [this]
    exact more.2.2.pin _
  ext w
  rw [mem_center_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,sub⟩ := mem_restricted.mp hx
    refine ⟨(bump L y).sub_mem (mem_bump.mpr (.inl mem))
      ((bump L y).smul_mem (x j) (bump_mem _ _)),?_⟩
    rintro i (rfl|⟨a,⟨ha,out⟩,rfl⟩)
    · simp [apply,yj]
    rw [old van _ ha]
    exact by_contra fun ne ↦ out (@sub a ne)
  rintro ⟨hw,pin⟩
  have zero := pin j (Set.mem_insert ..)
  have eq : adjust y j w = w := by ext i; simp [apply,zero]
  obtain ⟨x,hx,same⟩ : ∃ x ∈ L, adjust y j x = w := by
    rcases mem_bump.mp hw with h|⟨x,hx,rfl⟩
    · exact ⟨w,h,eq⟩
    have killed : adjust y j y = 0 := by ext i; simp [apply,yj]
    rw [map_add,killed,zero_add] at eq
    exact ⟨x,hx,eq⟩
  refine ⟨x,mem_restricted.mpr ⟨hx,?_⟩,same⟩
  intro a ha
  by_contra out
  have hit : a ∈ active L := ⟨x,hx,ha⟩
  apply ha
  exact (old (j := j) van x hit).symm.trans ((congrFun same _).trans
    (pin _ (.inr ⟨a,⟨hit,out⟩,rfl⟩)))

end GroupOptimization.GeneralDeltaIP.Relations.FreshGraph
