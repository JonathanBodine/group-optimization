import GeneralDeltaChallenges.AstraShore
import GeneralDeltaIP.Paper6.Masked
import GeneralDeltaIP.Binary.CutOrder

/-! # Full-length representations of the projection, section and interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module
open scoped BigOperators

variable {n m W b c : ℕ} {L : Space n} {a : Vec ℚ n} {S A B C : Mask n}
  {x y z l u : Vec ℤ n} {Q : Mat ℤ m n}

section

variable {R : Type} [Zero R]

@[simp] theorem pad_on {j} (h : j ∈ S) (v : Vec R n) : pad S v j = v j :=
  Set.indicator_of_mem h v

@[simp] theorem pad_off {j} (h : j ∉ S) (v : Vec R n) : pad S v j = 0 :=
  Set.indicator_of_notMem h v

@[simp] theorem pad_all (v : Vec R n) : pad Finset.univ v = v := by
  ext; simp

@[simp] theorem pad_zero : pad S (0 : Vec R n) = 0 := by simp [pad]

theorem pad_eq {v : Vec R n} : pad S v = v ↔ ∀ j ∉ S, v j = 0 := by
  constructor
  · intro h j hj
    exact (congrFun h j).symm.trans (pad_off hj _)
  intro h
  ext j
  by_cases hj : j ∈ S
  · exact pad_on hj _
  exact (pad_off hj _).trans (h j hj).symm

theorem pad_subsets (h : A ⊆ S) (v : Vec R n) : pad A (pad S v) = pad A v := by
  ext j
  by_cases hj : j ∈ A
  · rw [pad_on hj, pad_on (h hj), pad_on hj]
  rw [pad_off hj, pad_off hj]

@[simp] theorem pad_twice (v : Vec R n) : pad S (pad S v) = pad S v :=
  pad_subsets (Finset.Subset.refl _) _

end

@[simp] theorem pad_add {R : Type} [AddZeroClass R] (v w : Vec R n) :
    pad S (v+w) = pad S v + pad S w := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

@[simp] theorem pad_sub {R : Type} [AddGroup R] (v w : Vec R n) :
    pad S (v-w) = pad S v - pad S w := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

@[simp] theorem pad_cast (v : Vec ℤ n) : pad S (intVec ℚ v) = intVec ℚ (pad S v) := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj,intVec,pad, Set.indicator]

theorem cast_add (x y : Vec ℤ n) : intVec ℚ (x+y) = intVec ℚ x + intVec ℚ y := by
  ext; simp [intVec]

theorem cast_sub (x y : Vec ℤ n) : intVec ℚ (x-y) = intVec ℚ x - intVec ℚ y := by
  ext; simp [intVec]

theorem cast_mulVec (Q : Mat ℤ m n) (x : Vec ℤ n) :
    overQ Q *ᵥ intVec ℚ x = intVec ℚ (Q *ᵥ x) := by
  ext; simp [overQ,intVec,mulVec,dotProduct]

theorem cast_inj {x y : Vec ℤ n} : intVec ℚ x = intVec ℚ y ↔ x = y := by
  simp [funext_iff, intVec]

theorem mem_proj {v} : v ∈ proj L S ↔ ∃ w ∈ L, pad S w = v :=
  Paper.S6.Slice.mem_padded L (S : Set (Fin n))

theorem mem_sect {v} : v ∈ sect L S ↔ v ∈ L ∧ pad S v = v := by
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨w,hw,h₁,h₂⟩ := mem_sectionSpace.mp h
    change restrictCoords ℚ (S : Set (Fin n))ᶜ v = 0 at t
    have e : w = v := by
      ext i
      by_cases hi : i ∈ S
      · exact congrFun h₂ ⟨i,hi⟩
      exact (congrFun h₁ ⟨i,hi⟩).trans (congrFun t ⟨i,hi⟩).symm
    exact ⟨e ▸ hw,pad_eq.mpr fun i hi ↦ congrFun t ⟨i,hi⟩⟩
  rintro ⟨h,t⟩
  have e : restrictCoords ℚ (S : Set (Fin n))ᶜ v = 0 := by
    ext i; exact pad_eq.mp t i i.property
  exact ⟨mem_sectionSpace.mpr ⟨v,h,e,rfl⟩,e⟩

theorem sect_le : sect L S ≤ proj L S :=
  fun x h ↦ mem_proj.mpr ⟨x,mem_sect.mp h⟩

theorem dims (L : Space n) (S : Mask n) :
    cutOrder L S + finrank ℚ (sect L S) = finrank ℚ (proj L S) := by
  rw [sect,proj,finrank_cutSum,finrank_cutSum]
  simpa using cutOrder_add_finrank_sectionSpace L (S : Set (Fin n))

theorem cap_sect (L : Space n) (S : Mask n) :
    Cap.rho (sect L S) = Cap.rho (sectionSpace L (S : Set (Fin n))) := by
  rw [sect, Cap.disjointCap, Cap.rho_bot, mul_one]

theorem Aff.known {v} (h : Aff L a S v) : pad S v = v := by
  obtain ⟨w,_,e⟩ := mem_proj.mp h
  have t := congrArg (pad S) e
  rw [pad_twice, e,pad_sub,pad_twice] at t
  exact (sub_left_inj.mp t).symm

theorem Aff.sub {v w} (h : Aff L a S v) (k : Aff L a S w) :
    v - w ∈ proj L S := by simpa using (proj L S).sub_mem h k

theorem Aff.shrink {v} (h : Aff L a S v) (hs : A ⊆ S) :
    Aff L a A (pad A v) := by
  obtain ⟨w,hw,e⟩ := mem_proj.mp h
  have t := congrArg (pad A) e
  rw [pad_subsets hs,pad_sub,pad_subsets hs] at t
  exact mem_proj.mpr ⟨w,hw,t⟩

theorem Aff.replace {v w} (h : Aff L a S v) (hz : pad S w = w) (hk : v-w ∈ L) :
    Aff L a S w := by
  have e : v-w ∈ sect L S := mem_sect.mpr ⟨hk,by rw [pad_sub,h.known,hz]⟩
  have t := (proj L S).sub_mem h (sect_le e)
  rwa [show v - pad S a - (v-w) = w - pad S a by abel] at t

theorem Point.known (h : Point L a S l u x) : pad S x = x :=
  cast_inj.mp ((pad_cast _).symm.trans h.1.known)

theorem Point.shrink (h : Point L a S l u x) (hs : A ⊆ S) :
    Point L a A l u (pad A x) :=
  ⟨by rw [← pad_cast]; exact h.1.shrink hs,fun j hj ↦ by rw [pad_on hj]; exact h.2 j (hs hj)⟩

theorem Same.refl (L : Space n) (x : Vec ℤ n) : Same L x x := by simp [Same]

theorem Same.symm (h : Same L x y) : Same L y x := by simpa [Same] using L.neg_mem h

theorem Same.trans (h : Same L x y) (k : Same L y z) : Same L x z := by
  simpa [Same] using L.add_mem h k

theorem Same.add {x' y'} (h : Same L x y) (k : Same L x' y') :
    Same L (x + x') (y + y') := by
  rw [Same, cast_add, cast_add, add_sub_add_comm]
  exact L.add_mem h k

theorem same_equations (hq : LinearMap.ker (overQ Q).mulVecLin = L) :
    Same L x y ↔ Q *ᵥ x = Q *ᵥ y := by
  rw [Same, ← hq, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
    cast_mulVec, cast_mulVec, sub_eq_zero, cast_inj]

theorem complete (hq : LinearMap.ker (overQ Q).mulVecLin = L) {v} (hp : pad S v = v) :
    Aff L a S v ↔ ∃ y : Vec ℚ n, pad S y = 0 ∧ overQ Q *ᵥ y = overQ Q *ᵥ a - overQ Q *ᵥ v := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := mem_proj.mp h
    rw [← hq, LinearMap.mem_ker, mulVecLin_apply] at hw
    exact ⟨w+a-v,by rw [pad_sub,pad_add,hp,e]; abel,
      by rw [mulVec_sub,mulVec_add,hw,zero_add]⟩
  rintro ⟨w,hw,e⟩
  refine mem_proj.mpr ⟨w+v-a,?_,by rw [pad_sub,pad_add,hw,hp,zero_add]⟩
  rw [← hq,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,mulVec_add,e]
  abel

end GroupOptimization.GeneralDeltaIP.Astra.Shore
