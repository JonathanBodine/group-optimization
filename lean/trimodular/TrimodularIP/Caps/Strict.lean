import TrimodularIP.Caps.Support

/-! # Strict selection and distinct normalized directions of disjoint lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {i j k : ι} {p : τ → ι} {c P : Form n} {a b : τ} {v : τ → Fin n → ℝ}


open Filter Topology

theorem genericUnique (h : LocalData D F γ I) (hg : Generic D c)
    (hx : Best D I c i x) (hy : Best D I c i y) : x = y := by
  have ha := hx.mem h
  have hb := hy.mem h
  let A := (I : Set ι) ∪ {j | position D j x = 0 ∧ position D j y = 0}
  have hk : x-y ∈ kernel D I := mem_kernel.mpr fun j hj ↦ by
    rw [mulVec_sub,Pi.sub_apply,ha.2 j hj,hb.2 j hj,sub_self]
  have hxy : c x = c y := le_antisymm (hx.2 _ hb) (hy.2 _ ha)
  have hlo (z) (hz : Fixed D A z) : 0 ≤ c z := by
    have hzk : z ∈ kernel D I := mem_kernel.mpr fun j hj ↦ hz j (.inl hj)
    have hpos : ∀ j, position D j x = 0 → ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ position D j (y-x+t • z) := by
      intro j hj
      have hz' : 0 ≤ position D j y := hb.1 j
      rcases hz'.eq_or_lt with he|he
      · simp [hz j (.inr ⟨hj,he.symm⟩),hj,he.symm]
      have hp : 0 < position D j (y-x) := by rw [map_sub,hj,sub_zero];exact he
      have hh : Continuous (fun t : ℝ ↦ position D j (y-x+t • z)) :=
        (position D j).continuous_of_finiteDimensional.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact (hh.continuousWithinAt.eventually (lt_mem_nhds (show 0 < position D j (y-x+(0:ℝ) • z)
        by simpa using hp))).mono fun _ he ↦ le_of_lt he
    have hall : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ j, position D j x = 0 → 0 ≤ position D j (y-x+t • z) := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : position D j x = 0
      · exact (hpos j hj).mono fun _ h _ ↦ h
      simp [hj]
    obtain ⟨t,ht,ht'⟩ := (hall.and self_mem_nhdsWithin).exists
    have hs := (hx.optimal h).tangent ha.1 ((kernel D I).add_mem
      (show y-x ∈ kernel D I by rw [← neg_sub];exact (kernel D I).neg_mem hk)
      ((kernel D I).smul_mem t hzk)) ht
    rw [map_add,map_sub,hxy,sub_self,zero_add,map_smul,smul_eq_mul] at hs
    exact nonneg_of_mul_nonneg_right hs (show 0 < t from ht')
  apply sub_eq_zero.mp
  apply hg A
  · intro z hz
    have hu := hlo (-z) (fun i hi ↦ by simp [hz i hi])
    exact le_antisymm (by simpa using hu) (hlo z hz)
  rintro j (hj|⟨hj,hj'⟩)
  · exact mem_kernel.mp hk j hj
  rw [map_sub,hj,hj',sub_zero]

theorem genericStrict (h : LocalData D F γ I) (hg : Generic D c)
    (hx : Best D I c i x) (hy : y ∈ Lifts D I i) (hne : y ≠ x) : c x < c y := by
  refine (hx.2 _ (liftFiber h hy)).lt_of_ne ?_
  intro he
  exact hne (genericUnique h hg ⟨hy,by rw [← he];exact hx.2⟩ hx)

def gain (P : Form n) (x y : Fin n → ℝ) := P x - P y

def normalized (P : Form n) (x y : Fin n → ℝ) := (gain P x y)⁻¹ • (y-x)

theorem falls (h : LocalData D F γ I) (hf : Free D I P)
    (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I i) (hg : 0 < gain P x y) :
    ∃ j, position D j (normalized P x y) < 0 := by
  have ha := liftFiber h hx
  have hb := liftFiber h hy
  by_contra! hn
  have hh := hf (normalized P x y) ⟨hn,fun j hj ↦ by
    simp [normalized,mulVec_smul,mulVec_sub,hb.2 _ hj,ha.2 _ hj,bit]⟩
  rw [normalized,map_smul,smul_eq_mul,map_sub] at hh
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr hg) (sub_neg.mpr (sub_pos.mp hg))).not_ge hh

theorem distinctMoves (h : LocalData D F γ I) (hf : Free D I P)
    (hu : LiftFamily D I p u) (hs : Separate D u)
    (hx : x ∈ Lifts D I (p a)) (hy : y ∈ Lifts D I (p b))
    (h₁ : 0 < gain P (u a) x) (h₂ : 0 < gain P (u b) y)
    (he : normalized P (u a) x = normalized P (u b) y) : a = b := by
  obtain ⟨j,hj⟩ := falls h hf (hu.lifts _) hx h₁
  have hit (t) (z) (hz : z ∈ Lifts D I (p t)) (hg : 0 < gain P (u t) z)
      (hn : position D j (normalized P (u t) z) < 0) : position D j (u t) = 1 := by
    apply (hu.binary h _ _).resolve_left
    intro he
    rw [normalized,map_smul,smul_eq_mul,map_sub,he,sub_zero] at hn
    exact hn.not_ge (mul_nonneg (inv_pos.mpr hg).le ((liftFiber h hz).1 j))
  by_contra hne
  exact hs j _ _ hne (hit _ _ hx h₁ hj) (hit _ _ hy h₂ (he ▸ hj))

end GroupOptimization.TrimodularIP.Caps
