import GeneralDeltaChallenges.Motions
import GeneralDeltaIP.MixedLabels.Selection

/-!
# Choosing axes for the high directions

Use the zero position of a root to identify its line. A second zero
position gives a second line, and changing signs makes each direction
read one at the other line's zero position.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Motions

open Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {m r J : ℕ}

structure Frame (A : Arm G) (m : ℕ) where
  t : Transfer
  s : Transfer
  a : Fin 3
  b : Fin 3
  rt : Root t
  rs : s = 0 ∨ Root s
  ht : A.High m t
  hs : A.High m s
  ne : a ≠ b
  ta : t a = 1
  tb : t b = 0
  sa : s a = 0
  sb : s = 0 ∨ s b = 1
  restrict : s = 0 → ∀ x, Root x → A.High m x → x b = 0

theorem zero_attains (A : Arm G) : A.Attains 0 0 0 :=
  ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, rfl, map_zero _, map_zero _⟩

private theorem high_zero : A.High m 0 := by
  obtain ⟨u, hu, tu, _⟩ := zero_attains A
  constructor <;> rw [smul_zero] <;> exact ⟨u, hu, tu⟩

private theorem vanish {x : Transfer} (bal : x 0 + x 1 + x 2 = 0)
    {a b : Fin 3} (ne : a ≠ b) (ha : x a = 0) (hb : x b = 0) : x = 0 := by
  have all : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    fin_cases a <;> fin_cases b <;> simp at ne ha hb <;> omega
  funext j
  fin_cases j <;> simp [all.1, all.2.1, all.2.2]

private theorem orient {t : Transfer} (root : Root t) (high : A.High m t)
    {a b : Fin 3} (ne : a ≠ b) (zero : t b = 0) :
    ∃ x, Root x ∧ A.High m x ∧ x a = 1 ∧ x b = 0 := by
  have nz : t a ≠ 0 := fun h ↦ root.2.2 (vanish root.2.1 ne h zero)
  by_cases one : t a = 1
  · exact ⟨t, root, high, one, zero⟩
  refine ⟨-t, root.neg, ⟨?_, ?_⟩, ?_, by simp [zero]⟩
  · rw [smul_neg, ← neg_smul]
    exact high.2
  · rw [neg_smul, smul_neg, neg_neg]
    exact high.1
  rw [Pi.neg_apply]
  have := abs_le.mp (root.1 a)
  omega

theorem frame {t : Transfer} (root : Root t) (high : A.High m t) :
    Nonempty (Frame A m) := by
  obtain ⟨p, b, tp, tb⟩ := root.positions
  by_cases single : ∀ x, Root x → A.High m x → x b = 0
  · have ne : p ≠ b := by rintro rfl; omega
    exact ⟨⟨t, 0, p, b, root, Or.inl rfl, high, high_zero, ne, tp, tb, rfl,
      Or.inl rfl, fun _ ↦ single⟩⟩
  push Not at single
  obtain ⟨s, rs, hs, nz⟩ := single
  obtain ⟨_, a, _, sa⟩ := rs.positions
  have ne : a ≠ b := fun e ↦ nz (e ▸ sa)
  obtain ⟨x, rx, hx, xa, xb⟩ := orient root high ne tb
  obtain ⟨y, ry, hy, yb, ya⟩ := orient rs hs ne.symm sa
  exact ⟨⟨x, y, a, b, rx, Or.inr ry, hx, hy, ne, xa, xb, ya, Or.inr yb,
    fun z ↦ (ry.2.2 z).elim⟩⟩

namespace Frame

variable (D : Frame A m)

theorem basis : RootBasis D.t D.s :=
  ⟨D.rt, D.rs, D.a, D.b, D.ne, D.ta, D.tb, D.sa, D.sb⟩

def space : AddSubgroup Transfer where
  carrier := {x | x 0 + x 1 + x 2 = 0 ∧ (D.s = 0 → x D.b = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, sx⟩ ⟨hy, sy⟩
    exact ⟨by simp only [Pi.add_apply]; omega, fun z ↦ by simp [sx z, sy z]⟩
  neg_mem' := by
    rintro x ⟨hx, sx⟩
    exact ⟨by simp only [Pi.neg_apply]; omega, fun z ↦ by simp [sx z]⟩

theorem capture (x : Transfer) (root : Root x) (high : A.High m x) : x ∈ D.space :=
  ⟨root.2.1, fun z ↦ D.restrict z x root high⟩

theorem expand {x : Transfer} (hx : x ∈ D.space) :
    x D.a • D.t + x D.b • D.s = x := by
  have ht := D.capture D.t D.rt D.ht
  have hs : D.s ∈ D.space := by
    rcases D.rs with z | root
    · rw [z]
      exact D.space.zero_mem
    exact D.capture D.s root D.hs
  have diff := D.space.sub_mem (D.space.add_mem
    (D.space.zsmul_mem ht (x D.a)) (D.space.zsmul_mem hs (x D.b))) hx
  apply sub_eq_zero.mp
  apply vanish diff.1 D.ne
  · simp [D.ta, D.sa]
  rcases D.sb with z | one
  · simp [hx.2 z, D.tb]
  simp [D.tb, one]

end Frame

end GroupOptimization.GeneralDeltaIP.Packing.Motions
