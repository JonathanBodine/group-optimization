import GeneralDeltaChallenges.HeightBalanced
import GeneralDeltaIP.HeightIntervals.Results
import GeneralDeltaIP.BalancedSheets.Results
import GeneralDeltaIP.Mirror.Packing

/-! # Opposite rounding on the two coherent sheets

Floor on the chosen sheet and take the negative floor after reversal on
the opposite sheet. Nonzero endpoints of any comparison use the same
rounding rule. A zero endpoint can use either rule.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Finset
open scoped Classical
open private floor_diff from GeneralDeltaIP.HeightIntervals.Results

private theorem floor_preserves (a b : ℝ) : Preserves (a-b) ((⌊a⌋ : ℝ) - ⌊b⌋) := by
  refine ⟨fun _ h ↦ floor_diff h,?_⟩
  intro k h
  have low := floor_diff (k := -k) (show b-a ≤ ((-k : ℤ) : ℝ) by push_cast; linarith)
  rw [Int.cast_neg] at low
  linarith

private theorem ceil_preserves (a b : ℝ) :
    Preserves (a-b) (-(⌊-a⌋ : ℝ) - -(⌊-b⌋ : ℝ)) := by
  rw [show a-b = -b - -a by ring,show -(⌊-a⌋ : ℝ) - -(⌊-b⌋ : ℝ) =
    (⌊-b⌋ : ℝ) - ⌊-a⌋ by ring]
  exact floor_preserves _ _

private theorem orient {n : ℕ} {D : Atlas n} (valid : D.Valid) {B : Finset D.V}
    (stable : D.G.Stable B) (good : ¬ D.G.Bad (univ \ B))
    {p : D.V → ℝ} (odd : D.Odd p) (zero : ∀ v ∈ B, p v = 0) :
    ∃ q, D.Odd q ∧ D.Integral q ∧ ∀ j, Preserves (D.value j p) (D.value j q) := by
  obtain ⟨X,_,coherent,cover,closed⟩ := balancedSheets D.G _
    ((Mirror.Stable.univ D.G).sdiff stable) good
  let q := fun v ↦ if v ∈ X then (⌊p v⌋ : ℝ) else -(⌊-p v⌋ : ℝ)
  have live (v) (h : p v ≠ 0) : v ∈ univ \ B ∧ D.G.rev v ≠ v := by
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,fun hv ↦ h (zero v hv)⟩,?_⟩
    intro eq
    have sign := odd v
    rw [eq] at sign
    exact h (by linarith)
  refine ⟨q,?_,?_,?_⟩
  · intro v
    by_cases hz : p v = 0
    · simp [q,odd v,hz]
    obtain ⟨mem,ne⟩ := live v hz
    by_cases hx : v ∈ X
    · simp [q,hx,coherent.1 v hx ne,odd v]
    simp [q,hx,(cover v mem).resolve_left hx,odd v]
  · intro v
    unfold q
    split
    · exact ⟨_,rfl⟩
    exact ⟨-⌊-p v⌋,by simp⟩
  intro j
  have same : p (D.left j) ≠ 0 → p (D.right j) ≠ 0 → (D.left j ∈ X ↔ D.right j ∈ X) := by
    intro hl hr
    obtain ⟨ml,nl⟩ := live _ hl
    obtain ⟨mr,nr⟩ := live _ hr
    rcases valid.link j nl nr with eq|edge
    · rw [eq]
    exact ⟨fun h ↦ closed _ h _ mr edge,fun h ↦ closed _ h _ ml (D.G.symm edge)⟩
  have down (v) (h : p v = 0 ∨ v ∈ X) : q v = ⌊p v⌋ := by
    rcases h with h|h <;> simp [q,h]
  have up (v) (h : p v = 0 ∨ v ∉ X) : q v = -(⌊-p v⌋ : ℝ) := by
    rcases h with h|h <;> simp [q,h]
  unfold Atlas.value
  by_cases floor : (p (D.left j) = 0 ∨ D.left j ∈ X) ∧ (p (D.right j) = 0 ∨ D.right j ∈ X)
  · rw [down _ floor.1,down _ floor.2]
    exact floor_preserves _ _
  have ceil : (p (D.left j) = 0 ∨ D.left j ∉ X) ∧ (p (D.right j) = 0 ∨ D.right j ∉ X) := by
    tauto
  rw [up _ ceil.1,up _ ceil.2]
  exact ceil_preserves _ _

theorem balanced : Balanced := by
  intro n k D U F S B valid pres sub stable good killed y hy x within ker
  have onS : On S x := fun i hi ↦ within i (hy i hi)
  have onF : On F x := fun i hi ↦ onS i (fun mem ↦ hi (sub mem))
  obtain ⟨p,real⟩ := (pres x onF).mp ker
  obtain ⟨q,odd,integral,tests⟩ := orient valid stable good real.1
    (fun v hv ↦ killed v hv x p onS real)
  let l := fun i ↦ ⌊x i⌋
  let u := fun i ↦ ⌈x i⌉
  have box : Inside (realGain l) (realGain u) x :=
    fun i ↦ ⟨Int.floor_le _,Int.le_ceil _⟩
  have ok (i) : l i ≤ u i := by
    simpa [realGain] using (box i).1.trans (box i).2
  have pass : D.Passes (realGain l) (realGain u) q :=
    fun j ↦ move (D.z j) l u _ _ ⟨x,box,real.2 j⟩ (tests j)
  obtain ⟨z,bounds,rz⟩ := valid.lattice l u q ok odd integral pass
  refine ⟨z,?_,bounds⟩
  have keep : On F (realGain z) := by
    intro i hi
    have h := bounds i
    simp [l,u,onF i hi] at h
    simp [realGain,le_antisymm h.2 h.1]
  have hz := (pres _ keep).mpr ⟨q,rz⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  exact ((Int.castRingHom ℝ).map_mulVec U z i).trans ((congrFun hz i).trans (Int.cast_zero).symm)

end GroupOptimization.GeneralDeltaIP.Terrain
