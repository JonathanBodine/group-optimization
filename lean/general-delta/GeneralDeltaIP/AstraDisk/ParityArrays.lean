import GeneralDeltaChallenges.AstraDiskPacking
import GeneralDeltaIP.Paper3.WallPack

/-! # WallPack test arrays with independent parity control (adapted from Paper3.WallArrays) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

namespace Packing

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks Paper.S3
open scoped Classical

def ManyArrays : Prop :=
  ∀ n p g d : ℕ, 3 ≤ g → g%2 = 1 → ∃ l, ∀ h t, 1 ≤ t → t+l < h →
    ∃ (w : ℕ) (x : Fin p → ℕ) (y : Fin (n+1) → Fin p → ℕ),
      (∀ i, Even (x i + d)) ∧ (∀ k j, Even (y k j + d)) ∧
      (∀ k, ShortTestArray h g d t l w x (y k)) ∧ ∀ k m, k < m → ∀ i j, y k i + w < y m j

def DirectFindTest : Prop :=
  ∀ {M V : Type} [Fintype M] (a b : M → V) (X : Set M) (h g : ℕ)
    (W : Drawing a b X h) (D : Set V) (p d t l w : ℕ) (x y : Fin p → ℕ),
    (∀ i, Even (x i + d)) → (∀ i, Even (y i + d)) →
    ¬ CliqueModel a b p → Secure W (patch W t t l) D d →
    t+l < h → ShortTestArray h g d t l w x y →
      ∃ (i : Fin p) (R : Drawing a b X g), Good W R D ∧ (∃ u v, Even u ∧ Even v ∧ Aligned W R u v) ∧
        Set.range R.nodes ⊆ patch W t t l ∧
        ∀ z, W.nodes z ∈ Set.range R.nodes → y i < row (owner W.d z) ∧
          row (owner W.d z) ≤ y i + w

section

/-- Even stride keeps every translation parity-preserving. Each array
uses its own block of row positions in the same progression. -/
theorem manyArrays : ManyArrays := by
  intro n p g d high odd
  let s := g+d+14
  let w := 2*(g+d+12)
  let l := 3+2*(s*((n+1)*p))
  refine ⟨l, ?_⟩
  intro h t pos space
  let axis (k : Fin (n+1)) (i : Fin p) := t+2+(t+d)%2+2*(s*(k.val*p+i.val))
  have lineup (k : Fin (n+1)) : Lineup (axis k) w := by
    constructor
    · intro i j lt
      have le := Nat.mul_le_mul_left s
        (show k.val*p+i.val+1 ≤ k.val*p+j.val by omega)
      rw [Nat.mul_succ] at le
      unfold axis w
      dsimp [s] at le ⊢
      omega
    intro i j next
    unfold axis w
    rw [← next, ← Nat.add_assoc (k.val*p) i.val, Nat.mul_succ]
    dsimp [s]
    omega
  have cover (k : Fin (n+1)) (i : Fin p) :
      t+2 ≤ axis k i ∧ axis k i + w + 4 ≤ t + l := by
    have offset := Nat.mul_le_mul_right p (show k.val+1 ≤ n+1 by omega)
    rw [Nat.succ_mul] at offset
    have le := Nat.mul_le_mul_left s (show k.val*p+i.val+1 ≤ (n+1)*p by omega)
    rw [Nat.mul_succ] at le
    unfold axis w l
    dsimp [s] at le ⊢
    omega
  have even (k i) : Even (axis k i + d) := by
    rw [Nat.even_iff]
    unfold axis
    omega
  refine ⟨w, axis 0, axis, even _, even, ?_, ?_⟩
  · intro k
    refine ⟨lineup 0, lineup k, ?_, ?_, ?_⟩
    · intro r c
      obtain ⟨xl, xr⟩ := cover 0 c
      obtain ⟨yt, yb⟩ := cover k r
      refine ⟨⟨by omega, by omega, by omega, by omega, by unfold w; omega⟩,
        le_rfl, le_rfl, ?_, ?_, ?_, high, odd⟩
      · unfold w
        omega
      · unfold w
        omega
      unfold axis
      omega
    · intro c
      have := cover 0 c
      omega
    intro r
    have := cover k r
    omega
  intro k m km i j
  have offset := Nat.mul_le_mul_right p (show k.val+1 ≤ m.val by omega)
  rw [Nat.succ_mul] at offset
  have le := Nat.mul_le_mul_left s (show k.val*p+i.val+1 ≤ m.val*p+j.val by omega)
  rw [Nat.mul_succ] at le
  unfold axis w
  dsimp [s] at le ⊢
  omega

end

section

open Tracks

theorem directFindTest_of_array (crossing : ShortBadTile) (exclude : DirectTiledClique) : DirectFindTest := by
  intro M V _ a b X h g W D p d t l w x y ex ey lacks secure room arr
  have place (k : Requests p) :
      ∃ R : Drawing a b X g, Aligned W R (x k.2 + 8 + d) (y k.1 + 8 + d) := by
    have fit := arr.fits k.1 k.2
    have bx := fit.bigX
    have by' := fit.bigY
    have cx := arr.coverX k.2
    have cy := arr.coverY k.1
    exact shortTranslate a b X h W g _ _ fit.high fit.odd (by omega) (by omega) (by omega)
      (by omega) fit.parity
  choose R aligned using place
  have bounds (k : Requests p) (z : Tracks.Mark W.d)
      (hz : W.nodes z ∈ Set.range (R k).nodes) :
      x k.2 + d < col (owner W.d z) ∧ col (owner W.d z) ≤ x k.2 + w ∧
      y k.1 + d < row (owner W.d z) ∧ row (owner W.d z) ≤ y k.1 + w := by
    have inside := (coordinates a b X h g _ _ W (R k) (aligned k)).2.1 hz
    rw [patchRead] at inside
    have bx := (arr.fits k.1 k.2).bigX
    have by' := (arr.fits k.1 k.2).bigY
    omega
  have covered (k : Requests p) : Set.range (R k).nodes ⊆ patch W t t l := by
    intro v hv
    obtain ⟨z, rfl⟩ := (aligned k).sub hv
    have bnd := bounds k z hv
    have cx := arr.coverX k.2
    have cy := arr.coverY k.1
    rw [patchRead]
    omega
  by_cases some : ∃ k, Good W (R k) D
  · obtain ⟨k, good⟩ := some
    refine ⟨k.1, R k, good, ⟨_,_,?_,?_,aligned k⟩, covered k, ?_⟩
    · rw [add_right_comm]; exact Even.add (ex k.2) (by decide : Even 8)
    · rw [add_right_comm]; exact Even.add (ey k.1) (by decide : Even 8)
    intro z hz
    have := bounds k z hz
    omega
  let E (k : Requests p) := vents W D (Set.range (R k).nodes)
  exfalso
  apply lacks
  apply exclude a b X h W p w x y E arr.horizontal arr.vertical
  · intro i j diff
    apply ventGap a b X h W _ D _ _ d secure (covered i) (covered j) (aligned i).sub (aligned j).sub
    intro u v hu hv near
    obtain ⟨ui, ui', vi, vi'⟩ := bounds i u hu
    obtain ⟨uj, uj', vj, vj'⟩ := bounds j v hv
    exact diff (Prod.ext (directSameLine arr.vertical vi vi' vj vj' near.2)
      (directSameLine arr.horizontal ui ui' uj uj' near.1))
  intro k
  have cx := arr.coverX k.2
  have cy := arr.coverY k.1
  have fit := arr.fits k.1 k.2
  exact ⟨fit.toSquare, by omega, by omega, crossing a b X h g W (R k) _ D d _ _ _ _ _
    fit (aligned k) secure (covered k) (fun good ↦ some ⟨k, good⟩)⟩

end

theorem directFindTest : DirectFindTest := directFindTest_of_array shortBadTile directTiledClique

end Packing

end GroupOptimization.GeneralDeltaIP.Astra.Disk
