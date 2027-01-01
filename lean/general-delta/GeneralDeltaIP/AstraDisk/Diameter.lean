import GeneralDeltaIP.AstraDisk.SegmentInterval
import GeneralDeltaChallenges.AstraDiskCrossParity

/-! # A nonendpoint of a segment has both antipodal directions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma opposite (hz : z ∈ seg x y) (hx : x ≠ z) (hy : y ≠ z) :
    unitDir (x-z) = - unitDir (y-z) := by
  rw [seg,segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have pos := ht.1.lt_of_ne (by rintro rfl; simp at hx)
  have lt := ht.2.lt_of_ne (by rintro rfl; simp at hy)
  rw [AffineMap.lineMap_apply_module',
    show x - (t • (y - x) + x) = -(t • (y - x)) from by abel,
    show y - (t • (y - x) + x) = (1-t) • (y - x) from by rw [sub_smul,one_smul]; abel]
  have en : ∀ v : Plane, unitDir (-v) = -unitDir v := by intro v; simp [unitDir]
  rw [en]
  exact congrArg Neg.neg ((Schoenflies.dir_smul_pos pos (y-x)).trans
    (Schoenflies.dir_smul_pos (sub_pos.mpr lt) (y-x)).symm)

lemma diameter (hs : S.Finite) (hx : x ∈ carrier S) (off : x ∉ tips S)
    (pair : directions (carrier S) x = {d,w}) : w = -d := by
  obtain ⟨⟨a,b⟩,hab,hx⟩ := mem_iUnion₂.mp hx
  have ha : a ≠ x := fun e ↦ off (.inl ⟨_,hab,e⟩)
  have hb : b ≠ x := fun e ↦ off (.inr ⟨_,hab,e⟩)
  have ma : unitDir (a-x) ∈ directions (carrier S) x := by
    rw [directions_eq hs]
    exact ⟨_,hab,hx,.inl ⟨ha,rfl⟩⟩
  have mb : unitDir (b-x) ∈ directions (carrier S) x := by
    rw [directions_eq hs]
    exact ⟨_,hab,hx,.inr ⟨hb,rfl⟩⟩
  have ne : unitDir (a-x) ≠ unitDir (b-x) := by
    intro e
    have h0 := (opposite hx ha hb).symm.trans e
    have nz : unitDir (b-x) ≠ 0 := Schoenflies.Plane.dir_ne_zero (sub_ne_zero.mpr hb)
    apply nz
    ext i
    have eq := congrArg (fun v : Plane ↦ v i) h0
    simp only [PiLp.neg_apply] at eq
    simp
    linarith
  simp only [pair,mem_insert_iff,mem_singleton_iff] at ma mb
  rcases ma with a'|a' <;> rcases mb with b'|b'
  · exact (ne (a'.trans b'.symm)).elim
  · rw [← a',← b',opposite hx ha hb,neg_neg]
  · rw [← a',← b',opposite hx ha hb]
  exact (ne (a'.trans b'.symm)).elim

lemma wedge.notBoth (h : y ∈ wedge x d (-d) r) (h' : z ∈ wedge x d (-d) r)
    (neg : z - x = -(y - x)) : False := by
  have hy : y - x ∈ Schoenflies.Plane.arcCCW d (-d) := h.1
  have hz : z - x ∈ Schoenflies.Plane.arcCCW d (-d) := h'.1
  rw [Schoenflies.Plane.arcCCW_neg] at hy hz
  have eq : Schoenflies.Plane.det d (z - x) = -Schoenflies.Plane.det d (y - x) := by
    rw [neg]
    simp [Schoenflies.Plane.det]
    ring
  simp only [mem_ofPred_eq,eq] at hy hz
  exact (neg_pos.mp hz).not_ge hy.le

end GroupOptimization.GeneralDeltaIP.Astra.Disk
