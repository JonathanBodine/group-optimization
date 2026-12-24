import TrimodularIP.Algorithm.Margin
import TrimodularIP.Program

/-!
# Bounded grid arithmetic for Lemma 3.1

The floor is implemented by greatest-index selection on an array of
length 64 k^4 + 1. The only arithmetic division here is exact rational
division with a proved nonzero divisor.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin

open GroupSFM.Machine RationalTape

theorem grid_width {k : ℕ} {y : Query k} (h : OnGrid y) :
    (Value.rats y).width ≤ mesh k + mesh k + 4 := by
  apply Value.rats_width
  intro i
  obtain ⟨n,hn,e⟩ := h i
  rw [e]
  have hp : (mesh k : ℚ) ≠ 0 := by exact_mod_cast (mesh_pos (Nat.zero_le i.val |>.trans_lt i.isLt)).ne'
  apply (ratSize_div _ _ hp).trans
  simp only [ratSize, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  have : (1 : ℕ).size = 1 := by decide
  have := Nat.size_le_self n
  have := Nat.size_le_self (mesh k)
  omega

namespace Code

variable {Ω : Type*} {E : Env Ω} {k : Ω → ℕ}

theorem fourth (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .idx (k u ^ 4)) :=
  ((hk.mul hk).mul (hk.mul hk)).congr fun u ↦ by simp [pow_succ,mul_assoc]

theorem epsCode (hk : SP E (fun u ↦ .idx (k u))) (pos : ∀ u, 0 < k u) :
    SP E (fun u ↦ .rat (eps (k u))) := by
  have hf : SP E (fun _ ↦ .rat 4) := (Run.const E 4).castQ.congr fun _ ↦ by norm_num
  exact (Run.oneQ E).divQ (hf.mulQ hk.castQ) fun u ↦ by have := pos u; positivity

theorem etaCode (hk : SP E (fun u ↦ .idx (k u))) (pos : ∀ u, 0 < k u) :
    SP E (fun u ↦ .rat (eta (k u))) := by
  have hf : SP E (fun _ ↦ .rat 4) := (Run.const E 4).castQ.congr fun _ ↦ by norm_num
  simp only [eta,pow_two]
  exact (Run.oneQ E).divQ (hf.mulQ (hk.castQ.mulQ hk.castQ)) fun u ↦ by have := pos u; positivity

theorem clipCode {x : Ω → ℚ} (hx : SP E (fun u ↦ .rat (x u))) :
    SP E (fun u ↦ .rat (clip (x u))) := by
  have z := Run.zeroQ E
  have v := (Run.oneQ E).minQ hx
  exact ((z.leQ v).iteQ v z).congr fun u ↦ by rw [clip,max_def]

theorem floorCode {n : Ω → ℕ} {x : Ω → ℚ} (hn : SP E (fun u ↦ .idx (n u)))
    (hx : SP E (fun u ↦ .rat (x u))) (h : ∀ u, 0 ≤ x u ∧ x u ≤ n u) :
    SP E (fun u ↦ .rat (⌊x u⌋ : ℚ)) := by
  let R := fun u (i : Fin (n u + 1)) ↦ (i.val : ℚ) ≤ x u
  have hex (u) : ∃ i, R u i := ⟨0,by simpa [R] using (h u).1⟩
  have hp := (hn.add (.one E)).selectIndex (R := R) hex
    (fun _ l hi ↦ hi.castQ.leQ (hx.pull l))
  refine hp.castQ.congr fun u ↦ congrArg Value.rat ?_
  have h0 := Int.floor_nonneg.mpr (h u).1
  have h1 : ⌊x u⌋ ≤ (n u : ℤ) := by exact_mod_cast (Int.floor_le (x u)).trans (h u).2
  let j : Fin (n u + 1) := ⟨⌊x u⌋.toNat,by omega⟩
  have hj : (j.val : ℚ) = (⌊x u⌋ : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h0
  apply le_antisymm
  · have ht := Int.le_floor.mpr (show (((pick (hex u)).val : ℤ) : ℚ) ≤ x u by
      simpa using (show ((pick (hex u)).val : ℚ) ≤ x u from pick_spec (hex u)))
    exact_mod_cast ht
  · rw [← hj]
    exact_mod_cast (show j.val ≤ (pick (hex u)).val from le_pick (hex u)
      (show R u j from hj.trans_le (Int.floor_le (x u))))

theorem downCode {x : Ω → ℚ} (hk : SP E (fun u ↦ .idx (k u)))
    (pos : ∀ u, 0 < k u) (hx : SP E (fun u ↦ .rat (x u)))
    (h : ∀ u, 0 ≤ x u ∧ x u ≤ 1) :
    SP E (fun u ↦ .rat (down (k u) (x u))) := by
  have hm : SP E (fun u ↦ .idx (mesh (k u))) := (Run.const E 64).mul (fourth hk)
  have hf := floorCode hm (hm.castQ.mulQ hx) (fun u ↦
    ⟨mul_nonneg (by positivity) (h u).1,mul_le_of_le_one_right (by positivity) (h u).2⟩)
  exact hf.divQ hm.castQ fun u ↦ by exact_mod_cast (mesh_pos (pos u)).ne'

theorem stepCode {a y : ∀ u, Query (k u)}
    (hy : SP E (fun u ↦ .rats (y u))) (ha : SP E (fun u ↦ .rats (a u)))
    (pos : ∀ u, 0 < k u) :
    SP E (fun u ↦ .rats (step (y u) (a u))) := by
  refine hy.len.vector fun D l hi ↦ ?_
  have hv := ((hy.pull l).entry hi).addQ
    (((etaCode hy.len pos).pull l).mulQ ((ha.pull l).entry hi))
  exact downCode (hy.len.pull l) (fun i ↦ pos i.1) (clipCode hv) fun _ ↦ clip_bounds _

end Code
end GroupOptimization.TrimodularIP.Margin
