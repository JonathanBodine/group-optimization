import GeneralDeltaIP.BlockSupply.Join
import GeneralDeltaIP.ShrinkStock.Results

/-! # Shrinking the old blocks against a low-loss anchor from the next scale -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}
variable {R : ℚ} {E : ℕ}

def damage (d m C E : ℕ) : ℕ :=
  C + tax d * ((m+1)*(C+1) + C + E + 2)

private theorem damage_bound (hR : 0 ≤ R) (hm : 0 < M) (hmr : M ≤ R)
    (hb : b = ((C:ℚ)+1)*M) (hB : M-b ≤ F B) (hS : -(E:ℚ)*R ≤ F S)
    (hi : F B + F S ≤ F (B ∩ S) + F (B ∪ S)) (hu : F (B ∪ S) ≤ R)
    {a : ℚ} (ha : a ≤ (m:ℚ)*b + (M - F (B ∩ S))) :
    -(damage d m C E:ℚ)*R ≤ M - (tax d:ℚ)*(a+b) := by
  have hc : (C:ℚ)*M ≤ C*R := mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg _)
  have hc' : b ≤ (C+1:ℚ)*R := hb.le.trans
    (mul_le_mul_of_nonneg_left hmr (by positivity))
  have he : a+b ≤ (((m:ℚ)+1)*(C+1)+C+E+2)*R := by
    linarith [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg m)]
  unfold damage
  push_cast
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (tax d)),
    mul_nonneg (Nat.cast_nonneg C) hR]

theorem oldStock (hr : Reward L F) (hR : 0 ≤ R) (hbound : ∀ X ∈ L, F X ≤ R)
    (hm : 0 < M) (hmr : M ≤ R) (hM : ∀ X ∈ delete L Z, F X ≤ M)
    (hb : b = ((C:ℚ)+1)*M) (hf : Degree d f)
    (hs : Stock (delete L Z) F f g B T (M-b)) (E : ℕ) :
    ∃ P : Finset V, P.card ≤ m*d ∧
      ∀ S ∈ L, Disjoint S P → -(E:ℚ)*R ≤ F S →
        ∃ T' : Fin m → Tile V (Fin d),
          Stock L F f g B T' (-(damage d m C E:ℚ)*R) ∧ ∀ i, Disjoint (T' i).whole S := by
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨P,hP,shrink⟩ := shrinkStock (hr.restrict Z) hM hb0 hf hs
  refine ⟨P,hP,?_⟩
  intro S hS hsp hv
  have hB := (mem_delete.mp hs.mem).1
  obtain ⟨u,h,hn,hc,hsplit,hgood,hfree,ho⟩ :=
    shrink (B ∩ S) (inside_delete hr hs.mem hS) (hsp.mono_left inter_subset_right)
  rw [inter_left_idem] at hc
  refine ⟨u, ⟨hB, hs.primary, hs.second, ?_, hsplit, hgood, ?_⟩, ?_⟩
  · have hle : (C:ℚ) ≤ damage d m C E := by exact_mod_cast Nat.le_add_right _ _
    linarith [hs.value, mul_le_mul_of_nonneg_right hle hR,
      mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg C)]
  · intro i A
    obtain ⟨hx, hz⟩ := ho i A
    have hi := single_le_sum (f := h) (fun j _ => hn j) (mem_univ i)
    exact ⟨(mem_delete.mp hx).1, (damage_bound hR hm hmr hb hs.value hv (hr.sup hB hS)
      (hbound _ (hr.union hB hS)) (hi.trans hc)).trans hz⟩
  intro i
  exact disjoint_left.mpr fun x hx hxs =>
    disjoint_left.mp (hfree i) hx (mem_inter.mpr ⟨(hgood i).sub hx,hxs⟩)

end GroupOptimization.GeneralDeltaIP.PolyHit
