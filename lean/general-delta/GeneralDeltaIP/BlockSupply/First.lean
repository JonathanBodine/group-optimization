import GeneralDeltaChallenges.BlockSupply
import GeneralDeltaIP.ActiveTile.Results
import GeneralDeltaIP.MaximalUp.Results
import GeneralDeltaIP.ProfileDegree.Results

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
  {B P : Finset V}

/-- The remaining positive rows witness largeness on the lattice of upsets below B. -/
private theorem below (h : Reward L F) {r n : ℕ} (large : Large L F (r+n+1))
    (size : P.card ≤ n) (hit : ∀ X ∈ rows L F, Disjoint X P → X ⊆ B) :
    let D := B.powerset.filter (Up (rows L F))
    Reward D F ∧ Large D F r := by
  let D := B.powerset.filter (Up (rows L F))
  have mem (X : Finset V) : X ∈ D ↔ X ⊆ B ∧ Up (rows L F) X := by
    simp only [D, mem_filter, mem_powerset]
  refine ⟨⟨(mem _).mpr ⟨empty_subset _, by simp [Up]⟩, ?_, ?_, h.zero, ?_⟩, ?_⟩
  · intro X Y hx hy
    obtain ⟨subX, upX⟩ := (mem X).mp hx
    obtain ⟨subY, upY⟩ := (mem Y).mp hy
    exact (mem _).mpr ⟨union_subset subX subY, upX.union upY⟩
  · intro X Y hx hy
    obtain ⟨subX, upX⟩ := (mem X).mp hx
    exact (mem _).mpr ⟨inter_subset_left.trans subX, upX.inter ((mem Y).mp hy).2⟩
  · intro X Y hx hy
    exact h.sup (h.up_mem ((mem X).mp hx).2) (h.up_mem ((mem Y).mp hy).2)
  intro Z hz
  obtain ⟨S, hs, free, pos⟩ := large (Z ∪ P) ((card_union_le _ _).trans_lt (by omega))
  obtain ⟨X, hx, sub⟩ := exists_row hs pos
  have xz := free.mono sub (subset_union_left : Z ⊆ Z ∪ P)
  have xp := free.mono sub (subset_union_right : P ⊆ Z ∪ P)
  exact ⟨X, (mem X).mpr ⟨hit X hx xp, up_of_mem hx⟩, xz, (mem_rows.mp hx).2.1⟩

theorem firstBlock : FirstBlock := by
  rintro K G _ _ _ _ d e ⟨r, escape⟩
  obtain ⟨n, select⟩ := maximalUp (K × G) (max (d+1) e)
  let C := n + ((d+1)^2 + (d+1))
  refine ⟨r+n+1, C, Nat.succ_pos _, ?_⟩
  intro V _ _ L F M f g a h pos cap df dg fix large
  have deg := (df.weaken (le_max_left _ e)).pair (dg.weaken (le_max_right (d+1) _))
  obtain ⟨B, P, up, values, score, size, hit⟩ := select h pos.le cap deg
  rcases profileDegree up df with ⟨f', deg', law⟩ | ⟨S, J, us, sub, js, card, inc, nz⟩
  · obtain ⟨reward, many⟩ := below h large size hit
    refine (escape reward deg' dg (a := a) ⟨?_, ?_⟩ many).elim
    · rw [law _ (by simp [Up]) (empty_subset _)]
      exact fix.diff
    intro X hx positive same
    obtain ⟨xb, ux⟩ := mem_filter.mp hx
    rw [law X ux (mem_powerset.mp xb)]
    exact fix.rule X (h.up_mem ux) positive same
  obtain ⟨t, good, offers⟩ := activeTile h pos.le cap df up us sub js card inc nz
  have value : -(C : ℚ) * M ≤ F B :=
    (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (Nat.le_add_right _ _))) pos.le).trans score
  refine ⟨B, fun _ ↦ t, h.up_mem up, congrArg Prod.fst values, congrArg Prod.snd values,
    value, fun i j ne ↦ (ne (Subsingleton.elim i j)).elim, fun _ ↦ good, ?_⟩
  intro _ A
  refine ⟨(offers A).1, le_trans ?_ (offers A).2⟩
  unfold C
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow]
  linarith only [score]

end GroupOptimization.GeneralDeltaIP.PolyHit
