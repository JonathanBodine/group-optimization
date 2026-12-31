import GeneralDeltaIP.FlowScalar.Counts

/-! # Three consecutive blocks force the tropical Plücker relations -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

open Finset ResiduePatterns FlowPrivate

private def shifted (u : Triple) (a b : Fin 3) : Triple := fun i ↦ u i + unit a i + unit b i

variable (L : Layout) {X : Finset ℕ} {a b : ℕ}

private theorem pair_key (lt : a < b) (na : a ∉ X) (nb : b ∉ X) :
    L.key (addPair X a b) = shifted (L.key X) (L.block a) (L.block b) := by
  funext i
  rw [key_sum,addPair,sum_insert (by simp [lt.ne,na]),sum_insert nb,
    shifted,key_sum]
  ring

private theorem shift_interlace (u : Triple) (a b c d : Fin 3)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    Ports.Between (shifted u a b) (shifted u c d) (shifted u a c) ∧
    Ports.Between (shifted u a d) (shifted u b c) (shifted u a c) := by
  constructor <;> intro i <;> simp only [shifted,unit] <;> split_ifs <;> omega

theorem Fits.plucker {G : Type} [AddCommGroup G] {L : Layout} {T : Menu G}
    (f : L.Fits T) (h : T.Exchange) : Plucker L.p L.m L.val := by
  intro X a b c d q
  have ab := L.block_mono q.ab.le
  have bc := L.block_mono q.bc.le
  have cd := L.block_mono q.cd.le
  have keyAB := L.pair_key q.ab q.na q.nb
  have keyCD := L.pair_key q.cd q.nc q.nd
  have keyAC := L.pair_key (q.ab.trans q.bc) q.na q.nc
  have keyBD := L.pair_key (q.bc.trans q.cd) q.nb q.nd
  have keyBC := L.pair_key q.bc q.nb q.nc
  have keyAD := L.pair_key (q.ab.trans (q.bc.trans q.cd)) q.na q.nd
  have u := f.admits q.ac
  have v := f.admits q.left
  have w := f.admits q.right
  have x := f.admits q.mid
  have y := f.admits q.ad
  rw [keyAC] at u
  rw [keyAB] at v
  rw [keyCD] at w
  rw [keyBC] at x
  rw [keyAD] at y
  have between := shift_interlace (L.key X) _ _ _ _ ab bc cd
  unfold val
  rw [keyAB,keyCD,keyAC,keyBD,keyBC,keyAD]
  refine le_antisymm (le_min ?_ ?_) ?_
  · have bound := f.interpolate h v w u.1 between.1
    convert bound using 2
    congr 1
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,shifted]
    ring
  · have bound := f.interpolate h y x u.1 between.2
    convert bound using 2
    congr 1
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,shifted]
    ring
  have repeatBlock : L.block a = L.block b ∨ L.block b = L.block c ∨ L.block c = L.block d := by
    omega
  rcases repeatBlock with eq | eq | eq
  · rw [eq,add_comm (L.C (shifted (L.key X) (L.block b) (L.block d)))]
    exact min_le_right _ _
  · rw [eq]
    exact min_le_left _ _
  rw [eq]
  exact min_le_right _ _

end GroupOptimization.GeneralDeltaIP.FlowScalar.Layout
