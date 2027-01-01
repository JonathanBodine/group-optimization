import GeneralDeltaIP.Paper6.PlanarLayout

/-! # Deriving the three-block Plücker equations directly from the roots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


variable {G : Type} [AddCommGroup G] {T : Menu G}
  {R : ℕ} {lo hi : Triple} {C : Triple → ℤ} {L : Layout}

def shift (u : Triple) (a b : Fin 3) : Triple := u + unit a + unit b

theorem symmetry (u : Triple) (a b : Fin 3) : shift u a b = shift u b a := by
  unfold shift; abel

theorem pair_key (L : Layout) {X : Finset ℕ} {a b : ℕ} (lt : a < b)
    (na : a ∉ X) (nb : b ∉ X) :
    L.key (addPair X a b) = shift (L.key X) (L.block a) (L.block b) := by
  funext i
  rw [Layout.key_sum,addPair,sum_insert (by simp [lt.ne,na]),sum_insert nb]
  simp only [shift,Pi.add_apply,Layout.key_sum]
  ring

theorem transfer {a b : Fin 3} (ne : a ≠ b) : Tables.root (unit a - unit b) := by
  refine ⟨fun eq ↦ ?_,?_,?_⟩
  · have x := congrFun eq a
    simp [unit,ne.symm] at x
  · fin_cases a <;> fin_cases b <;> simp [W,unit]
  intro i
  simp only [Pi.sub_apply,unit]
  split_ifs <;> norm_num

theorem dot (a b : Fin 3) : unit a ⬝ᵥ unit b = if a = b then 1 else 0 := by
  simp [dotProduct,unit]

theorem swap (h : Tables.RootInequalities lo hi C) (u : Triple) (a b c d : Fin 3)
    (rep : a = b ∨ c = d ∨ a = d ∨ b = c)
    (x : Tables.Box lo hi (shift u a b)) (y : Tables.Box lo hi (shift u c d)) :
    C (shift u a c) + C (shift u b d) ≤ C (shift u a b) + C (shift u c d) := by
  by_cases ad : a = d
  · subst d
    rw [symmetry u b a,symmetry u c a,add_comm]
  by_cases bc : b = c
  · subst c
    exact le_rfl
  have ok : unit c - unit b = unit d - unit a ∨
      (unit c - unit b) ⬝ᵥ (unit d - unit a) = 1 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dot,dot,dot,dot]
    rcases rep with eq|eq|eq|eq
    · subst a
      by_cases e : c = d
      · exact .inl (by rw [e])
      simp [(Ne.symm bc),ad,e]
    · subst d
      by_cases e : b = a
      · exact .inl (by rw [e])
      simp [bc,(Ne.symm ad),e]
    · contradiction
    contradiction
  have z : shift u a b + (unit c - unit b) = shift u a c := by unfold shift; abel
  have w : shift u a b + (unit d - unit a) = shift u b d := by unfold shift; abel
  have t : shift u a b + (unit c - unit b) + (unit d - unit a) = shift u c d := by
    unfold shift; abel
  have le := (h _ _ _ (transfer (Ne.symm bc)) (transfer (Ne.symm ad)) ok x (t.symm ▸ y)).2.2
  rw [z,w] at le
  rw [z] at t
  rwa [t] at le

theorem plucker (fit : L.Fits T) (sub : ∀ q, L.inside q → Tables.Box lo hi q)
    (roots : Tables.RootInequalities lo hi L.C) : Plucker L.p L.m L.val := by
  intro X a b c d q
  have ab := L.block_mono q.ab.le
  have bc := L.block_mono q.bc.le
  have cd := L.block_mono q.cd.le
  have keyAB := pair_key L q.ab q.na q.nb
  have keyCD := pair_key L q.cd q.nc q.nd
  have keyAC := pair_key L (q.ab.trans q.bc) q.na q.nc
  have keyBD := pair_key L (q.bc.trans q.cd) q.nb q.nd
  have keyBC := pair_key L q.bc q.nb q.nc
  have keyAD := pair_key L (q.ab.trans (q.bc.trans q.cd)) q.na q.nd
  have v := sub _ (fit.admits q.left)
  have w := sub _ (fit.admits q.right)
  have x := sub _ (fit.admits q.mid)
  have y := sub _ (fit.admits q.ad)
  rw [keyAB] at v
  rw [keyCD] at w
  rw [keyBC] at x
  rw [keyAD] at y
  have rep : L.block a = L.block b ∨ L.block b = L.block c ∨ L.block c = L.block d := by omega
  unfold Layout.val
  rw [keyAB,keyCD,keyAC,keyBD,keyBC,keyAD]
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact swap roots _ _ _ _ _ (by tauto) v w
  · rw [symmetry _ (L.block b) (L.block d),symmetry _ (L.block b) (L.block c)]
    rw [symmetry _ (L.block b) (L.block c)] at x
    exact swap roots _ _ _ _ _ (by grind) y x
  rcases rep with eq | eq | eq
  · rw [eq,add_comm (L.C (shift (L.key X) (L.block b) (L.block d)))]
    exact min_le_right _ _
  · rw [eq]
    exact min_le_left _ _
  rw [eq]
  exact min_le_right _ _

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
