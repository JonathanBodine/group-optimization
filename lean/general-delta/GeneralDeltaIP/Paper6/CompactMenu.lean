import GeneralDeltaIP.Paper6.CompactSymmetry
import GeneralDeltaIP.Paper6.CompactRows

/-! # Exchange survives a single uniform Frank–Tardos reduction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Compact

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {k g m : ℕ}

def reprice (T : Menu G) (a : Fin T.size) (p : Fin T.size → ℤ) : Menu G where
  size := T.size
  q i := T.q i - T.q a
  h := T.h
  c := p
  valid i := Tables.plane_sub (T.valid i) (T.valid a)
  distinct := by
    intro i j h
    obtain ⟨x,y⟩ := Prod.mk.inj h
    exact T.distinct (Prod.ext (sub_left_inj.mp x) y)

theorem exchange [Fintype G] {T : Menu G} (ex : T.Exchange) (ord : Fintype.card G ≤ g)
    (size : 3*T.size + 1 ≤ m) (a : Fin T.size) (w v : Fin k → ℤ)
    (tests : Preserves w v (bound (27*g) m))
    (code : Fin T.size → Fin k) (read : ∀ j, w (code j) = T.c j) :
    (reprice T a (fun j ↦ dilation (27*g) m * v (code j))).Exchange := by
  apply as_exchange
  intro i j
  change Fin T.size at i j
  obtain ⟨d,⟨P⟩⟩ := schedule ex i j
  let H := P.packed
  obtain ⟨f,ok⟩ := H.coded ord
  obtain ⟨x,z,hz,cost,sub⟩ := H.average f ok
  choose b qb hb cb using sub
  have last : b univ = j := by
    apply T.distinct
    refine Prod.ext ?_ ?_
    · change T.q (b univ) = T.q j
      rw [qb,H.keys,add_sub_cancel]
    change T.h (b univ) = T.h j
    rw [hb,H.gain,add_sub_cancel]
  obtain ⟨y,total,prices⟩ := change_prices f w v ((P.short ex).trans size)
    (by omega) tests (code i) (code j) (code ∘ b) (congrArg code last)
    x z hz (by simpa only [read] using cost) (by simpa only [Function.comp_apply,read] using cb)
  refine ⟨P.Slots,inferInstance,⟨H.q,H.h,fun l ↦ y (f l),?_,H.gain,?_,?_,?_⟩⟩
  · simp only [reprice,H.keys,sub_sub_sub_cancel_right]
  · rw [total,mul_sub]; rfl
  · intro l
    simp only [reprice,sub_sub_sub_cancel_right]
    exact H.good l
  intro S
  refine ⟨b S,?_,hb S,?_⟩
  · change T.q (b S) - T.q a = T.q i - T.q a + ∑ l ∈ S, H.q l
    rw [qb]; abel
  simpa only [reprice,Function.comp_apply,mul_sub,sub_le_iff_le_add'] using prices S

end GroupOptimization.GeneralDeltaIP.Paper.S6.Compact
