import GeneralDeltaIP.FlowOrder.Chain

/-! # A bounded description of successive suffixes in a small cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def Good (T : Trace d) (A X : Finset (Fin n)) := X ⊆ A ∧ T.Suffix A X

theorem bridge {X Y : Finset (Fin n)} (fx : Form d k X) (fy : Form d k Y)
    (sub : Y ⊆ X) (cell : X ⊆ A) (last : T.Suffix A Y)
    (unchanged : ∀ i j, j ∈ T.stream A i → T.x j ∈ X → T.x j ∈ Y) :
    Chain d (k+2) (T.Good A) X Y := by
  refine Chain.fill fx fy ?_ sub
  intro R lo hi
  exact ⟨hi.trans cell,fun i j hj l hl le r ↦ lo (last i j hj l hl le
    (unchanged i j hj (hi r)))⟩

theorem Frame.sweep {s : ℕ → Finset ℕ} {Z : ℕ → Finset (Fin n)}
    (f : T.Frame k a A s Z) (small : T.Small A a) (form : Form d l A)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    Chain d (l+2*k+8) (T.Good A) (T.view k a A s Z) ∅ := by
  by_cases h : (active k s).Nonempty
  · obtain ⟨B,u,g⟩ := f.short.gate h
    have adv := f.advance g small all
    let X := T.view k a A s Z
    let Y := T.view k a A (T.rest B s) (T.update B s Z a)
    have sub : Y ⊆ X := f.substep g
    have cell : X ⊆ A := fun _ h ↦ (mem_inter.mp (mem_sdiff.mp h).1).1
    have strict : Y.card < X.card := by
      obtain ⟨i,hi,b⟩ := g.hit
      have lt := mem_range.mp (mem_filter.mp hi).1
      have j := tip_mem (mem_filter.mp hi).2
      have old := f.sub _ lt j
      exact card_lt_card ⟨sub,fun incl ↦
        (mem_filter.mp ((adv.live i lt _ old).mpr (incl ((f.live i lt _ old).mp j)))).2 b⟩
    have endgame := adv.sweep small form all
    let R := Y ∪ (X \ near d u)
    have fx := f.form form
    have fy := adv.form form
    have fr : Form d (l+2*k+6) R := fy.up.union (fx.diff (near_form u).up)
    have sr : R ⊆ X := union_subset sub sdiff_subset
    refine Chain.join (B := R) (Chain.one fx.up fr.up ⟨cell,f.suffix⟩ sr u ?_) ?_
    · intro v hv
      exact by_contra fun notin ↦ (mem_sdiff.mp hv).2
        (mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,notin⟩))
    refine Chain.join (B := Y)
      (bridge fr fy.up subset_union_left (sr.trans cell) adv.suffix ?_) endgame
    intro i j hj hjr
    have lt := all j (by have := mem_range.mp (mem_filter.mp hj).1; omega)
    rw [(mem_filter.mp hj).2.2] at lt
    rcases mem_union.mp hjr with hy|r
    · exact hy
    have old := (f.live i lt j hj).mpr (mem_sdiff.mp r).1
    have ai : i ∈ active k s := mem_filter.mpr ⟨mem_range.mpr lt,j,old⟩
    exact (adv.live i lt _ hj).mp (mem_filter.mpr ⟨old,
      fun b ↦ (mem_sdiff.mp r).2 (g.close i ai j old b)⟩)
  rw [view,covered,not_nonempty_iff_eq_empty.mp h]
  simp
  exact .refl
termination_by (T.view k a A s Z).card

theorem sweep (small : T.Small A a) (form : Form d l A) (pos : 0 < a)
    (mass : (k:ℚ) * (4*a) < 1/16) (tiny : a ≤ 1/16)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    Chain d (l+2*k+8) (T.Good A) A ∅ := by
  have f := empty_frame small pos mass tiny all
  refine Chain.join (bridge (form.up (l := l+2*k+6)) (f.form form).up ?_
    Subset.rfl f.suffix ?_) (f.sweep small form all)
  · exact fun _ h ↦ (mem_inter.mp (mem_sdiff.mp h).1).1
  intro i j hj _
  have hi := all j (by have := mem_range.mp (mem_filter.mp hj).1; omega)
  rw [(mem_filter.mp hj).2.2] at hi
  exact (f.live i hi j hj).mp hj

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
