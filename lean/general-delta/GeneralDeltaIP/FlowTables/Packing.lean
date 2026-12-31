import GeneralDeltaIP.FlowTables.Lift
import GeneralDeltaIP.TrioPath.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain.Reading

variable {s t q : ℕ} {A : Matrix (Fin (s*3)) (Fin t) ℤ}
  {P : Fin s → Path t} (ok : ∀ i, Placed (rows A i) (P i))

private theorem old {p : Path t} {i v a} (h : path p i = some (Fin.succ v,a)) :
    p i = some (v,a) := by
  simp [path] at h
  cases e : p i with
  | none => simp [raised,e,Ne.symm (Fin.succ_ne_zero v)] at h
  | some z => rcases z with ⟨w,b⟩; simp [raised,e] at h; rw [h.2.1,h.2.2]

include ok

private theorem agree {B : Finset (Fin t)} {c : Fin t → Bool}
    (hc : ∀ x y : Stable.Clause.Literal (Fin t), x.1 ∈ B → y.1 ∈ B →
      (physical A).ban x y → (c x.1 == x.2) ≠ (c y.1 == y.2))
    {j k l v a w b} (x : P j k = some (v,a)) (y : P j l = some (w,b))
    (hv : v ∈ B) (hw : w ∈ B) : (c v == a) = (c w == b) := by
  by_cases ne : v = w
  · subst w; rw [(ok j).same x y]
  obtain ⟨r,h⟩ := (ok j).physical x y ne
  have d : unit (v,a) + unit (w,!b) = unit (v,a) - unit (w,b) := by
    rw [sub_eq_add_neg]
    congr 1
    ext z
    cases b <;> by_cases e : z = w <;> simp [unit,Stable.Box.act,e]
  have test := hc (v,a) (w,!b) hv hw (by
    refine ⟨ne,?_⟩
    rw [d]
    rcases h with h|h
    · exact ⟨((Shore.ports s).symm (.inl (j,r)),true),h.symm⟩
    exact ⟨((Shore.ports s).symm (.inl (j,r)),false),h.symm⟩)
  change (c v == a) ≠ (c w == !b) at test
  generalize c v = u at test ⊢
  generalize c w = z at test ⊢
  cases u <;> cases z <;> cases a <;> cases b <;> simp at test ⊢

theorem packed (pack : Stable.Clause.Packing (physical A) q) :
    Tables.pack (fun i ↦ path (P i)) (q+1) := by
  intro m B dis bad
  let s := univ.filter fun i ↦ 0 ∉ B i
  let e := s.orderEmbOfFin rfl
  let b := fun i ↦ univ.filter fun v ↦ Fin.succ v ∈ B (e i)
  have low : s.card ≤ q := by
    apply pack b
    · intro i j ne
      exact disjoint_left.mpr fun v x y ↦ disjoint_left.mp (dis (e.injective.ne ne))
        (mem_filter.mp x).2 (mem_filter.mp y).2
    rintro i ⟨c,h⟩
    have hy : 0 ∉ B (e i) := (mem_filter.mp (s.orderEmbOfFin_mem rfl i)).2
    apply bad (e i)
    refine ⟨Fin.cons false c,?_⟩
    intro j k l v a w d x y hv hw
    cases v using Fin.cases with
    | zero => exact (hy hv).elim
    | succ v =>
      cases w using Fin.cases with
      | zero => exact (hy hw).elim
      | succ w =>
        exact agree ok h (old x) (old y) (mem_filter.mpr ⟨mem_univ _,hv⟩)
          (mem_filter.mpr ⟨mem_univ _,hw⟩)
  have high : (univ \ s).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj ↦ Classical.byContradiction fun ne ↦ ?_
    simp [s] at hi hj
    exact disjoint_left.mp (dis ne) hi hj
  have := card_sdiff_add_card_eq_card (subset_univ s)
  simp only [card_univ,Fintype.card_fin] at this
  omega

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
