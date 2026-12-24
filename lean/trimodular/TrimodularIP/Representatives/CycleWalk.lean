import TrimodularIP.Representatives.SignedCycle
import TrimodularIP.Representatives.ApartColumns

/-! # A shortest contradictory walk gives the forbidden minor of Lemma 4.6 -/

noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {κ : Type} {E : κ → κ → ℤ → Prop} {n : ℕ} {v : ℕ → κ} {w : ℕ → ℤ}

theorem Shortest.simple (h : Shortest E n v w) (hs : SignedEdges E) :
    Injective (fun i : Fin n ↦ v i.val) := by
  have step (i j : Fin n) (hl : i ≤ j) (he : v i.val = v j.val) : i = j := by
    have hp : Walk E 0 (v i.val) (w i.val) (v j.val) (w i.val) := by
      rw [← he]
      exact Walk.refl E _ (h.sign i.val i.isLt.le)
    have := h.distance hs (show i.val ≤ j.val from hl) j.isLt.le
      (by omega) hp (h.sign i.val i.isLt.le)
    exact Fin.ext (by omega)
  intro i j he
  rcases le_total i j with hl|hl
  · exact step i j hl he
  exact (step j i hl he.symm).symm

theorem Shortest.around (h : Shortest E n v w) (i : Fin n) :
    v (finRotate n i).val = v (i.val + 1) := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    by_cases hi : i = Fin.last k
    · subst i
      rw [finRotate_last, Fin.val_last]
      exact h.closed.symm
    rw [coe_finRotate_of_ne_last hi]

/-- The edge signs telescope to the reversal of the initial sign. -/
theorem Shortest.edgeProduct (h : Shortest E n v w) :
    (∏ i : Fin n, w i.val * w (i.val + 1)) = -1 := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (∏ i ∈ range m, w i * w (i + 1)) = w 0 * w m := by
    induction m with
    | zero => rw [range_zero,prod_empty,(h.sign 0 hm).sq]
    | succ k ih =>
      rw [prod_range_succ,ih (by omega),mul_assoc,← mul_assoc (w k),
        (h.sign k (by omega)).sq,one_mul]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ w i * w (i+1)),aux n le_rfl,
    h.opposite,mul_neg,(h.sign 0 (Nat.zero_le _)).sq]

variable {ι : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ}

/-- Step 2. Each edge column has exactly the two nonzero evaluations
specified by its witness. -/
theorem Shortest.witnessDet (h : Shortest (PairEdge V F) n v w)
    (hg : UnitSpace (graph V F)) (Q : Fin n → ι → ℤ)
    (hq : ∀ i, Witness V F (v i.val) (v (i.val+1)) (w i.val * w (i.val+1)) (Q i))
    (hm : ∀ i, markCount F (Q i) ≤ 2) :
    |(Matrix.of fun i j : Fin n ↦ F (v i.val) ⬝ᵥ Q j).det| = 2 := by
  refine SignedCycle.determinantTwo _ h.pos ?_ ?_ ?_ ?_ ?_
  · intro he
    let j : Fin n := ⟨0,h.pos⟩
    have hr := h.around j
    rw [← he,Equiv.Perm.one_apply] at hr
    exact (hq j).distinct hr
  · intro i j hi hj
    have inj := h.simple (pair_signed hg)
    refine markCount_other (hq j).distinct (hq j).left (hq j).right (hm j)
      (fun he ↦ hi (inj he)) ?_
    rw [← h.around j]
    exact fun he ↦ hj (inj he)
  · intro i
    exact formSign hg (hq i).circ (hq i).left
  · intro i
    rw [of_apply,h.around]
    exact formSign hg (hq i).circ (hq i).right
  · refine Eq.trans (prod_congr rfl fun i _ ↦ ?_) h.edgeProduct
    simp only [of_apply,h.around]
    exact (hq i).ratio.symm

/-- The manuscript proof of Step 2 gives the same consistency statement
as `balancedSigns`, without using the half-row rounding argument. -/
theorem balancedSignsByMinor {p : ℕ} {h : ι → ℤ} {B : Set ι}
    (hv : UnitSpace V) (hw : Working V p h)
    (hc : ExchangeControl V F p h) (hb : Balanced V p h B) :
    ∃ σ, SolvesSigns (PairEdge (inside V B) F) σ := by
  let U := inside V B
  have hu := unit_inside hv B
  have hg := unit_graph_inside hc.graphTU B
  by_contra hbad
  obtain ⟨k,a,b,hh⟩ := (pair_signed hg).shortest hbad
  choose Q hQ using (fun i : Fin k ↦ hh.step i.val i.isLt)
  have hm (i : Fin k) : markCount F (Q i) ≤ 2 := by
    have hq := (hQ i).circ
    exact hc.neutral_bound (circuit_inside hq) (hb _ (circuit_inside hq).elementary.mem
      (by simpa using (mem_inside.mp hq.elementary.mem).2))
  have ha : Apart U (univ.image Q) := by
    intro q hq r hr hne i hi j hj hji
    obtain ⟨l,_,rfl⟩ := mem_image.mp hq
    obtain ⟨m,_,rfl⟩ := mem_image.mp hr
    have eq := piece_eq hu hji
    have e1 := (hQ l).restrict (circuit_piece (hQ l).circ hi)
    have e2 := (hQ m).restrict (circuit_piece (hQ m).circ hj)
    rw [← eq] at e2
    have hne' : l.val ≠ m.val := fun e ↦ hne (congrArg Q (Fin.ext e))
    rcases lt_or_gt_of_ne hne' with hlt|hlt
    · exact hh.separate hg (hw.clique hv hc hb i) hlt m.isLt ⟨_,e1⟩ ⟨_,e2⟩
    exact hh.separate hg (hw.clique hv hc hb i) hlt l.isLt ⟨_,e2⟩ ⟨_,e1⟩
  have hle := apartColumns hu hg Q (fun i ↦ (hQ i).circ) ha (fun i ↦ a i.val)
  rw [hh.witnessDet hg Q hQ hm] at hle
  exact (by decide : ¬ (2 : ℤ) ≤ 1) hle

end GroupOptimization.TrimodularIP.Representatives
