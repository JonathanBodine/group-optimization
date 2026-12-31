import GeneralDeltaIP.FlowEquality.Loss

/-! # A common space accounts for all active off-diagonal coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {w : ℕ} {f : I → Dart V}
  {τ : Terminals V w} {X Y : Finset V} {s : Fn V I} {d : Var V I}

omit [Fintype I] in
private theorem reach_hole (τ : Terminals V w) (i) :
    Arrives f (univ.image τ) X (mate (hole τ i)) := by
  rw [hole,mate_twice]
  exact arrived (mem_image_of_mem _ (mem_univ _))

private theorem approx (cut : Isolated f (univ.image τ) X Y) (varies : Varies f Y d)
    (ds : d s = 0) (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1) :
    ∃ W : Submodule (Fn V I) (Port w → Fn V I), finrank (Fn V I) W ≤ 8*X.card ∧
      ∀ y, Arrives f (univ.image τ) X (mate y) →
        ((expose τ (inv f c) s).map d).col y ∈ W := by
  let A := expose τ (inv f c) s
  let B := expose τ (inv f (trim f X c)) s
  refine ⟨space ((A-B).map d),(derive_rank d (A-B)).trans
    ((Nat.mul_le_mul_left _ (exposure_loss f X c base τ s)).trans (by omega)),?_⟩
  intro y arrive
  have eq : ((expose τ (inv f c) s).map d).col y = ((A-B).map d).col y := by
    ext i
    have z := ignore cut varies c base (reach_hole τ i) arrive
    simp [A,B,expose,Derivation.leibniz,z,scale_fixed ds]
  rw [eq]
  exact col_mem _ _

private theorem accessible :
    ∃ W : Submodule (Fn V I) (Port w → Fn V I), finrank (Fn V I) W ≤ 4*X.card ∧
      ∀ y, (plain f τ).col y ∉ W → Arrives f (univ.image τ) X y := by
  let c : I ⊕ V → ℂ := fun _ ↦ 1
  let B := expose τ (inv f (trim f X c)) 1
  refine ⟨space (plain f τ - B),exposure_loss f X c (fun _ ↦ rfl) τ 1,?_⟩
  intro y out
  by_contra no
  have zero (i) : B i y = 0 := by
    have z : inv f (trim f X c) (hole τ i) y = 0 :=
      by_contra (fun ne ↦ no (trim_reach c (fun _ ↦ rfl) (reach_hole τ i) ne))
    simp [B,expose,z]
  have eq : (plain f τ - B).col y = (plain f τ).col y := by ext; simp [zero]
  exact out (eq ▸ col_mem (plain f τ - B) y)

omit [Fintype V] [Fintype I] in
private theorem lost_of {U K : Type} [Fintype U] [Field K] [Algebra ℂ K]
    {P Q : Matrix U (State V) K} {Z : Matrix U U K} {x : State V} {a b : K} {c : U → K}
    (rep : Representation P Q Z x a b c) (d : Derivation ℂ K K) (W : Submodule K (U → K))
    (z : space (Z.map d) ≤ W) (px : (P.map d).col x ∈ W)
    (pm : (P.map d).col (mate x) ∈ W) (qx : (Q.map d).col x ∈ W)
    (h : Independent (space Z ⊔ W) (P.col x) (P.col (mate x))) : d b = 0 := by
  apply (h (d a) (d b) _).2
  have hit : (Q.map d).col x - (a • (P.map d).col x + b • (P.map d).col (mate x)) -
      Z.map d *ᵥ c ∈ W := W.sub_mem (W.sub_mem qx
        (W.add_mem (W.smul_mem _ px) (W.smul_mem _ pm))) (z ⟨c,rfl⟩)
  have eq : d a • P.col x + d b • P.col (mate x) =
      - (Z *ᵥ (d ∘ c)) + ((Q.map d).col x -
      (a • (P.map d).col x + b • (P.map d).col (mate x)) - Z.map d *ᵥ c) := by
    rw [rep.derive d]; abel
  rw [eq]
  exact Submodule.add_mem_sup ((space Z).neg_mem (show _ ∈ space Z from ⟨_,rfl⟩)) hit

theorem lostColumns : LostColumns := by
  intro V I G _ _ _ w f γ τ j s d X Y cut varies ds
  let P := plain f τ
  let Q := colored f γ τ j s
  let Z := defect f γ τ j s
  obtain ⟨F,fs,reached⟩ := accessible (f := f) (τ := τ) (X := X)
  obtain ⟨A,asize,p⟩ := approx cut varies (show d 1 = 0 by simp) (fun _ ↦ 1) (fun _ ↦ rfl)
  obtain ⟨B,bsize,q⟩ := approx cut varies ds (twist γ j) (baseline γ j)
  let W := F ⊔ (A ⊔ B)
  have left : A ≤ W := le_sup_left.trans le_sup_right
  have right : B ≤ W := le_sup_right.trans le_sup_right
  have z : space (Z.map d) ≤ W := by
    apply space_le
    intro i
    have eq : (Z.map d).col i =
        s • (P.map d).col (hole τ i) - scale s i.1 • (Q.map d).col (hole τ i) := by
      ext k
      have e : twist γ (V := V) (1 : AddChar G ℂ) = fun _ ↦ 1 := by ext; simp [twist]
      simp [Z,defect,P,plain,Q,colored,expose,residual_apply,response,inv,e,Derivation.leibniz,
        ds,scale_fixed ds,show ∀ b, scale (1:Fn V I) b = 1 by simp [scale]]
    rw [eq]
    exact W.sub_mem (W.smul_mem _ (left (p _ (reach_hole τ i))))
      (W.smul_mem _ (right (q _ (reach_hole τ i))))
  refine ⟨W,?_,?_⟩
  · exact (dim_sum _ _).trans ((Nat.add_le_add fs ((dim_sum _ _).trans
      (Nat.add_le_add asize bsize))).trans (by omega))
  intro x a b c rep live free
  have le : F ≤ space Z ⊔ W := le_sup_left.trans le_sup_right
  have u := reached x (mt (@le _) free.left)
  have v := reached (mate x) (mt (@le _) free.swap.left)
  exact live (lost_of rep d W z (left (p x v)) (left (p _ (by rw [mate_twice]; exact u)))
    (right (q x v)) free)

end GroupOptimization.GeneralDeltaIP.Flow.Equality
