import GeneralDeltaIP.AstraHost.Valid

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Uniform matrix programs used in Appendix F -/

open findingSeparation_aux_search

namespace Code

universe w
variable {Ω : Type w} {E : Env Ω} {p k n r : Ω → ℕ}
  {A B : ∀ u, Mat ℤ (p u) (n u)}

theorem bit (E : Env Ω) (b : Bool) : SP E (fun _ ↦ .bit b) := by
  have h := (Run.const E 0).eq (Run.const E 0)
  cases b
  · exact h.not
  exact h

theorem cases3 {x : Ω → Value} (h : SP E (fun u ↦ .idx (k u))) (small : ∀ u, k u ≤ 2)
    (single : ∀ {Ω' : Type w} {D : Env Ω'} {f : Ω' → Ω}, Lift D E f →
      ∀ j : ℕ, j ≤ 2 → (∀ t, k (f t) = j) → SP D (fun t ↦ x (f t))) :
    SP E x := by
  refine (h.eq (Run.const E 0)).branchOn (fun _ l ↦ single l 0 (by decide) (fun t ↦ t.2)) ?_
  intro D l
  refine ((h.pull l).eq (Run.const D 1)).branchOn
    (fun _ m ↦ single (m.trans l) 1 (by decide) (fun t ↦ t.2)) ?_
  intro _ m
  exact single (m.trans l) 2 (by decide) fun t ↦ by
    have a := small t.1.1
    have b := t.1.2
    have c := t.2
    omega

theorem compose {x : ∀ u, Fin (k u) → Fin (p u)} {y : ∀ u, Fin (n u) → Fin (k u)}
    (hx : SP E (fun u ↦ numbers (x u))) (hy : SP E (fun u ↦ numbers (y u))) :
    SP E (fun u ↦ numbers (x u ∘ y u)) := by
  refine hy.len.vec fun _ l i ↦ ?_
  exact (hx.pull l).indexAt (s := fun t : Steps n ↦ y t.1 t.2) ((hy.pull l).indexAt i)

theorem plus (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hb : SP E (fun u ↦ .mat (overQ (B u))))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (overQ (A u + B u))) := by
  refine ha.len.vec fun _ l hi ↦ (hn.pull l).vector fun _ m hj ↦ ?_
  have a := (((ha.pull l).line hi).pull m).entry hj
  have b := (((hb.pull l).line hi).pull m).entry hj
  exact (a.addQ b).congr fun t ↦ by simp [overQ]

theorem minus (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hb : SP E (fun u ↦ .mat (overQ (B u))))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (overQ (A u - B u))) := by
  refine ha.len.vec fun _ l hi ↦ (hn.pull l).vector fun _ m hj ↦ ?_
  have a := (((ha.pull l).line hi).pull m).entry hj
  have b := (((hb.pull l).line hi).pull m).entry hj
  exact (a.subQ b).congr fun t ↦ by simp [overQ]

theorem invZ {C : ∀ u, Mat ℤ (n u) (n u)} (h : SP E (fun u ↦ .mat (overQ (C u))))
    (hu : ∀ u, IsUnit (C u).det) :
    SP E (fun u ↦ .mat (overQ (C u)⁻¹)) := by
  refine (h.invertQ ?_).congr fun u ↦ congrArg Value.mat ?_
  · intro u
    have e := (hu u).map (Int.castRingHom ℚ)
    rw [RingHom.map_det] at e
    exact e.ne_zero
  apply inv_eq_left_inv
  rw [← mapZ,nonsing_inv_mul _ (hu u)]
  simp [overQ]

variable {F : ∀ u, Chart (A u) (k u)}

theorem row (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hi : SP E (fun u ↦ numbers (F u).I)) : SP E (fun u ↦ numbers (F u).basis.row) := by
  have sub := ha.representingSeparation_aux_columnsZ (J := fun u ↦ (F u).I) hi
  exact sub.greedyOrder sub.len.empty (fun u ↦ (F u).basis.rank)

theorem project (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hi : SP E (fun u ↦ numbers (F u).I)) (tu : ∀ u, (A u).IsTotallyUnimodular) :
    SP E (fun u ↦ .mat (overQ (Pivots.project (F u)))) := by
  have r := row ha hi
  have b : SP E (fun u ↦ .mat (overQ (F u).basis.block)) :=
    (ha.pickColumns hi).pickRows r
  have h := invZ b (fun u ↦ (F u).basis.invert (tu u))
  exact h.representingSeparation_aux_matrixMulZ
    (ha.len.representingSeparation_aux_identityZ.representingSeparation_aux_rowsZ r) ha.len

theorem replacement (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hi : SP E (fun u ↦ numbers (F u).I)) :
    SP E (fun u ↦ .mat (overQ (Replace.C (F u)))) := by
  have e := ha.len.representingSeparation_aux_identityZ
  have s := row ha hi
  have v := e.representingSeparation_aux_columnsZ s
  have t := minus (ha.representingSeparation_aux_columnsZ hi) v hi.len
  have w : SP E (fun u ↦ .mat (overQ (Replace.E (F u))ᵀ)) := v.transposed hi.len
  exact plus e (t.representingSeparation_aux_matrixMulZ w ha.len) ha.len

theorem undo (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hi : SP E (fun u ↦ numbers (F u).I)) (tu : ∀ u, (A u).IsTotallyUnimodular) :
    SP E (fun u ↦ .mat (overQ (Replace.N (F u)))) := by
  refine (invZ (replacement ha hi) fun u ↦ Replace.unit (F u) (tu u)).congr fun u ↦ ?_
  rw [inv_eq_left_inv (Replace.inverse (F u) (tu u))]

theorem choose (ha : SP E (fun u ↦ .mat (overQ (A u)))) {X : ∀ u, Finset (Fin (n u))}
    (hx : SP E (fun u ↦ .mask (X u))) (hr : ∀ u, (overQ (A u)).rank = k u) :
    SP E (fun u ↦ numbers (Pivots.choose (A u) (X u) (hr u)).I) :=
  (ha.transposed hx.len).greedyOrder hx fun u ↦ (rank_transpose _).trans (hr u)

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
