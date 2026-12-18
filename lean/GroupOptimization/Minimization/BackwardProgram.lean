import GroupOptimization.Minimization.BackSubstitution
import GroupOptimization.Minimization.GreedyPrograms

/-!
# A bounded program for reverse-rank back substitution
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Schrijver SchrijverSFM RationalTape
open scoped Classical Matrix

variable {Ω : Type*} {E : Env Ω} {n j : Ω → ℕ}
variable {o : ∀ u, Order (n u)} {I : ∀ u, Finset (Fin (n u))} {t : ∀ u, Fin (n u)}
variable {C : ∀ u, Matrix (Fin (n u)) (Fin (n u)) ℚ} {x : ∀ u, Fin (n u) → ℚ}

private theorem portion_storage (hn : Time E.N n)
    (hs : ∀ u, Backwards (o u) (I u) (t u) (C u) (x u))
    (hw : Small E.N E.pre (fun u ↦ (Value.mat (C u)).width)) :
    Storage E n (fun u k ↦ .rats (Backwards.portion (o u) (x u) k))
      (fun _ _ _ ↦ True) := by
  constructor
  · simp only [Value.rats_words]
    exact ((hn.add hn).add (.const 1)).pull Sigma.fst
  · have h := (growth_linear (Growth.time hn) ((Growth.small hw).add (.const 3))).add (.const 2)
    have lim : Small E.N E.pre
        (fun u ↦ linearSize (n u) ((Value.mat (C u)).width + 3) + 2) :=
      h.majorize fun _ _ p ↦ ⟨p, le_rfl⟩
    refine ((lim.pull Sigma.fst).restrict fun _ _ p ↦ p.1).mono fun i ↦ Value.rats_width ?_
    intro v
    unfold Backwards.portion
    split
    · exact (hs i.1).size (Value.mat_entry _) v
    · simp

private theorem sweep (ho : SP E (fun u ↦ .order (o u))) (hi : SP E (fun u ↦ .mask (I u)))
    (ht : SP E (fun u ↦ .idx (t u).val)) (hc : SP E (fun u ↦ .mat (C u)))
    (hj : SP E (fun u ↦ .idx (j u)))
    (hx : SP E (fun u ↦ .rats (Backwards.portion (o u) (x u) (j u))))
    (hs : ∀ u, Backwards (o u) (I u) (t u) (C u) (x u)) :
    SP E (fun u ↦ .rats (Backwards.portion (o u) (x u) (j u + 1))) := by
  refine ho.len.vector fun D l hv ↦ ?_
  have hr := (ho.pull l).rank hv
  have htest := ((hi.pull l).mem hv).conj
    ((ho.len.pull l).le (hr.add ((hj.pull l).add (.one D))))
  refine htest.branchOn ?_ ?_
  · intro F k
    have hv' := hv.pull k
    have ht' := (hv'.eqFin (ht.pull (k.trans l))).iteQ (.oneQ F) (.zeroQ F)
    have hsum := (ho.len.pull (k.trans l)).sumQ (E := F) (n := fun z ↦ n z.1.1) (x := fun z w ↦
      if w ∈ I z.1.1 ∧ o z.1.1 z.1.2 < o z.1.1 w then
        Backwards.portion (o z.1.1) (x z.1.1) (j z.1.1) w * C z.1.1 w z.1.2 else 0) ?_
    · have hd := ((hc.pull (k.trans l)).line hv').entry hv'
      refine ((ht'.subQ hsum).divQ hd (fun z ↦ (hs _).diag _ z.2.1)).congr fun z ↦ ?_
      rw [(hs _).next, ite_eq_left z.2]
    · intro H r hw
      have p := r.trans (k.trans l)
      have ha := ((hi.pull p).mem hw).conj
        (((hr.pull (r.trans k)).lt ((ho.pull p).rank hw)).iff
          (B := fun z ↦ o z.1.1.1 z.1.1.2 < o z.1.1.1 z.2) fun _ ↦ Iff.rfl)
      have hm := ((hx.pull p).entry hw).mulQ (((hc.pull p).line hw).entry (hv'.pull r))
      exact ha.iteQ hm (.zeroQ H)
  · intro F k
    exact (zeroQ F).congr fun z ↦ by rw [(hs _).next, ite_eq_right z.2]

/-- Only the order, active set, last vertex and coefficients are inputs.
The same program computes every vector satisfying the supplied equations. -/
theorem backwards (ho : SP E (fun u ↦ .order (o u))) (hi : SP E (fun u ↦ .mask (I u)))
    (ht : SP E (fun u ↦ .idx (t u).val)) (hc : SP E (fun u ↦ .mat (C u)))
    (hs : ∀ u, Backwards (o u) (I u) (t u) (C u) (x u)) :
    SP E (fun u ↦ .rats (x u)) := by
  refine hc.share fun D l hc' hw ↦ ?_
  have hn := ho.len.pull l
  have hstore := portion_storage hn.idx_time hs hw
  refine (hn.fold ?_ hstore ?_).congr fun _ ↦ by rw [Backwards.full]
  · refine (hn.vector (x := fun u ↦ (0 : Fin (n u) → ℚ)) ?_).congr
      fun _ ↦ by rw [Backwards.empty]
    exact fun F _ _ ↦ zeroQ F
  · intro F k hj hx
    have p := k.trans l
    exact (ho.pull p).sweep (hi.pull p) (ht.pull p) (hc'.pull k) hj hx fun _ ↦ hs _

end GroupOptimization.GroupSFM.Machine.Run
