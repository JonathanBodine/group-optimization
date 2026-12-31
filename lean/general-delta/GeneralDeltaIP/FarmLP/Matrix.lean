import GeneralDeltaIP.FarmLP.Read

/-! # Encoding global, terminal and private coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {s n : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
  {i j : ∀ u, Fin (s u)} {k : ∀ u, Fin ((F u).N (i u))} {q : ∀ u, Fin ((F u).K (j u))}

private theorem privCode (a : SP E (fun u ↦ (F u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hk : SP E (fun u ↦ .idx (k u).val))
    (hj : SP E (fun u ↦ .idx (j u).val)) (hq : SP E (fun u ↦ .idx (q u).val)) :
    SP E (fun u ↦ .rat ((F u).priv (i u) (k u) (j u) (q u))) := by
  refine (hj.eqFin hi).branchOn ?_ ?_
  · intro _ l
    have T := ((a.snd.fst.get hi).fst.pull l)
    let r (u : {u // j u = i u}) := Fin.cast (congrArg (F u.val).K u.property) (q u.val)
    refine ((T.line (i := r) (hq.pull l)).entry (hk.pull l)).congr fun u ↦ ?_
    have trans {x y : Fin (s u.val)} (e : x = y) (p : Fin ((F u.val).K x)) :
        Fin.cast (congrArg (F u.val).K e) p = (e ▸ p : Fin ((F u.val).K y)) := by
      cases e
      rfl
    rw [priv,dite_eq_left u.property,← trans]
  intro D _
  exact (Run.zeroQ D).congr fun u ↦ by simp [priv,u.property]

private theorem publicCode {x : ∀ u, Fin (n u)} (a : SP E (fun u ↦ (F u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hk : SP E (fun u ↦ .idx (k u).val))
    (hx : SP E (fun u ↦ .idx (x u).val)) :
    SP E (fun u ↦ .rat (publicRow ((F u).path (i u)) (((F u).site (i u)).a (k u))
      (((F u).site (i u)).b (k u)) (x u))) := by
  have T := (a.snd.fst.get hi).snd
  have path := a.snd.snd.get hi
  have pin (t : Fin 3) := (path.line (i := fun _ ↦ t) (Run.const E t.val)).entry hx
  have A := (T.fst.entry hk).mulQ ((pin 0).subQ (pin 1))
  have B := (T.snd.fst.entry hk).mulQ ((pin 1).subQ (pin 2))
  exact (A.addQ B).congr fun _ ↦ by simp [publicRow]

private theorem privateRow (a : SP E (fun u ↦ (F u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hk : SP E (fun u ↦ .idx (k u).val)) :
    SP E (fun u ↦ (F u).cols.table fun c ↦ .rat ((F u).matrix (.inr ⟨i u,k u⟩) c)) := by
  refine fullCode (n := n) (fun u c ↦ .rat ((F u).matrix (.inr ⟨i u,k u⟩) c))
    (colWidths a) ?_ ?_
  · exact a.fst.vec fun _ l x ↦ publicCode (a.pull l) (hi.pull l) (hk.pull l) x
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have T := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).fst
  exact T.len.vec fun _ r q ↦ privCode (a.pull (r.trans l)) (hi.pull (r.trans l))
    (hk.pull (r.trans l)) (j.pull r) q

private theorem globalRow {x : ∀ u, Fin (n u)} (a : SP E (fun u ↦ (F u).input))
    (hx : SP E (fun u ↦ .idx (x u).val)) :
    SP E (fun u ↦ (F u).cols.table fun c ↦ .rat ((F u).matrix (.inl (x u)) c)) := by
  refine fullCode (n := n) (fun u c ↦ .rat ((F u).matrix (.inl (x u)) c))
    (colWidths a) ?_ ?_
  · refine a.fst.vec fun D l k ↦ ?_
    exact ((k.eqFin (hx.pull l)).ite (Run.const D 2).castQ (Run.zeroQ D)).congr
      fun _ ↦ by simp [matrix,apply_ite]
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have T := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).fst
  exact T.len.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [matrix]

theorem matrixCode (a : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ .integerMatrix ((F i).matrix.submatrix (F i).rows.e (F i).cols.e)) := by
  refine fullCode (n := n) (fun i r ↦ (F i).cols.table fun c ↦ .rat ((F i).matrix r c))
    (rowWidths a) ?_ ?_
  · exact a.fst.vec fun _ l x ↦ globalRow (a.pull l) x
  refine a.snd.fst.len.vec fun _ l i ↦ ?_
  have A := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) i).snd.fst
  exact A.len.vec fun _ r k ↦ privateRow (a.pull (r.trans l)) (i.pull r) k

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
