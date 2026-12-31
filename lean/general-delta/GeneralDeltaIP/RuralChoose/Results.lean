import GeneralDeltaChallenges.RuralInduct
import GeneralDeltaIP.RuralStart.Results
import GeneralDeltaIP.RuralPeel.Results

/-! # Rotating a consecutive arc to the front and exposing its face -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open Function WallGraph Torso

private theorem rotateArc {V : Type} {n : ℕ} (p : Fin (n+2) → V) (i : Fin (n+1)) :
    ∃ w : Fin n → V, rot p i.castSucc = ring (p i.castSucc) (p i.succ) w := by
  refine ⟨fun j ↦ rot p i.castSucc j.succ.succ,?_⟩
  funext j
  cases j using Fin.cases with
  | zero => simp [rot,ring]
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      rw [ring,Fin.cons_succ,Fin.cons_zero,rot]
      apply congrArg p
      apply Fin.ext
      rw [Fin.val_add]
      change (1 + i.val) % (n+2) = i.val+1
      rw [Nat.mod_eq_of_lt (by omega),add_comm]
    | succ j => simp only [ring,Fin.cons_succ]

private theorem appendRim {V : Type} {m n : ℕ} {A : Set V} (p : Fin m → V)
    (w : Fin n → V) (ps : Set.range p ⊆ A \ Set.range w) (ws : Set.range w ⊆ A)
    (ip : Injective p) (iw : Injective w) :
    Injective (Fin.append p w) ∧ Set.range (Fin.append p w) ⊆ A := by
  have apart (i j) : p i ≠ w j := fun eq ↦ (ps (Set.mem_range_self i)).2 ⟨j,eq.symm⟩
  constructor
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro eq
    · rw [ip eq]
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    rw [iw eq]
  rintro _ ⟨i,rfl⟩
  cases i using Fin.addCases
  · rw [Fin.append_left]
    exact (ps (Set.mem_range_self _)).1
  rw [Fin.append_right]
  exact ws (Set.mem_range_self _)

theorem chooseFaceOf (rotate : Rotate) (labels : Labels) : Choose := by
  intro E V _ n a b H A p fit simpleH active
  have live : ∀ x ∈ Set.range p, ∃ v ∈ A, v ≠ x ∧ Adj a b H x v := by
    intro x hx
    rcases active hx with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact ⟨b e,fit.inside (.inr ⟨e,he,rfl⟩),(simpleH.1 e he).symm,e,he,.inl ⟨rfl,rfl⟩⟩
    exact ⟨a e,fit.inside (.inl ⟨e,he,rfl⟩),simpleH.1 e he,e,he,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨i,T,arc⟩ := consecutive a b H A p fit.inj fit.rim fit.four fit.flat live
  obtain ⟨w,eq⟩ := rotateArc p i
  obtain ⟨inj,same,flat⟩ := rotate a b H A p i.castSucc fit.inj fit.flat
  rw [eq] at inj same flat
  let x := p i.castSucc
  let y := p i.succ
  have range : insert x (insert y (Set.range w)) = Set.range p := by
    simpa only [ring,Fin.range_cons] using same
  have sub : Set.range w ⊆ Set.range p := fun v hv ↦ range ▸ (show
    v ∈ insert x (insert y (Set.range w)) from .inr (.inr hv))
  have ws := sub.trans fit.rim
  have iw : Injective w := by
    intro j k h
    have e := inj (show ring x y w j.succ.succ = ring x y w k.succ.succ by
      simpa only [ring,Fin.cons_succ] using h)
    exact Fin.succ_injective _ (Fin.succ_injective _ e)
  have xs : x ∉ Set.range w := by
    rintro ⟨j,h⟩
    have e := inj (show ring x y w j.succ.succ = ring x y w 0 by
      simpa only [ring,Fin.cons_succ,Fin.cons_zero] using h)
    exact Fin.succ_ne_zero _ e
  have ys : y ∉ Set.range w := by
    rintro ⟨j,h⟩
    have e := inj (show ring x y w j.succ.succ = ring x y w (0 : Fin (n+1)).succ by
      simpa only [ring,Fin.cons_succ,Fin.cons_zero] using h)
    exact Fin.succ_ne_zero _ (Fin.succ_injective _ e)
  have linked : Joins a b H (A \ Set.range w) x y := by
    refine ⟨_,?_,(extend _ _ _ _ _ _ _ _ arc).2,.inl rfl,.inr (.inl rfl)⟩
    refine Set.insert_subset ⟨fit.rim (Set.mem_range_self _),xs⟩
      (Set.insert_subset ⟨fit.rim (Set.mem_range_self _),ys⟩ ?_)
    exact fun _ h ↦ ⟨(arc.1 h).1,fun hw ↦ (arc.1 h).2 (sub hw)⟩
  have four : Four a b H A (insert x (insert y (Set.range w))) := range.symm ▸ fit.four
  obtain ⟨m,q,path,lo,hi,inside,feeds⟩ := expose a b H A (Set.range w) x y four ws
    (fit.inj.ne Fin.castSucc_lt_succ.ne) linked
  obtain ⟨e,strip⟩ := labels a b H q simpleH path
  obtain ⟨qi,qs⟩ := appendRim q w inside ws path.1.1 iw
  have old : ring (q 0) (q (Fin.last (m+1))) w = rot p i.castSucc := by rw [lo,hi,eq]
  have step := peel a b H A q w path.1 (inside.trans Set.sdiff_subset) ws qi
    (by rw [old,eq,same]; exact fit.four) (by rw [old,eq]; exact flat) feeds
  refine ⟨i.castSucc,w,m,q,e,old.symm,strip,⟨?_,qi,qs,step.1,step.2⟩⟩
  rintro _ (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact fit.inside (.inl ⟨j,hj.1,rfl⟩)
  exact fit.inside (.inr ⟨j,hj.1,rfl⟩)

end GroupOptimization.GeneralDeltaIP.Rural
