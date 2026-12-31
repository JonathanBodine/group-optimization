import GeneralDeltaChallenges.SegmentsSelect

/-! # Selecting a layout on the parity refinement of common tracks -/

namespace GroupOptimization.GeneralDeltaIP.Segments

open Signal Track Function

theorem selectOf (early : EarlyLate) : Select := by
  intro n r d k S T K P L u v e uv same comp sep
  let place (i : Fin (n+1)) := e (L.place (i,u),parity i)
  let pos (i : Label n) := (L.pos (side u v i)).val
  let owner : Fin k → K := extend e Prod.fst (fun _ ↦ L.place (0,u))
  let col (j : Fin n) := (j,v.castSucc)
  let gap (a : Fin k) (j : Fin n) := (L.gap (owner a) (col j)).val
  let base (a : Fin k) (j : Fin n) := L.base (owner a) (col j)
  have atPlace (i : Label n) : L.place (side u v i) = owner (place i.1) := by
    unfold owner place
    rw [e.injective.extend_apply]
    rcases i with ⟨i,_|_⟩
    · rfl
    exact (same i).symm
  have hit (a : Fin k) (j : Fin n) (h : switches place pos a (gap a j)) :
      contacts L (owner a) (col j) := by
    obtain ⟨⟨i,hi,lt⟩,⟨l,hl,le⟩⟩ := h
    exact ⟨⟨side u v i,(atPlace i).trans (congrArg owner hi),lt⟩,
      ⟨side u v l,(atPlace l).trans (congrArg owner hl),le⟩⟩
  refine ⟨⟨place,pos,gap,base,?_,?_,?_,?_⟩⟩
  · intro i eq
    exact uv.ne (congrArg Prod.snd (L.distinct (i,u) (i,v) (same i) (Fin.ext eq)))
  · intro i j ne eq
    obtain ⟨pl,par⟩ := Prod.mk.inj (e.injective eq)
    exact sep i j ne par pl
  · intro i j
    rw [← (early P u v uv).1 i j]
    exact L.read _ _ (col j) (atPlace i)
  intro a b
  rcases comp (owner a) (owner b) with inc | dec
  · left
    intro i hi j hj lt
    exact inc (col i) ⟨hit a i hi.1,hit b i hi.2⟩
      (col j) ⟨hit a j hj.1,hit b j hj.2⟩ lt
  right
  intro i hi j hj lt
  exact dec (col i) ⟨hit a i hi.1,hit b i hi.2⟩
    (col j) ⟨hit a j hj.1,hit b j hj.2⟩ lt

end GroupOptimization.GeneralDeltaIP.Segments
