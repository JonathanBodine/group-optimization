import GeneralDeltaChallenges.PatchworkExterior
import GeneralDeltaIP.PerimeterBox.Results
import GeneralDeltaIP.PathSum.Results

/-! # Grounding the complement of a horizontal row of squares -/

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Relations Subdivision Tracks Wall Perimeter PortCut

variable {r : ℕ} {o : Site r}

/-- A clear strip of four columns reaches the ground through the first row. -/
private theorem clearStrip (size : 10 ≤ r) (ground : remote o)
    (w : Bits (Site r)) (zero : w o = 0) (S : Set (Site r))
    (step : ∀ e, lo r e ∈ S → w (lo r e) = w (hi r e))
    (bottom : ∀ Q : Site r, row Q = 1 → Q ∈ S)
    (l : ℕ) (hl : 1 ≤ l) (ul : l+3 ≤ 2*r)
    (clear : ∀ Q : Site r, l ≤ col Q → col Q ≤ l+3 → Q ∈ S)
    (P : Site r) (left : l ≤ col P) (right : col P ≤ l+3) :
    w P = 0 := by
  have valid : Point r (l+1) 1 := by unfold Point; omega
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ valid
  have rowOne := wallLine r Q o S w (qy.trans ground.2.1.symm)
    (fun T ht _ _ ↦ bottom T (ht.trans qy)) (fun e he _ ↦ step e he)
  obtain ⟨_,_,ly,uy,_⟩ := (wallPoints r).1 P
  have strip := rectTied r l (l+3) 1 r hl le_rfl ul le_rfl (by omega) le_rfl w
    (fun e he _ ↦ step e (clear _ he.1 he.2.1))
    P ⟨left,right,ly,uy⟩ Q ⟨by omega,by omega,qy.ge,by omega⟩
  exact strip.trans (rowOne.trans zero)

private theorem exteriorSites {I : Type} {x : I → ℕ} {k y n : ℕ}
    (size : 10 ≤ r) (ground : remote o) (place : ∀ i, room r (x i) y n)
    (w : Bits (Site r)) (zero : w o = 0)
    (step : ∀ e, (∀ i, lo r e ∉ square r (x i) y n) → w (lo r e) = w (hi r e))
    (P : Site r) (outside : ∀ i, P ∉ hood r (x i) y n k) : w P = 0 := by
  let S := {Q : Site r | ∀ i, Q ∉ square r (x i) y n}
  have bottom (Q : Site r) (h : row Q = 1) : Q ∈ S := by
    intro i hit
    have := (place i).2.2.1
    have := hit.2.2.1
    omega
  have strip := clearStrip size ground w zero S step bottom
  obtain ⟨lx,ux,ly,uy,_⟩ := (wallPoints r).1 P
  by_cases level : y ≤ row P ∧ row P < y + n
  · let l := min (col P) (2*r-3)
    have low : 1 ≤ l := by unfold l; omega
    have high : l+3 ≤ 2*r := by unfold l; omega
    have left : l ≤ col P := min_le_left _ _
    have right : col P ≤ l+3 := by unfold l; omega
    refine strip l low high ?_ P left right
    intro Q lq uq i hit
    apply outside i
    simp only [square,hood,Set.mem_ofPred_eq] at hit ⊢
    omega
  have valid : Point r 2 (row P) := by
    unfold Point
    split_ifs <;> omega
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ valid
  have clear (T : Site r) (h : row T = row P) : T ∈ S := by
    intro i hit
    exact level (h ▸ hit.2.2)
  have line := wallLine r P Q S w qy.symm (fun T ht _ _ ↦ clear T ht)
    (fun e he _ ↦ step e he)
  refine line.trans (strip 1 le_rfl (by omega) ?_ Q (by omega) (by omega))
  intro T _ ht i hit
  have := (place i).1
  have := hit.1
  omega

private theorem interiorValue {D : Link r → ℕ} (u : Bits (Mark D)) (e : Link r)
    (step : ∀ j, diff (ZMod 2) (source (lo r) D) (target (hi r) D) u ⟨e,j⟩ = 0)
    (j : Fin (D e)) : u (.inr ⟨e,j⟩) = u (.inl (lo r e)) := by
  have equal (i : Fin (D e + 1)) :
      u (target (hi r) D ⟨e,i⟩) = u (source (lo r) D ⟨e,i⟩) :=
    sub_eq_zero.mp (step i)
  have follow (i : Fin (D e + 1)) :
      u (source (lo r) D ⟨e,i⟩) = u (.inl (lo r e)) := by
    induction i using Fin.induction with
    | zero => simp [source]
    | succ i ih =>
      have h := (equal i.castSucc).trans ih
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using h
  simpa only [source,Fin.cases_succ] using follow j.succ

theorem exterior : Exterior := by
  intro I r k y n D x o size ground place u zero flat v away
  have step (e : Link r) (out : ∀ i, lo r e ∉ square r (x i) y n) (j : Fin (D e + 1)) :
      diff (ZMod 2) (source (lo r) D) (target (hi r) D) u ⟨e,j⟩ = 0 := by
    apply flat
    intro hit
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hit
    exact out i h
  have out (i : I) : owner D v ∉ hood r (x i) y n k :=
    fun h ↦ away (Set.mem_iUnion.mpr ⟨i,h⟩)
  have atSite : u (.inl (owner D v)) = 0 := by
    refine exteriorSites size ground place (u ∘ Sum.inl) zero ?_ (owner D v) out
    intro e off
    apply Eq.symm
    apply sub_eq_zero.mp
    change u (.inl (hi r e)) - u (.inl (lo r e)) = 0
    rw [← pathSum (lo r) (hi r) D u e]
    exact Finset.sum_eq_zero fun j _ ↦ step e off j
  rcases v with P | ⟨e,j⟩
  · exact atSite
  refine (interiorValue u e (step e ?_) j).trans atSite
  intro i hit
  apply out i
  simp only [square,hood,Set.mem_ofPred_eq,owner,Sum.elim_inr] at hit ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Patchwork
