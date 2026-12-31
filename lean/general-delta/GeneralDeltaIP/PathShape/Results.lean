import GeneralDeltaChallenges.Subdivision

/-! # The two ends of a subdivided row

The first old coefficient and the incoming bridge are mutually exclusive.
The remaining old coefficient and the outgoing bridge are mutually exclusive
as well. The two resulting contributions use distinct coordinates.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

open Stable.Box (act)
open Stable.Clause (Literal)
open scoped Classical

variable {N n m r : ℕ}

private def Single (v : Fin m → ℤ) := v = 0 ∨ ∃ i, v = unit i

private theorem nonzero (i : Literal (Fin m)) : unit i i.1 ≠ 0 := by
  cases h : i.2 <;> simp [unit,act,h]

private theorem splitPair (i j : Literal (Fin m)) (lt : i.1 < j.1) :
    front (unit i + unit j) = unit i := by
  have nz : (unit i + unit j) i.1 ≠ 0 := by
    simpa [unit,lt.ne] using nonzero i
  funext k
  unfold front
  split
  next h =>
    have ne : k ≠ j.1 := (lt_of_le_of_lt (h i.1 nz) lt).ne
    simp [unit,ne]
  next h =>
    have ne : k ≠ i.1 := by
      rintro rfl
      apply h
      intro a ha
      by_contra bad
      have ai := (lt_of_not_ge bad).ne
      have aj := (lt_trans (lt_of_not_ge bad) lt).ne
      exact ha (by simp [unit,ai,aj])
    simp [unit,ne]

private theorem pieces {v : Fin m → ℤ} (h : Simple v) :
    Single (front v) ∧ Single (v - front v) := by
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,j,ne,rfl⟩
  · have eq : front (0 : Fin m → ℤ) = 0 := by funext k; simp [front]
    rw [eq,sub_self]
    exact ⟨.inl rfl,.inl rfl⟩
  · have eq : front (unit i) = unit i := by
      funext k
      by_cases hk : k = i.1
      · apply ite_eq_left
        intro a ha
        by_contra bad
        exact ha (by simp [unit, (lt_of_not_ge bad).ne.trans_eq hk])
      simp [front,unit,hk]
    rw [eq,sub_self]
    exact ⟨.inr ⟨i,rfl⟩,.inl rfl⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [splitPair i j lt,add_sub_cancel_left]
    exact ⟨.inr ⟨i,rfl⟩,.inr ⟨j,rfl⟩⟩
  rw [add_comm,splitPair j i gt,add_sub_cancel_left]
  exact ⟨.inr ⟨j,rfl⟩,.inr ⟨i,rfl⟩⟩

private theorem side (v : Fin m → ℤ) (hv : Single v) (endpt : Prop)
    (p : Fin r → Prop) (sign : Bool) (off : ∀ i, p i → ¬ endpt)
    (unique : ∀ i j, p i → p j → i = j) :
    Single (Fin.append (fun a ↦ if endpt then v a else 0)
      (fun i ↦ if p i then act sign (1 : ℤ) else 0)) := by
  by_cases h : endpt
  · have none (i) : ¬ p i := fun hi ↦ off i hi h
    rcases hv with rfl | ⟨i,rfl⟩
    · left
      funext a
      cases a using Fin.addCases <;> simp [none]
    right
    refine ⟨(i.1.castAdd r,i.2),?_⟩
    funext a
    cases a using Fin.addCases with
    | left k => simp [h,unit,Fin.ext_iff]
    | right k =>
      have ne : k.natAdd m ≠ i.1.castAdd r := by
        simp only [ne_eq, Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]
        omega
      simp [none,unit,ne]
  by_cases ex : ∃ i, p i
  · obtain ⟨i,hi⟩ := ex
    have iff (k) : p k ↔ k = i := ⟨fun hk ↦ unique k i hk hi, fun eq ↦ eq.symm ▸ hi⟩
    right
    refine ⟨(i.natAdd m,sign),?_⟩
    funext a
    cases a using Fin.addCases with
    | left k =>
      have ne : k.castAdd r ≠ i.natAdd m := by
        simp only [ne_eq, Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]
        omega
      simp [h,unit,ne]
    | right k => simp [iff,unit,Fin.ext_iff]
  left
  funext a
  cases a using Fin.addCases <;> simp [h,not_exists.mp ex]

private theorem combine {u v : Fin m → ℤ} (hu : Single u) (hv : Single v)
    (sep : ∀ i, u i = 0 ∨ v i = 0) : Simple (u + v) := by
  rcases hu with rfl | ⟨i,rfl⟩
  · rw [zero_add]
    exact hv.imp_right Or.inl
  rcases hv with rfl | ⟨j,rfl⟩
  · exact .inr (.inl ⟨i,add_zero _⟩)
  refine .inr (.inr ⟨i,j,?_,rfl⟩)
  intro eq
  have z := (sep i.1).resolve_left (nonzero i)
  rw [eq] at z
  exact nonzero j z

private theorem incoming (π : Fin N → Fin n) (e : Fin N) (i j : Fin (bridges π).card)
    (hi : next π (slot π i) e) (hj : next π (slot π j) e) : i = j := by
  apply ((bridges π).orderEmbOfFin rfl).injective
  change slot π i = slot π j
  rcases lt_trichotomy (slot π i) (slot π j) with lt | eq | gt
  · exact (hj.2.1.not_ge (hi.2.2 _ (hj.1.trans hi.1.symm) lt)).elim
  · exact eq
  exact (hi.2.1.not_ge (hj.2.2 _ (hi.1.trans hj.1.symm) gt)).elim

theorem shape : Shape := by
  intro N n m π A h e
  let v := A (π e)
  obtain ⟨a,b⟩ := pieces (h (π e))
  have left := side (front v) a (first π e) (fun i ↦ next π (slot π i) e) false
    (fun i hi fst ↦ hi.2.1.not_ge (fst _ hi.1)) (incoming π e)
  have right := side (v - front v) b (last π e) (fun i ↦ e = slot π i) true
    (fun i eq lastE ↦ (Finset.mem_filter.mp ((bridges π).orderEmbOfFin_mem rfl i)).2
      (show last π (slot π i) from eq ▸ lastE))
    (fun i j hi hj ↦ ((bridges π).orderEmbOfFin rfl).injective (hi.symm.trans hj))
  have dis (i) (eq : e = slot π i) : ¬ next π (slot π i) e :=
    fun hi ↦ hi.2.1.ne eq.symm
  have both := combine left right (by
    intro k
    cases k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left,Pi.sub_apply]
      unfold front
      split_ifs <;> simp
    | right i =>
      by_cases eq : e = slot π i
      · exact .inl (by simp [dis i eq])
      exact .inr (by simp [eq]))
  refine Eq.mpr (congrArg Simple ?_) both
  funext k
  cases k using Fin.addCases with
  | left j => simp [expand,base,v]
  | right i =>
    by_cases eq : e = slot π i
    · simp [expand,link,eq,next,act]
    simp [expand,link,eq,act]

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Path
