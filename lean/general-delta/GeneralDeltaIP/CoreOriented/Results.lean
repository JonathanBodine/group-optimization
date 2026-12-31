import GeneralDeltaChallenges.SignedCore
import GeneralDeltaIP.GroundTest.Results
import GeneralDeltaIP.Regularity.Lift
import GroupOptimization.TU.NetworkMatrices

/-! # Orienting signed readings before selecting independent columns

Use one extra root for zero and unary readings. Orientation gives the
reduced incidence matrix of a digraph, so its rational and binary ranks
agree. The selected columns are therefore independent modulo two even
after restoring the original signs.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open Matrix Module Polyhedra
open Stable.Clause (Literal)
open Stable.Box (act)
open scoped Classical

variable {m n p : ℕ}

private def directed (v : Fin n → ℤ) (j : Fin n) :=
  if v j = 0 then 0 else if ∀ i, v i ≠ 0 → j ≤ i then (1 : ℤ) else -1

private theorem unit_ne (u : Literal (Fin n)) : unit u u.1 ≠ 0 := by
  cases h : u.2 <;> simp [unit,act,h]

private theorem pair_arc (u v : Literal (Fin n)) (lt : u.1 < v.1) (j : Fin n) :
    directed (unit u + unit v) j =
      (if u.1.succ = j.succ then 1 else 0) - (if v.1.succ = j.succ then 1 else 0) := by
  have left : (unit u + unit v) u.1 ≠ 0 := by simpa [unit,lt.ne] using unit_ne u
  have right : (unit u + unit v) v.1 ≠ 0 := by simpa [unit,lt.ne'] using unit_ne v
  by_cases hu : j = u.1
  · subst j
    have first : ∀ i, (unit u + unit v) i ≠ 0 → u.1 ≤ i := by
      intro i hi
      by_contra h
      have h' := lt_of_not_ge h
      exact hi (by simp [unit,h'.ne,(h'.trans lt).ne])
    rw [directed,ite_eq_right left,ite_eq_left first]
    simp [lt.ne']
  by_cases hv : j = v.1
  · subst j
    have later : ¬ ∀ i, (unit u + unit v) i ≠ 0 → v.1 ≤ i :=
      fun h ↦ lt.not_ge (h _ left)
    rw [directed,ite_eq_right right,ite_eq_right later]
    simp [lt.ne]
  simp [directed,unit,hu,hv,Ne.symm hu,Ne.symm hv]

private theorem arc {v : Fin n → ℤ} (simple : Simple v) :
    ∃ a b : Fin (n+1), ∀ j : Fin n, directed v j =
      (if b = j.succ then 1 else 0) - (if a = j.succ then 1 else 0) := by
  rcases simple with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
  · exact ⟨0,0,fun _ ↦ by simp [directed]⟩
  · refine ⟨0,u.1.succ,fun j ↦ ?_⟩
    by_cases h : j = u.1
    · subst j
      have first : ∀ i, unit u i ≠ 0 → u.1 ≤ i := by
        intro i hi
        by_contra h
        exact hi (by simp [unit,(lt_of_not_ge h).ne])
      rw [directed,ite_eq_right (unit_ne u),ite_eq_left first]
      simp [Ne.symm (Fin.succ_ne_zero _)]
    simp [directed,unit,h,Ne.symm h,Ne.symm (Fin.succ_ne_zero _)]
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨w.1.succ,u.1.succ,pair_arc u w lt⟩
  rw [add_comm (unit u) (unit w)]
  exact ⟨u.1.succ,w.1.succ,pair_arc w u gt⟩

private theorem binary_entry {v : Fin n → ℤ} (h : Simple v) (j : Fin n) :
    (directed v j : ZMod 2) = (v j : ZMod 2) := by
  have one : (-1 : ZMod 2) = 1 := by decide
  have nonzero (u : Literal (Fin n)) : (unit u u.1 : ZMod 2) = 1 := by
    cases h : u.2 <;> simp [unit,act,h,one]
  by_cases zero : v j = 0
  · simp [directed,zero]
  have value : (v j : ZMod 2) = 1 := by
    rcases h with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
    · exact (zero rfl).elim
    · by_cases hu : j = u.1
      · exact hu.symm ▸ nonzero u
      exact (zero (by simp [unit,hu])).elim
    by_cases hu : j = u.1
    · subst j
      simpa [unit,ne] using nonzero u
    by_cases hw : j = w.1
    · subst j
      simpa [unit,ne.symm] using nonzero w
    exact (zero (by simp [unit,hu,hw])).elim
  rw [directed,ite_eq_right zero,value]
  split <;> simp [one]

theorem oriented : Oriented := by
  intro m n A h
  choose a b eq using fun e ↦ arc (h e)
  let G : Digraph (n+1) m := ⟨a,b⟩
  have he : (orient A)ᵀ = G.incidence.submatrix Fin.succ id :=
    Matrix.ext fun j e ↦ eq e j
  exact ⟨he.symm ▸ (incidence_tu G).submatrix Fin.succ id,
    Matrix.ext fun e j ↦ binary_entry (h e) j⟩

private theorem restrict_unit {s : Fin p → Fin n} (inj : Function.Injective s)
    (u : Literal (Fin n)) :
    unit u ∘ s = 0 ∨ ∃ v, unit u ∘ s = unit v ∧ s v.1 = u.1 := by
  by_cases hit : u.1 ∈ Set.range s
  · obtain ⟨j,hj⟩ := hit
    refine .inr ⟨(j,u.2),?_,hj⟩
    funext i
    simp [unit,← hj,inj.eq_iff]
  exact .inl (funext fun i ↦ by simp [unit,show s i ≠ u.1 from fun h ↦ hit ⟨i,h⟩])

theorem simple_select {A : Matrix (Fin m) (Fin n) ℤ} {s : Fin p → Fin n}
    (h : ∀ i, Simple (A i)) (inj : Function.Injective s) :
    ∀ i, Simple (A.submatrix id s i) := by
  intro i
  change Simple (A i ∘ s)
  generalize hv : A i = v
  have simple := hv ▸ h i
  rcases simple with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
  · exact .inl rfl
  · rcases restrict_unit inj u with zero | ⟨a,ha,_⟩
    · exact .inl zero
    exact .inr (.inl ⟨a,ha⟩)
  change Simple (unit u ∘ s + unit w ∘ s)
  rcases restrict_unit inj u with hu | ⟨a,hu,ha⟩ <;>
    rcases restrict_unit inj w with hw | ⟨b,hw,hb⟩ <;> rw [hu,hw]
  · exact .inl (zero_add _)
  · exact .inr (.inl ⟨b,zero_add _⟩)
  · exact .inr (.inl ⟨a,add_zero _⟩)
  exact .inr (.inr ⟨a,b,fun eq ↦ ne (ha.symm.trans ((congrArg s eq).trans hb)),rfl⟩)

private theorem tu_rank {T : Matrix (Fin m) (Fin n) ℤ} (tu : Tᵀ.IsTotallyUnimodular) :
    (T.map (Int.castRingHom (ZMod 2))).rank = finrank ℚ (Cap.rowSpace Tᵀ) := by
  rw [← Saturation.finrank_modTwo, (Binary.tu_lift tu).2, Binary.rowSpace,
    transpose_map,row_transpose,rank_eq_finrank_span_cols]

theorem selected : Selected := by
  intro m n p A h s chosen
  obtain ⟨tu,eq⟩ := oriented A h
  have full : Cap.Presents ((orient A)ᵀ.submatrix s id)
      (Cap.rowSpace ((orient A)ᵀ.submatrix s id)) := ⟨chosen.full,rfl⟩
  refine ⟨(criterion _ (simple_select h chosen.inj)).mpr ?_,?_⟩
  · let M := (A.submatrix id s).map (Int.castRingHom (ZMod 2))
    have rank : M.rank = p := by
      have same : M = ((orient A).submatrix id s).map (Int.castRingHom (ZMod 2)) :=
        congrArg (fun B ↦ B.submatrix id s) eq.symm
      rw [same,tu_rank (T := (orient A).submatrix id s) (tu.submatrix s id)]
      exact full.dim
    have inj : Function.Injective M.mulVec := by
      rw [mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,Set.finrank,
        ← rank_eq_finrank_span_cols,Fintype.card_fin,rank]
    exact fun x hx ↦ inj (hx.trans (mulVec_zero M).symm)
  rw [← eq,tu_rank tu,← chosen.span,full.dim]

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
