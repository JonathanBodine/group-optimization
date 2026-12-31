import GeneralDeltaChallenges.GraphEndpoints

/-! # Binary support from two endpoint choices -/

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Gain.Reading ForestCode
open Stable.Box (act)
open scoped Classical

variable {n : ℕ}

private theorem pick_mem (S : Finset (Fin n)) (v : Fin n) (h : S.Nonempty) :
    prefer v S ∈ S := by
  rw [prefer,dite_eq_left h]
  exact S.min'_mem h

private theorem choices (S : Finset (Fin n)) (v j : Fin n)
    (small : S.card ≤ 2) (off : v ∉ S) (ne : v ≠ j) :
    let x := prefer v S
    let y := prefer v (S.erase x)
    j ∈ S ↔ x ≠ y ∧ (x = j ∨ y = j) := by
  let x := prefer v S
  let y := prefer v (S.erase x)
  have candidate (T : Finset (Fin n)) : prefer v T = v ∨ prefer v T ∈ T := by
    by_cases h : T.Nonempty
    · exact Or.inr (pick_mem T v h)
    exact Or.inl (dite_eq_right h)
  constructor
  · intro hj
    have hx : x ∈ S := pick_mem S v ⟨_,hj⟩
    have diff : x ≠ y := by
      rcases candidate (S.erase x) with eq | mem
      · exact fun h ↦ off ((h.trans eq) ▸ hx)
      exact (mem_erase.mp mem).1.symm
    refine ⟨diff,?_⟩
    by_cases eq : x = j
    · exact Or.inl eq
    have hit := mem_erase.mpr ⟨Ne.symm eq,hj⟩
    have one : (S.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
    exact Or.inr (card_le_one.mp one y (pick_mem _ v ⟨_,hit⟩) j hit)
  rintro ⟨_,eq|eq⟩
  · exact eq ▸ (candidate S).resolve_left (fun e ↦ ne (e.symm.trans eq))
  exact eq ▸ mem_of_mem_erase ((candidate (S.erase x)).resolve_left
    (fun e ↦ ne (e.symm.trans eq)))

private theorem sparse (w : Fin n → ℤ) (h : Simple w) : (sites w).card ≤ 2 := by
  apply card_image_le.trans
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,k,_,rfl⟩
  · simp [support]
  · have sub : support (unit i) ⊆ {i.1} := by
      intro j hj
      by_contra bad
      exact (mem_filter.mp hj).2 (by simp [unit,mem_singleton.not.mp bad])
    exact (card_le_card sub).trans (by simp)
  have sub : support (unit i + unit k) ⊆ {i.1,k.1} := by
    intro j hj
    by_contra bad
    simp only [mem_insert,mem_singleton,not_or] at bad
    exact (mem_filter.mp hj).2 (by simp [unit,bad.1,bad.2])
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem endpoints : Endpoints := by
  intro n w h j
  have off : Fin.last n ∉ sites w := by simp [sites,Fin.castSucc_ne_last]
  have iff' := choices (sites w) (Fin.last n) j.castSucc (sparse w h) off
    (Fin.castSucc_ne_last j).symm
  have mem : j.castSucc ∈ sites w ↔ w j ≠ 0 := by simp [sites,support]
  dsimp only at iff'
  unfold right left
  simp only [← iff',mem]
  by_cases zero : w j = 0
  · simp [zero]
  rw [ite_eq_left zero]
  have one : (-1 : ZMod 2) = 1 := by decide
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,k,ne,rfl⟩
  · exact (zero rfl).elim
  · by_cases eq : j = i.1
    · cases b : i.2 <;> simp [unit,eq,b,act,one]
    exact (zero (by simp [unit,eq])).elim
  by_cases eq : j = i.1
  · cases b : i.2 <;> simp [unit,eq,ne,b,act,one]
  by_cases e : j = k.1
  · cases b : k.2 <;> simp [unit,e,ne.symm,b,act,one]
  exact (zero (by simp [unit,eq,e])).elim

end GroupOptimization.GeneralDeltaIP.GraphGuide
