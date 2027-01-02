import TrimodularIP.Caps.Core

/-! # Uniqueness of a containing double star (§7.4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Finset Function
open scoped Classical

variable {ι α : Type} {S T : Finset ι} {m k D : ℕ}

variable {H G : α → α → Prop} {a b e f z : α}

theorem uniqueAt (hn : NoSingle H) (hy : ∀ {i j}, H i j → H j i)
    (hza : z ≠ a) (he : H z a) (hu : ∀ i, z ≠ i → H z i → i = a) :
    Star H a := by
  have hub (i) (hi : i ≠ a) : H i a := by
    by_cases hz : i = z
    · exact hz.symm ▸ he
    by_contra hh
    exact hn i z a hz hi hza he (fun h ↦ hi (hu i (Ne.symm hz) (hy h))) hh
  intro i j hij
  constructor
  · intro h
    by_contra! he'
    by_cases hzi : z = i
    · subst i; exact he'.2 (hu _ hij h)
    by_cases hzj : z = j
    · subst j; exact he'.1 (hu _ hij.symm (hy h))
    exact hn z i j hzi hzj hij h (fun h ↦ he'.1 (hu _ hzi h)) (fun h ↦ he'.2 (hu _ hzj h))
  rintro (rfl|rfl)
  · exact hy (hub _ hij.symm)
  exact hub _ hij

theorem bothCenters (hn : NoSingle H) (hy : ∀ {i j}, H i j → H j i)
    (hi : NoIsolate H) (hm : ¬ ∃ i, Star H i)
    (hs : ∀ {i j}, H i j → G i j) (hg : DoubleStar G a b)
    (hza : z ≠ a) (hzb : z ≠ b) : H z a := by
  have alt (i) (hzi : z ≠ i) (he : H z i) : i = a ∨ i = b := by
    have := (hg.2 z i hzi).mp (hs he)
    tauto
  by_contra hh
  have one (i) (hzi : z ≠ i) (he : H z i) : i = b :=
    (alt _ hzi he).resolve_left (fun h ↦ hh (h ▸ he))
  obtain ⟨j,hj,he⟩ := hi z
  exact hm ⟨b,uniqueAt hn hy hzb ((one _ hj he) ▸ he) one⟩

theorem doubleSubset [Fintype α] {G' : α → α → Prop} (hc : 5 ≤ Fintype.card α)
    (hn : NoSingle H) (hy : ∀ {i j}, H i j → H j i)
    (hi : NoIsolate H) (hm : ¬ ∃ i, Star H i)
    (hs : ∀ {i j}, H i j → G i j) (hg : DoubleStar G a b)
    (hs' : ∀ {i j}, H i j → G' i j) (hg' : DoubleStar G' e f) : a = e ∨ a = f := by
  have hlt : ({a,b,e,f} : Finset α).card < (univ : Finset α).card := by
    have := card_insert_le a {b,e,f}
    have := card_insert_le b {e,f}
    have := card_insert_le e {f}
    rw [card_univ]
    simp only [card_singleton] at *
    omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hz
  have he := bothCenters hn hy hi hm hs hg hz.1 hz.2.1
  have := (hg'.2 z a hz.1).mp (hs' he)
  tauto

end GroupOptimization.TrimodularIP.Caps
