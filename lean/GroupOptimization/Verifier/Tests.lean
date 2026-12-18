import GroupOptimization.Recognition.Layout

/-!
# Finite tests for lists and sparse natural names
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open scoped Classical

variable {Ω : Type*} {E : Env Ω} {α : Type} {enc : α → Value} {x : Ω → List α}
  {R : Ω → α → Prop} [∀ u, DecidablePred (R u)]

theorem forallList (hx : SP E (fun u ↦ .list enc (x u)))
    (body : ∀ D : Env (Steps fun u ↦ (x u).length), Lift D E Sigma.fst →
      SP D (fun i ↦ enc ((x i.1).get i.2)) →
      SP D (fun i ↦ .bit (decide (R i.1 ((x i.1).get i.2))))) :
    SP E (fun u ↦ .bit (decide (∀ a ∈ x u, R u a))) := by
  have h := hx.len.all (R := fun u i ↦ R u ((x u).get i))
    fun D l hi ↦ body D l ((hx.pull l).listGet (i := fun i ↦ i.2) hi)
  refine h.iff fun u ↦ ⟨?_,fun hr i ↦ hr _ ((x u).get_mem i)⟩
  intro hr a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact hr i

theorem existsList (hx : SP E (fun u ↦ .list enc (x u)))
    (body : ∀ D : Env (Steps fun u ↦ (x u).length), Lift D E Sigma.fst →
      SP D (fun i ↦ enc ((x i.1).get i.2)) →
      SP D (fun i ↦ .bit (decide (R i.1 ((x i.1).get i.2))))) :
    SP E (fun u ↦ .bit (decide (∃ a ∈ x u, R u a))) := by
  have h := hx.len.any (R := fun u i ↦ R u ((x u).get i))
    fun D l hi ↦ body D l ((hx.pull l).listGet (i := fun i ↦ i.2) hi)
  refine h.iff fun u ↦ ⟨?_,?_⟩
  · rintro ⟨i,hi⟩
    exact ⟨_, (x u).get_mem i, hi⟩
  rintro ⟨a,ha,hr⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact ⟨i,hr⟩

variable {a b n : Ω → ℕ} {xs : Ω → List ℕ} {f : ∀ u, Fin (n u) → ℕ}

theorem sameName (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    SP E (fun u ↦ .bit (decide (a u = b u))) := (ha.eqQ hb).iff fun _ ↦ Nat.cast_inj

theorem nameMem (ha : SP E (fun u ↦ .rat (a u)))
    (hx : SP E (fun u ↦ .list (fun j : ℕ ↦ .rat j) (xs u))) :
    SP E (fun u ↦ .bit (decide (a u ∈ xs u))) := by
  have h := hx.existsList (R := fun u t ↦ t = a u) fun _ l ht ↦ ht.sameName (ha.pull l)
  exact h.iff fun _ ↦ by simp

theorem injectiveIDs (hf : SP E (fun u ↦ .slotIDs (f u))) :
    SP E (fun u ↦ .bit (decide (Function.Injective (f u)))) := by
  refine (hf.len.all (R := fun u i ↦ ∀ j, f u i = f u j → i = j) ?_).iff fun _ ↦ Iff.rfl
  intro D l hi
  have ha := (hf.pull l).get (i := fun i ↦ i.2) hi
  refine (hf.len.pull l).all fun _ r hj ↦ ?_
  have hb := (hf.pull (r.trans l)).get (i := fun j ↦ j.2) hj
  exact ((ha.pull r).sameName hb).imp ((hi.pull r).eqFin hj)

theorem nodupNames (hx : SP E (fun u ↦ .list (fun j : ℕ ↦ .rat j) (xs u))) :
    SP E (fun u ↦ .bit (decide (xs u).Nodup)) :=
  (injectiveIDs (f := fun u ↦ (xs u).get) hx).iff fun _ ↦
    List.nodup_iff_injective_get.symm

theorem existsFlag (S : Ω → Bool → Prop) [∀ u, DecidablePred (S u)]
    (body : ∀ b, SP E (fun u ↦ .bit (decide (S u b)))) :
    SP E (fun u ↦ .bit (decide (∃ b, S u b))) :=
  ((body false).disj (body true)).iff fun _ ↦ by simp

end GroupOptimization.GroupSFM.Machine.Run
