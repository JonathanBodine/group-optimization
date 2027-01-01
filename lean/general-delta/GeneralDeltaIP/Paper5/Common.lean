import GeneralDeltaIP.Paper5.Subcube

/-! # Lemma 5.6(2) with the displayed pool-size recurrence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
variable {b p q : ℕ}

theorem reindex {V : Type} {d b p q : ℕ} (eq : p = q)
    (f : Fin b → Finset V → ZMod p) (h : ∀ j, Degree d (f j)) :
    ∃ g : Fin b → Finset V → ZMod q, (∀ j, Degree d (g j)) ∧
      ∀ X, (∀ j, g j X = g j ∅) → ∀ j, f j X = f j ∅ := by
  subst p
  exact ⟨f,h,fun _ h ↦ h⟩

theorem commonValue : CommonValue := by
  intro D K qs
  induction qs using List.reverseRecOn with
  | nil =>
    intro _ V _ _ size f _
    have one : 1 ≤ Fintype.card V := size
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp one
    exact ⟨{i},by simp,fun j ↦ Fin.elim0 j⟩
  | append_singleton qs p ih =>
    intro prime V _ _ size f deg
    have : Fact p.Prime := ⟨prime p (by simp)⟩
    let s := qs.foldl (cubeStep D K) 1
    have limit : cubeStep D K s p ≤ Fintype.card V := by
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using size
    let top : Fin (qs ++ [p]).length := ⟨qs.length,by simp⟩
    have last : (qs ++ [p]).get top = p := by simp [top]
    obtain ⟨a,h,back⟩ := reindex last (f top) (deg top)
    obtain ⟨u,one,zero,ne,equal⟩ := subcube a h limit
    let e (i : Fin qs.length) : Fin (qs ++ [p]).length := ⟨i,by simp⟩
    have old (i : Fin qs.length) : (qs ++ [p]).get (e i) = qs.get i := by
      simp [e,List.getElem_append_left]
    choose g low fix using fun i ↦ reindex (old i) (f (e i)) (deg (e i))
    obtain ⟨X,nonempty,hit⟩ := ih (fun q h ↦ prime q (List.mem_append_left _ h))
      (V := Fin s) (Fintype.card_fin s).ge (fun i j T ↦ g i j (u T))
      (fun i j ↦ substitution (low i j) one)
    refine ⟨u X,ne _ nonempty,?_⟩
    intro i
    by_cases l : i.val < qs.length
    · let j : Fin qs.length := ⟨i.val,l⟩
      have ij : i = e j := Fin.ext rfl
      rw [ij]
      exact fix j _ (fun k ↦ by simpa only [zero] using hit j k)
    have it : i = top := by
      apply Fin.ext
      have le := i.isLt
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at le
      change i.val = qs.length
      omega
    subst i
    exact back _ (fun j ↦ equal j X)

end GroupOptimization.GeneralDeltaIP.Paper.S5
