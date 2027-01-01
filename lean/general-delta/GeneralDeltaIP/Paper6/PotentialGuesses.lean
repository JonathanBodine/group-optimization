import GeneralDeltaIP.Paper6.PotentialSwitch

/-! # Listing the possible overrides of at most a fixed number of choices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem ofFnCode {A : Type} {n : ℕ} (e : A → Value) (f : Fin n → A) :
    Value.vec n (fun j ↦ e (f j)) = .list e (List.ofFn f) := by
  refine Value.vec_eq List.length_ofFn.symm fun i j h ↦ ?_
  rw [List.get_eq_getElem,List.getElem_ofFn]
  rw [show i = ⟨j.val,_⟩ from Fin.ext h]

namespace Sparse

variable {s : ℕ} (m : Fin s → ℕ)

abbrev Choice := ∀ j, Fin (m j + 1)
def empty : Choice m := fun j ↦ Fin.last (m j)
def put (g : Choice m) (j : Fin s) (v : Fin (m j)) : Choice m := Function.update g j v.castSucc
def extend (g : Choice m) : List (Choice m) := g ::
  (List.ofFn fun j ↦ List.ofFn (put m g j)).flatten

def guesses : ℕ → List (Choice m)
  | 0 => [empty m]
  | t+1 => ((guesses t).map (extend m)).flatten

def spec (S : Finset (Fin s)) (v : ∀ j, Fin (m j)) : Choice m :=
  fun j ↦ if j ∈ S then (v j).castSucc else Fin.last (m j)

theorem covers (v : ∀ j, Fin (m j)) (t : ℕ) (S : Finset (Fin s)) (h : S.card ≤ t) :
    spec m S v ∈ guesses m t := by
  induction t generalizing S with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [guesses,e]
    funext j
    simp [spec,empty]
  | succ t ih =>
    rw [guesses]
    by_cases e : S.Nonempty
    · obtain ⟨j,hj⟩ := e
      have k : (S.erase j).card ≤ t := by rw [card_erase_of_mem hj]; omega
      have eq : put m (spec m (S.erase j) v) j (v j) = spec m S v := by
        funext i
        by_cases p : i = j
        · subst i
          simp [put,spec,hj]
        simp [put,spec,p]
      refine List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,ih _ k,rfl⟩,List.mem_cons.mpr (.inr ?_)⟩
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨v j,eq⟩⟩
    have k : S.card ≤ t := by simp [not_nonempty_iff_eq_empty.mp e]
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,ih _ k,rfl⟩,List.mem_cons.mpr (.inl rfl)⟩

def code (g : Choice m) := Value.vec s fun i ↦ .idx (g i).val
def widths := Value.vec s fun i ↦ .idx (m i)

variable {Ω : Type} {E : Env Ω} {s : Ω → ℕ} {m : ∀ i, Fin (s i) → ℕ} {g : ∀ i, Choice (m i)}

theorem putCode {j : ∀ i, Fin (s i)} {v : ∀ i, Fin (m i (j i))}
    (arg : SP E (fun i ↦ code (m i) (g i))) (k : SP E (fun i ↦ .idx (j i).val))
    (u : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ code (m i) (put (m i) (g i) (j i) (v i))) := by
  refine arg.len.vec fun _ l a ↦ ?_
  have old := (arg.pull l).get (i := fun i ↦ i.2) a
  refine ((a.eqFin (k.pull l)).ite (u.pull l) old).congr fun i ↦ ?_
  obtain ⟨i,a⟩ := i
  by_cases eq : a = j i
  · subst a
    simp [put]
  simp [put,eq]

theorem extendCode (h : SP E (fun i ↦ widths (m i))) (arg : SP E (fun i ↦ code (m i) (g i))) :
    SP E (fun i ↦ .list (code (m i)) (extend (m i) (g i))) := by
  have rows : SP E (fun i ↦ .vec (s i) fun j ↦ .list (code (m i)) (List.ofFn (put (m i) (g i) j))) := by
    refine h.len.vec fun F l k ↦ ?_
    have count := (h.pull l).get (i := fun i ↦ i.2) k
    have a : SP F (fun i ↦ .vec (m i.1 i.2) fun v ↦ code (m i.1) (put (m i.1) (g i.1) i.2 v)) := count.vec
      fun _ r v ↦ putCode (arg.pull (r.trans l)) (k.pull r) v
    exact a.congr fun i ↦ ofFnCode _ _
  have full := rows.congr fun i ↦ ofFnCode (.list (code (m i))) (fun j ↦ List.ofFn (put (m i) (g i) j))
  exact full.flattenList.cons arg

theorem guessCode (t : ℕ) (h : SP E (fun i ↦ widths (m i))) :
    SP E (fun i ↦ .list (code (m i)) (guesses (m i) t)) := by
  induction t with
  | zero => exact single (e := fun i ↦ code (m i)) (x := fun i ↦ empty (m i)) h
  | succ t ih =>
    have l := ih.listMap (f := fun i ↦ extend (m i)) (d := fun i ↦ Value.list (code (m i)))
      fun _ r z ↦ extendCode (h.pull r) z
    exact l.flattenList

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
