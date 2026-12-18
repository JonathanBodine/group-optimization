import GroupOptimization.Recognition.Streams
import GroupOptimization.Recognition.RecordProgram

/-!
# Charging a stream of records

A replay from the beginning for each requested index is sufficient.
Only the unconsumed suffix crosses an iteration boundary. This gives
uniform charges on all token streams, including malformed ones.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Recognition

universe w

variable {Ω : Type w} {E : Env Ω} {x : Ω → List ℤ} {n : Ω → ℕ}

theorem cursor {s : Ω → ℕ → List ℤ}
    (hx : SP E (fun u ↦ .tokens (x u)))
    (hn : SP E (fun u ↦ .idx (n u)))
    (h₀ : ∀ u, s u 0 = x u) (hs : ∀ u i, (s u i).Sublist (x u))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) → SP D (fun i ↦ .tokens (s i.1 i.2.val)) →
      SP D (fun i ↦ .tokens (s i.1 (i.2.val+1)))) :
    SP E (fun u ↦ .tokens (s u (n u))) := by
  refine hx.share fun D l h hw ↦ ?_
  refine (hn.pull l).fold (s := fun u i ↦ .tokens (s u i))
    (h.congr fun _ ↦ by rw [h₀]) ⟨?_, ?_⟩ (fun _ r ↦ body _ (r.trans l))
  · refine (h.words.pull Sigma.fst).mono fun i ↦ ?_
    have := (hs i.1 i.2.val).length_le
    simp [Value.tokens, Value.list, Value.words]
    omega
  · refine ((hw.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ ?_
    exact Value.list_width fun _ ha ↦
      (Value.list_mem (enc := fun z : ℤ ↦ Value.rat z) ((hs i.1 i.2.val).subset ha)).2

variable {α : Type} {read : List ℤ → α} {record : α → List ℚ} {enc : α → Value}

theorem streamRest (hx : SP E (fun u ↦ .tokens (x u)))
    (hn : SP E (fun u ↦ .idx (n u)))
    (len : ∀ {U : Type w} {D : Env U} {x : U → List ℤ}, SP D (fun u ↦ .tokens (x u)) →
      SP D (fun u ↦ .idx (record (read (x u))).length)) :
    SP E (fun u ↦ .tokens (rest read record (n u) (x u))) := by
  refine cursor (s := fun u i ↦ rest read record i (x u)) hx hn (fun _ ↦ rfl)
    (fun _ _ ↦ rest_le ..) ?_
  intro _ _ _ h
  exact (h.listDrop (len h)).congr fun _ ↦ by
    rw [rest, rest, Function.iterate_succ_apply']
    rfl

theorem streamBatch (hx : SP E (fun u ↦ .tokens (x u)))
    (hn : SP E (fun u ↦ .idx (n u)))
    (len : ∀ {U : Type w} {D : Env U} {x : U → List ℤ}, SP D (fun u ↦ .tokens (x u)) →
      SP D (fun u ↦ .idx (record (read (x u))).length))
    (item : ∀ {U : Type w} {D : Env U} {x : U → List ℤ}, SP D (fun u ↦ .tokens (x u)) →
      SP D (fun u ↦ enc (read (x u)))) :
    SP E (fun u ↦ .list enc (Recognition.batch read record (n u) (x u))) := by
  refine toList (e := fun _ ↦ enc)
    (x := fun u (i : Fin (n u)) ↦ read (rest read record i.val (x u))) ?_
  exact hn.vec fun _ l hi ↦ item ((hx.pull l).streamRest hi len)

end GroupOptimization.GroupSFM.Machine.Run
