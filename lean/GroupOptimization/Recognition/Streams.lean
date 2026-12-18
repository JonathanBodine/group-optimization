import GroupOptimization.Recognition.Records

/-!
# A finite sequence of self-delimiting records

The cursor always keeps a suffix of the input. The number of
iterations is supplied separately and does not depend on successful
decoding. This distinction matters for truncated streams.
-/

namespace GroupOptimization.Recognition

variable {α : Type} (read : List ℤ → α) (record : α → List ℚ)

def step (x : List ℤ) := x.drop (record (read x)).length

def rest (k : ℕ) (x : List ℤ) := (step read record)^[k] x

def batch (k : ℕ) (x : List ℤ) :=
  List.ofFn fun i : Fin k ↦ read (rest read record i.val x)

theorem rest_le (k : ℕ) (x : List ℤ) : (rest read record k x).Sublist x := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [rest, Function.iterate_succ_apply', step]
    exact (List.drop_sublist ..).trans ih

theorem batch_succ (k : ℕ) (x : List ℤ) :
    batch read record (k+1) x = read x :: batch read record k (step read record x) := by
  simp [batch, List.ofFn_succ, rest, Function.iterate_succ_apply]

theorem read_stream (ys : List α) (x : List ℤ)
    (h : ∀ a ∈ ys, ∀ z, read (pack (record a) ++ z) = a) :
    let q := pack (ys.flatMap record) ++ x
    batch read record ys.length q = ys ∧ rest read record ys.length q = x := by
  dsimp only
  induction ys with
  | nil => simp [batch, rest, pack]
  | cons a ys ih =>
    let p := pack (ys.flatMap record) ++ x
    have he : read (pack (record a) ++ p) = a := h _ List.mem_cons_self _
    have ht : step read record (pack (record a) ++ p) = p := by
      rw [step, he]
      exact List.drop_left' (by simp [pack])
    have hp : pack ((a :: ys).flatMap record) ++ x = pack (record a) ++ p := by
      simp [pack, p]
    obtain ⟨hb, hr⟩ := ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    rw [hp, List.length_cons, batch_succ, he, ht, rest, Function.iterate_succ_apply, ht]
    exact ⟨congrArg (a :: ·) hb, hr⟩

theorem stream_length {ys : List α} (h : ∀ a, 0 < (record a).length) :
    ys.length ≤ (pack (ys.flatMap record)).length := by
  induction ys with
  | nil => exact le_rfl
  | cons a ys ih =>
    have ha := h a
    simp only [List.flatMap_cons, pack, List.length_map, List.length_append, List.length_cons]
      at ih ⊢
    omega

end GroupOptimization.Recognition
