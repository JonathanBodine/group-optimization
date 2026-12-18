import GroupOptimization.Computation.RationalSize

namespace GroupOptimization.RationalTape

theorem reach_trans {ι} {f : Word → Bool} {spec : Calls ι}
    {k s t l u v j z} (h : Reach f spec k s t l u) (g : Reach f spec l u v j z) :
    Reach f spec k s (t ++ v) j z := by
  induction h with
  | refl => exact g
  | next hs _ ih => exact .next hs (ih g)
  | call hs hc _ ih => simpa using Reach.call hs hc (ih g)

theorem fits_putRat {s : Store} {b : ℕ} (h : Fits s b) (j : ℕ) {q : ℚ}
    (hq : ratSize q ≤ b) : Fits (s.putRat j q) b := by
  refine ⟨?_, h.2⟩
  intro tape pos
  by_cases ht : tape = j
  · subst tape
    by_cases hp : pos = (s.rat j).pos <;> simp [Store.putRat, Tape.write, hp, hq, h.1]
  · simpa [Store.putRat, ht] using h.1 tape pos

private theorem fits_move {s : Store} {b : ℕ} (h : Fits s b) (j : ℕ) (d : Dir) :
    Fits {s with rat := Function.update s.rat j ((s.rat j).move d)} b := by
  refine ⟨?_, h.2⟩
  intro tape pos
  by_cases ht : tape = j <;> simp [ht, Tape.move, h.1]

private def WriteOK (e : Event) (b : ℕ) := ∀ q, e.rational = some q → ratSize q ≤ b

private theorem fits_primitive {ι f s e u k d} {rest : Stack ι} {b : ℕ} (i : Instr)
    (h : primitive i (.live f) s k = .next e u rest d)
    (hin : Fits s b) (hw : WriteOK e b) : Fits u b := by
  cases i with
  | literal | copy =>
    cases h
    exact fits_putRat hin _ (hw _ rfl)
  | field =>
    unfold primitive at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact fits_putRat hin _ (hw _ rfl)
  | ratMove =>
    cases h
    exact fits_move hin _ _
  | emitRat =>
    cases h
    exact ⟨hin.1, fun q hq => (List.mem_cons.mp hq).elim
      (fun he => he ▸ hw _ rfl) (hin.2 q)⟩
  | compare | bitMove | bitRead | bitWrite | setFlag | push | pop | pending | ask | emitTag =>
    cases h
    exact hin

private theorem fits_step {ι f s e u rest d} {k : Stack ι} {b : ℕ}
    (h : step (.live f) s k = .next e u rest d) (hin : Fits s b) (hw : WriteOK e b) :
    Fits u b := by
  rcases k with _ | ⟨o, k⟩
  · cases h
  cases o with
  | none => cases h; exact hin
  | some c =>
    cases c <;> try exact fits_primitive _ h hin hw
    all_goals cases h
    all_goals exact hin

theorem prefixSizes : PrefixSizes := by
  intro f k rest s z t bound h
  induction h with
  | refl => exact fun h _ => h
  | call _ hc => exact nomatch hc
  | @next k s e u rest t k' z hs _ ih =>
    intro hin hw
    apply ih
    · apply fits_step hs hin
      intro q he
      exact hw q (by simp [he])
    · intro q hq
      exact hw q (by cases hr : e.rational <;> simp [hr, hq])

/-- Transport a single transition to a different continuation representation. -/
private def transport {ι κ : Type} (stack : Stack ι → Stack κ)
    (hole : ι → Stack ι → Step κ) : Step ι → Step κ
  | .next e u k d => .next e u (stack k) d
  | .call i k => hole i k
  | .fault => .fault
  | .halt => .halt
  | .awaiting w => .awaiting w

private theorem primitive_transport {ι κ : Type} (g : Stack ι → Stack κ)
    (hole : ι → Stack ι → Step κ) (k : Stack ι) (f : Word → Bool) (s : Store) (i : Instr) :
    primitive i (.live f) s (g k) = transport g hole (primitive i (.live f) s k) := by
  cases i <;> simp only [primitive] <;> (try split) <;> rfl

private theorem step_append {ι} (f : Word → Bool) (s : Store) {k : Stack ι} (hk : k ≠ [])
    (suffix : Stack ι) : step (.live f) s (k ++ suffix) =
      transport (· ++ suffix) (fun i rest => .call i (rest ++ suffix)) (step (.live f) s k) := by
  rcases k with _ | ⟨_ | c, k⟩
  · exact (hk rfl).elim
  · rfl
  cases c with
  | op i => exact primitive_transport (· ++ suffix) _ k f s i
  | loop _ => cases hf : s.flag <;> simp [step, hf, transport]
  | skip | seq | branch | invoke | hole => rfl

theorem reach_suffix {f k s t l z} (h : Reach f noCalls k s t l z) (suffix : Stack Empty) :
    Reach f noCalls (k ++ suffix) s t (l ++ suffix) z := by
  induction h with
  | refl => exact .refl _ _
  | call _ hc => exact nomatch hc
  | next hs _ ih =>
    apply Reach.next _ ih
    rw [step_append _ _ (by rintro rfl; cases hs), hs]
    rfl

/-! The fixed dot product. Each loop invariant describes the unread suffix on the
three input tapes. It also identifies the accumulator with the sum of the consumed pairs. -/

end GroupOptimization.RationalTape
