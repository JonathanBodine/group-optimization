import TrimodularChallenges.Reduction
import TrimodularIP.SingleCall.Reduction

/-! # Proposition 2.3 · Decoding and sizing the optional request -/

namespace GroupOptimization.TrimodularIP

open IP Polyhedra GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-- The objective and offset lengths give the dimensions even for empty
matrices. The bit mask recovers the exact set of fixed rows. -/
theorem UnitBox.encoded_unique {r l r' l' : ℕ} {X : UnitBox (Fin r) l}
    {Y : UnitBox (Fin r') l'} {w : Vec ℤ l} {v : Vec ℤ l'}
    (h : X.encoded w = Y.encoded v) :
    r = r' ∧ l = l' ∧ HEq X Y ∧ HEq w v := by
  rcases X with ⟨Q,a,F⟩
  rcases Y with ⟨Q',a',F'⟩
  simp only [UnitBox.encoded,Value.pair.injEq] at h
  obtain ⟨hq,ha,hf,hw⟩ := h
  have hr : r = r' := (Value.vec.inj ha).1
  have hl : l = l' := (Value.vec.inj hw).1
  subst r' l'
  have ivec {n : ℕ} {u v : Vec ℤ n} (e : Value.integerVector u = .integerVector v) :
      u = v := by
    have he := eq_of_heq (Value.vec.inj e).2
    exact funext fun j ↦ Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun he j))
  have mat : Q = Q' := by
    have e := eq_of_heq (Value.vec.inj hq).2
    exact Matrix.ext fun i j ↦ congrFun (ivec (congrFun e i)) j
  have mask : F = F' := by
    have e := eq_of_heq (Value.vec.inj hf).2
    exact Set.ext fun i ↦ by simpa using Value.bit.inj (congrFun e i)
  obtain rfl := ivec ha
  obtain rfl := ivec hw
  subst Q' F'
  exact ⟨rfl,rfl,HEq.rfl,HEq.rfl⟩

theorem UnitBox.encoded_words {r l : ℕ} (X : UnitBox (Fin r) l) (w : Vec ℤ l) :
    (X.encoded w).words = 2 * r * l + 6 * r + 2 * l + 7 := by
  simp [UnitBox.encoded,Value.words,Value.integerMatrix,Value.integerVector,Value.rats]
  ring

/-- Unpack the two possibilities of the reduction. In the request case
the decoder receives the original input and any correct solver reply. -/
theorem shortUnitReduction : ShortUnitReduction := by
  refine ⟨?_,SingleCall.compose⟩
  obtain ⟨prepare,decode,d,e,f,g,k,h⟩ := SingleCall.timed
  refine ⟨prepare,decode,d,e,f,g,k,fun I hI ↦ ?_⟩
  obtain ⟨q,dim,width,run,next⟩ := h I hI
  cases q with
  | none => exact Or.inl ⟨run,next noResult rfl⟩
  | some q =>
    obtain ⟨hr,hl,rank,minor⟩ := dim
    refine Or.inr ⟨q.m,q.n,q.X,q.w,hr,hl,rank,minor,?_,?_,run,next⟩
    · let b := 7 * I.m * I.n
      rw [UnitBox.encoded_words]
      calc
        _ ≤ 2 * b * b + 6 * b + 2 * b + 7 := by gcongr
        _ ≤ 2 * (b + 2)^2 := by nlinarith
    have tag (v : Value) : withResult v = .pair (.bit true) v := rfl
    simpa [SingleCall.width,SingleCall.message,tag,Value.width] using width

end GroupOptimization.TrimodularIP
