import GroupOptimization.Tape.Slices

/-!
# Reading a sequence of framed words

The machine stores the parse of the current suffix and that of
its tail. Missing payload bits in incomplete frames are read as
zero. Thus the parser has meaning and a polynomial charge even for
an arbitrary timeout string.
-/

namespace GroupOptimization.GroupSFM.Machine

open Turing.MultiTapeTM

namespace Tape

def pushBit (b : Bool) (xs : List (List Bool)) := (b :: xs.headD []) :: xs.tail

def fields : List Bool → List (List Bool)
  | [] => []
  | [true] => [[false]]
  | false :: xs => [] :: fields xs
  | true :: b :: xs => pushBit b (fields xs)

theorem fields_true (xs : List Bool) :
    fields (true :: xs) = pushBit (xs.headD false) (fields xs.tail) := by
  cases xs <;> rfl

theorem fields_frame (x y : List Bool) : fields (frame x ++ y) = x :: fields y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change pushBit b (fields (frame x ++ y)) = _
    rw [ih]
    rfl

theorem fields_list (x : List (List Bool)) : fields (encList encBits x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [encList_cons, fields_frame, ih]
    rfl

theorem fields_bounds (x : List Bool) :
    (fields x).length ≤ x.length ∧ ∀ y ∈ fields x, y.length ≤ x.length := by
  induction x using fields.induct with
  | case1 => simp [fields]
  | case2 => simp [fields]
  | case3 xs ih =>
    exact ⟨Nat.succ_le_succ ih.1, fun y hy ↦ by
      rw [fields] at hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact Nat.zero_le _
      · exact (ih.2 y h).trans (Nat.le_succ _)⟩
  | case4 b xs ih =>
    rw [fields, pushBit]
    have hl : ((fields xs).headD []).length ≤ xs.length := by
      cases h : fields xs with
      | nil => exact Nat.zero_le _
      | cons a ys => exact ih.2 a (by simp [h])
    constructor
    · simp only [List.length_cons, List.length_tail]
      have := ih.1
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · simp only [List.length_cons]
        omega
      · exact (ih.2 _ (List.mem_of_mem_tail h)).trans (by simp; omega)

abbrev packets := Value.list bits

def suffix (x : List Bool) : Value :=
  .pair (.bit (x.headD false)) (.pair (packets (fields x)) (packets (fields x.tail)))

theorem packet_words {x : List Bool} {n : ℕ} (hx : x.length ≤ n) :
    (packets (fields x)).words ≤ n * (n+n+1) + n + 1 := by
  have h := fields_bounds x
  refine (Value.list_words (enc := bits) (xs := fields x) (w := n+n+1)
    fun y hy ↦ by rw [bits_words]; have := h.2 y hy; omega).trans ?_
  have hl := h.1.trans hx
  gcongr

theorem suffix_words {x : List Bool} {n : ℕ} (hx : x.length ≤ n) :
    (suffix x).words ≤ 2*(n*(n+n+1)+n+1)+3 := by
  have h := packet_words hx
  have ht := packet_words (x := x.tail) (n := n) (by simp; omega)
  simp only [suffix, Value.words]
  omega

theorem suffix_width (x : List Bool) : (suffix x).width = 0 := by
  simp [suffix, packets, bits, Value.width, Value.list]

end Tape

namespace Run

open Tape

variable {Ω : Type*} {E : Env Ω} {x : Ω → List Bool}

theorem bitFields (h : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ packets (fields (x u))) := by
  suffices hs : SP E (fun u ↦ suffix (x u)) from hs.snd.fst
  have ht := h.len.idx_time
  have hn := nil E (A := fun _ ↦ List Bool) (fun _ ↦ bits)
  refine h.scan (g := fun _ ↦ suffix) ((no E).both (hn.both hn)) ⟨?_, ?_⟩ ?_
  · have hp := ((ht.mul ((ht.add ht).add (.const 1))).add ht).add (.const 1)
    exact ((((Small.const 2).mul hp).add (.const 3)).pull Sigma.fst).mono
      fun i ↦ suffix_words (by rw [List.length_drop]; omega)
  · simp only [suffix_width]
    exact .const 0
  · intro D _ b xs hb hs
    have hp := hs.snd.snd
    have ht := hp.listTail.cons ((hp.listHead (fixedBits D [])).cons hs.fst)
    have hf := hs.snd.fst.cons (fixedBits D [])
    have hv : SP D (fun i ↦ packets (fields (b i :: xs i))) :=
      (hb.holds.ite ht hf).congr fun i ↦ by
        cases b i with
        | false => rfl
        | true => rw [fields_true]; rfl
    exact hb.both (hv.both hs.snd.fst)

end Run
end GroupOptimization.GroupSFM.Machine
