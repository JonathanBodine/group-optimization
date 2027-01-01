import GeneralDeltaIP.Paper1.Test

/-! # Storage and semantics of the least-modulus search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

variable {D g K R B d j : ℕ}

def entry (I : Slice) (d : ℕ) := (size I.input + 2)^d

structure History (I : Slice) (d j : ℕ) where
  m : ℕ
  xs : List I.Point
  qs : List I.Query
  len : qs.length = j
  pre : I.Prefix m xs qs
  bound : ∀ q ∈ qs, size q.encode ≤ I.entry d

def pending (I : Slice) (m : ℕ) (xs : List I.Point) (qs : List I.Query) : Value :=
  .pair (.pair (.idx m) (Gain.WordList.encode xs)) (I.transcript qs)

def History.val (h : I.History d j) := I.pending h.m h.xs h.qs

def storage (I : Slice) (d j : ℕ) :=
  (j + 1) * (I.entry d + (I.J.n + I.J.n + 1) + 5) + I.entry d + I.J.S + 12

def Done (I : Slice) (M d j : ℕ) := {v // I.correct M v ∧ size v ≤ I.storage d j}

def Frame (I : Slice) (M d j : ℕ) (v : Value) :=
  (∃ z : I.Done M d j, v = .pair (.bit false) z.val) ∨
  (∃ h : I.History d j, v = .pair (.bit true) h.val)

theorem storage_mono (I : Slice) (d j : ℕ) : I.storage d j ≤ I.storage d (j+1) := by
  unfold storage
  gcongr
  omega

theorem trace_size (h : ∀ q ∈ qs, size q.encode ≤ I.entry d) :
    size (I.transcript qs) ≤ qs.length * I.entry d + qs.length + 1 + I.entry d := by
  exact Nat.add_le_add
    (Value.list_words (enc := Query.encode) (xs := qs) fun q hq ↦
      (Nat.le_add_right _ _).trans (h q hq))
    (Value.list_width (enc := Query.encode) (xs := qs) fun q hq ↦
      (Nat.le_add_left _ _).trans (h q hq))


theorem result_size (a : I.Admissible D g K R B)
    (q : I.Query) {y} (t : I.tight (q.p.val 0) y) :
    size (I.result q.m q.p y) ≤ size q.encode + (I.J.n + I.J.n + 1) + I.J.S + 6 := by
  have p : size (I.pointOut y) ≤ (I.J.n + I.J.n + 1) + I.J.S + 6 := by
    cases y with
    | none => simp only [pointOut,noResult,size,Value.words,Value.width]; omega
    | some x =>
      have w := Call.vector_size a t.1.1
      have l : (Value.integerVector x).words = I.J.n + I.J.n + 1 := by simp [Value.integerVector]
      simp only [size,pointOut,withResult,Value.words,Value.width]
      omega
  simp only [Query.encode,result,size,Value.words,Value.width] at *
  omega

theorem history_size (a : I.Admissible D g K R B) (h : I.History d j) :
    size h.val ≤ I.storage d j := by
  let c : Call (fun _ : Unit ↦ I) D g K R B := ⟨(),a,h.m,h.xs,_,h.pre⟩
  have u : size (Gain.WordList.encode h.xs) ≤
      h.xs.length * (I.J.n + I.J.n + 1) + h.xs.length + 1 + (I.J.S + 3) := c.list_size
  have t := trace_size h.bound
  have v := (good h.pre).count
  have := (good h.pre).pos
  rw [h.len] at v t
  have b := Nat.mul_le_mul_right (I.J.n + I.J.n + 1) (show h.xs.length ≤ j+1 by omega)
  unfold History.val pending
  refine (size_pair _ _).trans ((Nat.add_le_add_right
    (Nat.add_le_add (size_pair _ _) t) 1).trans ?_)
  have i : size (.idx h.m) = h.m + 1 := by simp [size,Value.words,Value.width]
  simp only [i,storage,mul_add,add_mul,one_mul] at *
  omega

theorem done_size (a : I.Admissible D g K R B) {q : I.Query} {y}
    (t : I.tight (q.p.val 0) y) (le : ∀ x ∈ q :: qs, size x.encode ≤ I.entry d) :
    size (.pair (I.result q.m q.p y) (I.transcript (q :: qs))) ≤
      I.storage d (q :: qs).length := by
  have b := le q (by simp)
  have r := result_size a q t
  refine (size_pair _ _).trans ((Nat.add_le_add_right (Nat.add_le_add r (trace_size le)) 1).trans ?_)
  simp only [storage,mul_add,add_mul,one_mul]
  omega

theorem frame_size (a : I.Admissible D g K R B) {v : Value} (h : I.Frame M d j v) :
    size v ≤ I.storage d j + 2 := by
  have pair (b : Bool) (w : Value) : size (.pair (.bit b) w) = size w + 2 := by
    simp [size,Value.words,Value.width]; omega
  rcases h with ⟨z,rfl⟩|⟨u,rfl⟩ <;> rw [pair]
  · exact Nat.add_le_add_right z.2.2 _
  exact Nat.add_le_add_right (history_size a u) _

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
