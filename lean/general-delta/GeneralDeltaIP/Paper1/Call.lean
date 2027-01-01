import GeneralDeltaIP.Paper1.ReadPoint
import GeneralDeltaIP.FiberCode.Iterate
import GeneralDeltaIP.FiberCode.Branch

/-! # One separation call and the uniform local time bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

variable {D g K R B : ℕ}
open RationalTape

theorem Admissible.least (h : I.Admissible D g K R B) (hB : 0 < B)
    (a : I.Prefix m xs qs) : m ≤ ceiling R g B := by
  obtain ⟨k,hk,hub,s⟩ := bounded_period h.rank h.group hB h.split h.nonneg
  exact (no_earlier a hk s).trans hub

theorem Admissible.pos (h : I.Admissible D g K R B) (y) (hy : I.X y) : 0 < I.profit y := by
  obtain ⟨c,hc⟩ := h.digits
  exact (refine_radix hc).1 y hy.1

theorem Admissible.decode (h : I.Admissible D g K R B) : I.decodes :=
  decode_radix h.digits.choose_spec

theorem Admissible.qpos (h : I.Admissible D g K R B) : 0 < I.J.S :=
  lt_of_lt_of_le (by decide : 0 < 2) h.digits.choose_spec.1

structure Call (F : Ω → Slice) (D g K R B : ℕ) where
  index : Ω
  valid : (F index).Admissible D g K R B
  m : ℕ
  xs : List (F index).Point
  pre : ∃ qs, (F index).Prefix m xs qs

namespace Call

variable {F : Ω → Slice} (a : Call F D g K R B)

abbrev slice := F a.index

def input := Value.pair a.slice.input (.pair (.idx a.m) (Gain.WordList.encode a.xs))

def budget := size a.slice.input

theorem fuel_time : Time (budget (F := F) (D := D) (g := g) (K := K) (R := R) (B := B))
    (fun i ↦ fuel K R i.slice.J.n) := by
  let src := fun i : Call F D g K R B ↦ i.slice.input
  have arg : Binary src src := Act.arg _ rfl
  exact indexBound (Binary.map arg.fst.fst arg.snd.fst fun _ t ↦ fuel_code K R t.len)

theorem length_le : a.xs.length ≤ fuel K R a.slice.J.n := by
  obtain ⟨qs,h⟩ := a.pre
  have := room a.valid.range a.valid.rank h
  have := (good h).count
  unfold slice
  omega

theorem mod_le : a.m ≤ fuel K R a.slice.J.n := by
  obtain ⟨qs,h⟩ := a.pre
  have := room a.valid.range a.valid.rank h
  have := (good h).count
  unfold slice
  omega

theorem stored (y) (hy : y ∈ a.xs) : a.slice.X y :=
  ((good a.pre.choose_spec).stored y hy).1

theorem vector_size {I : Slice} {y : I.Point} (hv : I.Admissible D g K R B) (h : I.X y) :
    (Value.integerVector y).width ≤ I.J.S + 3 := by
  refine Value.rats_width fun j ↦ ?_
  have h1 : 0 ≤ y j := h.1.1 j
  have h2 := (h.1.2 j).trans_lt (hv.digits.choose_spec.2.1 j)
  simp only [ratSize,Rat.num_intCast,Rat.den_intCast]
  have hlt : (y j).natAbs < I.J.S := by
    exact Int.ofNat_lt.mp (by rw [Int.natCast_natAbs,abs_of_nonneg h1]; exact h2)
  have hsize := (Nat.size_le_self _).trans hlt.le
  have : (1 : ℕ).size = 1 := by decide
  omega

theorem list_size : size (Gain.WordList.encode a.xs) ≤
    a.xs.length * (a.slice.J.n + a.slice.J.n + 1) + a.xs.length + 1 + (a.slice.J.S + 3) := by
  apply Nat.add_le_add
  · exact Value.list_words (enc := Value.integerVector) (xs := a.xs) fun _ _ ↦
      by simp [Value.integerVector]
  exact Value.list_width (enc := Value.integerVector) (xs := a.xs) fun y hy ↦
    vector_size a.valid (a.stored y hy)

theorem input_time : Time (budget (F := F) (D := D) (g := g) (K := K) (R := R) (B := B))
    (fun i ↦ size i.input) := by
  let src := fun i : Call F D g K R B ↦ i.slice.input
  have arg : Binary src src := Act.arg _ rfl
  have n : Time (fun i ↦ size (src i)) (fun i ↦ i.slice.J.n) := indexBound (Act.len arg.snd.fst)
  have s : Time (fun i ↦ size (src i)) (fun i ↦ i.slice.J.S) := indexBound arg.fst.snd.snd.fst
  have l := fuel_time (F := F) (D := D) (g := g) (K := K) (R := R) (B := B)
  have x := l.mono length_le
  have m := l.mono mod_le
  have b := ((((x.mul ((n.add n).add (.const 1))).add x).add (.const 1)).add
    (s.add (.const 3))).mono list_size
  refine ((Small.base.add (((m.add (.const 1)).add b).add (.const 1))).add (.const 1)).mono
    fun i ↦ (size_pair _ _).trans ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact (size_pair _ _).trans (by simp [size,Value.words,Value.width])

theorem uniform (F : Ω → Slice) (hD : 0 < D) (hg : 0 < g) (hB : 0 < B) (K R : ℕ) :
    ∃ (q : ∀ i : Call F D g K R B, i.slice.Query) (d : ℕ),
      (Binary input fun i ↦ (q i).encode) ∧ ∀ i, (q i).sound i.m i.xs ∧
        size (q i).encode ≤ (size i.slice.input + 2)^d := by
  let S := Call F D g K R B
  let A := fun i : S ↦ i.slice
  have arg : Binary (input (F := F) (D := D) (g := g) (K := K) (R := R) (B := B)) input := Act.arg _ rfl
  obtain ⟨p,hp,min⟩ := lp_act (A := A) (ys := fun i : S ↦ i.xs)
    arg.fst arg.snd.fst arg.snd.snd (fun i ↦ i.valid.range) stored
  have pos (i : S) := (good i.pre.choose_spec).pos
  obtain ⟨y,hy,max⟩ := optimize (A := A) (ps := p) hD hg (show 0 < ceiling R g B from Nat.succ_pos _)
    (fun i ↦ i.valid.rank) pos (fun i ↦ i.valid.least hB i.pre.choose_spec)
    (fun i ↦ i.valid.group) (fun i ↦ i.valid.full) (fun i ↦ i.valid.cap) arg.fst arg.snd.fst hp
  let q : ∀ i : S, i.slice.Query := fun i ↦ ⟨i.m,p i,y i⟩
  have h : Binary input (fun i : S ↦ (q i).encode) :=
    arg.snd.fst.pair (Act.pair hp hy)
  obtain ⟨e,he⟩ := h.sized
  have b := ((input_time (F := F) (D := D) (g := g) (K := K) (R := R) (B := B)).add (.const 2)).pow e
  obtain ⟨d,hd⟩ := b
  exact ⟨q,d,h,fun i ↦ ⟨⟨rfl,min i,max i⟩,(he i 0 trivial).trans (hd i 0 trivial)⟩⟩

end Call

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
