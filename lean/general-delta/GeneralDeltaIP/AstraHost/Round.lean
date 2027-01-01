import GeneralDeltaIP.AstraHost.Absorb

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # A single round, retaining the state after termination -/

variable {m d n : ℕ}

theorem Sep.compl {A : Mat ℚ d n} {Y : Finset (Fin n)} {k} (s : Sep A k Y) :
    Sep A k Yᶜ := by
  refine ⟨s.2.1,by rw [compl_compl]; exact s.1,?_⟩
  rw [order,compl_compl,add_comm]
  exact s.2.2

def target (C : Config m) (Y : Finset (Fin C.n)) :=
  if C.holds Y then Y else Yᶜ

def prepare {C : Config m} (valid : C.Valid) {k} (h : k ≤ 2)
    (early : Earlier (overQ C.H) k) {Y} (cut : Sep (overQ C.H) k Y) : Stage where
  m := m
  C := C
  valid := valid
  k := k
  Y := target C Y
  small := h
  earlier := early
  cut := by
    unfold target
    split
    · exact cut
    exact cut.compl
  kept := by
    have g := (Shore.anchors (m := m) ⟨C.toBoard,k,Y,h,early,cut⟩).1
    unfold target
    split
    · assumption
    exact not_not.mp (fun a ↦ (by assumption : ¬C.holds Y) (g.mpr a))

structure Round (m : ℕ) where
  C : Config m
  valid : C.Valid

namespace Round

variable (r : Round m)

abbrev A := overQ r.C.H

def hit (k : ℕ) := Sep r.A k (cut r.A k)

def k := if r.hit 0 then 0 else if r.hit 1 then 1 else if r.hit 2 then 2 else 3

theorem earlier : Earlier r.A r.k := by
  have advance (i) (e : Earlier r.A i) (h : ¬r.hit i) (sm : i ≤ 2) : Earlier r.A (i+1) := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with a|rfl
    · exact e _ a
    exact ((cut_ok sm e).resolve_left h).2
  have a : Earlier r.A 0 := fun _ h ↦ (Nat.not_lt_zero _ h).elim
  unfold k
  split
  · exact a
  have b := advance 0 a (by assumption) (by decide)
  split
  · exact b
  have c := advance 1 b (by assumption) (by decide)
  split
  · exact c
  exact advance 2 c (by assumption) (by decide)

theorem found (h : r.k ≤ 2) : r.hit r.k := by
  unfold k at *
  split_ifs at * <;> first | assumption | omega

def pick := cut r.A r.k

abbrev raw (h : r.k ≤ 2) : Shore m := ⟨r.C.toBoard,r.k,r.pick,h,r.earlier,r.found h⟩

def stage (h : r.k ≤ 2) : Stage := prepare r.valid h r.earlier (r.found h)

def advance : Round m :=
  if h : r.k ≤ 2 then ⟨(r.stage h).next,(r.stage h).valid_next⟩ else r

theorem done (h : ¬r.k ≤ 2) : Earlier r.A 3 :=
  fun j hj ↦ r.earlier j (by omega)

theorem shrinks :
    (r.advance.C.d < r.C.d ∨ r.advance = r ∧ Earlier r.A 3) ∧
    r.advance.C.n ≤ r.C.n + 2 ∧ r.advance.C.p + r.advance.C.d = r.C.p + r.C.d ∧
    r.C.e ≤ r.advance.C.e ∧ r.advance.C.e ≤ r.C.e + r.C.n ∧ r.advance.C.t ≤ r.C.t + 1 := by
  rw [advance]
  split
  · rename_i h
    let S := r.stage h
    have f : S.next.d + S.next.p = r.C.d + r.C.p := S.sizes.2.2
    refine ⟨.inl S.sizes.2.1,S.shrink,?_,Nat.le_add_right ..,Nat.add_le_add_left ?_ _,le_rfl⟩
    · exact (Nat.add_comm ..).trans (f.trans (Nat.add_comm ..))
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  exact ⟨.inr ⟨rfl,r.done (by assumption)⟩,Nat.le_add_right ..,rfl,le_rfl,
    Nat.le_add_right ..,Nat.le_add_right ..⟩

end Round

end GroupOptimization.GeneralDeltaIP.Astra.Host
