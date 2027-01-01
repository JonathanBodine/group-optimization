import GeneralDeltaIP.Paper1.Call

/-! # Branching on the result of a separation query -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

namespace Query

variable {q : I.Query}

def word (q : I.Query) : I.Point := q.y.getD 0

def bad (q : I.Query) := q.y.isSome = true ∧ I.limit q.p < I.objective q.p ⬝ᵥ q.word

theorem violates (h : q.bad) : q.y = some q.word ∧ I.affine q.p.val q.word < I.profit q.word := by
  have h1 := h.1
  constructor
  · simp only [word]; cases e : q.y <;> simp_all
  exact lt_of_not_ge fun he ↦ h.2.not_ge ((cut q.p q.word).mp he)

theorem clean (h : q.sound m xs) (ok : ¬ q.bad) : I.supports m q.p.val := by
  apply supported h.2.2
  intro y hy
  apply le_of_not_gt
  intro hv
  exact ok ⟨by simp [hy],by simpa [word,hy]⟩

variable {Q : ∀ i, (A i).Query}

theorem data_code (a : SP E fun i ↦ (A i).input) (code : SP E fun i ↦ (Q i).encode) :
    (SP E fun i ↦ .bit (Q i).y.isSome) ∧
      SP E fun i ↦ .integerVector (Q i).word := by
  have h : SP E (fun i ↦ .pair (.bit (Q i).y.isSome)
      (match (Q i).y with | none => .bit false | some x => .integerVector x)) :=
    code.snd.snd.congr fun i ↦ by cases e : (Q i).y <;> simp [pointOut,e,noResult,withResult]
  refine ⟨h.fst,?_⟩
  apply h.fst.holds.branchOn
  · intro _ l
    exact (h.snd.pull l).congr fun i ↦ by
      have := i.property
      cases e : (Q i.val).y <;> simp_all [word]
  intro _ l
  exact (zeroProgram (a.snd.fst.len.pull l)).congr fun i ↦ by
    have := i.property
    cases e : (Q i.val).y <;> simp_all [word]

theorem bad_code (a : SP E fun i ↦ (A i).input) (code : SP E fun i ↦ (Q i).encode) :
    SP E fun i ↦ .bit (decide (Q i).bad) := by
  obtain ⟨b,x⟩ := data_code a code
  have p := code.snd.fst
  have dot := (objective_code (A := A) (ps := fun i ↦ (Q i).p) a p).dot x
  have sl := slope_code (A := A) (ps := fun i ↦ (Q i).p) a p
  have v := sl.snd.dot a.fst.snd.fst.snd
  have z := p.snd.entry (j := fun _ ↦ 0) (.zero E)
  have l := (z.subQ v).subQ (p.fst.mulQ a.snd.snd.fst)
  refine (b.holds.conj (l.ltQ dot)).iff fun i ↦ ?_
  simp only [bad,limit,dotProduct,slope,Int.cast_sub,Int.cast_mul,Int.cast_sum]
  norm_cast

end Query

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
