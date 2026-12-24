import TrimodularIP.Program
import GroupOptimization.GroupConstrainedIP.Lemmas.DependentColumnsAndRecognition

/-!
# Proposition 2.3 · Removing lineality and reversing the objective

This is the first reduction of the proposition. The proof adapts the
composition of the two algorithms of Paper II, Lemma H.1, in
`GroupOptimization/GroupConstrainedIP/Dilation.lean` (b26a0a2c1f,
lines 505–508, 568–575 and 700–815). It invokes the proved factorization
and recovery algorithms directly, with no dilation or lower bound on b.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Polyhedra IP Matrix GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine Program
open scoped Classical

/-- The intermediate problem uses the minimization convention of Paper II. -/
def Instance.MinCorrect (I : TrimodularIP.Instance) :=
  Outcome (fun x ↦ I.A *ᵥ x ≤ I.b) (fun d ↦ I.A *ᵥ d ≤ 0) (evaluate I.c.val)

/-- What remains after removing dependent columns. The rank-zero case is included. -/
def FullColumnMin : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : TrimodularIP.Instance, RankMinors I.A 3 →
    (overQ I.A).rank = I.n → Solves q d e (I.m + I.n) I.input I.MinCorrect

namespace Lineality

def unit (n : ℕ) : Labelling.{0} n :=
  ⟨1,Unit,inferInstance,
    ⟨fun _ ↦ (),fun _ ↦ 0,fun _ ↦ Subsingleton.elim _ _,fun _ ↦ Subsingleton.elim _ _⟩,
    0,()⟩


section
variable {p n s : ℕ} {P : Mat ℤ n s} {Q : Mat ℤ s n} {H : Labelling.{0} s}

theorem quotient (hq : QuotientLabels (unit n) H P Q) :
    Subsingleton H.G := by
  obtain ⟨π,hπ,_⟩ := hq
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := hπ a
  obtain ⟨y,rfl⟩ := hπ b
  exact congrArg π (show x = y from @Subsingleton.elim Unit _ _ _)

theorem row (L : Labelling.{0} n) (triv : Subsingleton L.G)
    (A : Mat ℤ p n) (b : Vec ℤ p) (c : Fractions n) :
    RowAnswer L c A (fun _ ↦ none) (some ∘ b) =
      Outcome (fun x ↦ A *ᵥ x ≤ b) (fun d ↦ A *ᵥ d ≤ 0) (evaluate c.val) := by
  have hf : (fun x ↦ Within (fun _ ↦ none) (some ∘ b) (A *ᵥ x) ∧ evaluate L.γ x = L.r) =
      (fun x ↦ A *ᵥ x ≤ b) := by
    funext x
    simp [Within,Pi.le_def,triv.elim (evaluate L.γ x) L.r]
  have hd : (fun z ↦ Recedes (fun _ ↦ none) (some ∘ b) (A *ᵥ z) ∧ evaluate L.γ z = 0) =
      (fun z ↦ A *ᵥ z ≤ 0) := by
    funext z
    simp [Recedes,Pi.le_def,triv.elim (evaluate L.γ z) 0]
  rw [RowAnswer,hf,hd]

private def result (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℚ n) (out : Value) :=
  ∃ a, out = Value.ipAnswer a ∧
    Outcome (fun y ↦ A *ᵥ y ≤ b) (fun d ↦ A *ᵥ d ≤ 0) (evaluate c) a

end

section
variable {Ω : Type*} {E : Env Ω} {p n s : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {b : ∀ i, Vec ℤ (p i)}
  {c : ∀ i, Fractions (n i)} {P : ∀ i, Mat ℤ (n i) (s i)} {Q : ∀ i, Mat ℤ (s i) (n i)}

theorem labels (u : Act E (fun _ ↦ Seed.seed true))
    (hn : Act E (fun i ↦ .idx (n i))) :
    Act E (fun i ↦ (unit (n i)).input) := by
  refine mapAct u hn fun F h ↦ ?_
  have grid : SP F (fun _ ↦ .vec 1 fun _ ↦ .vec 1 fun _ ↦ .idx 0) :=
    (Run.one F).vec fun G _ _ ↦ (Run.one G).vec fun D _ _ ↦ Run.zero D
  have lab : SP F (fun i ↦ .vec (n i) fun _ ↦ .idx 0) := h.vec fun D _ _ ↦ Run.zero D
  exact grid.both (lab.both (Run.zero F))
private theorem intervals (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) :
    Act E (fun i ↦ rowInput (unit (n i)) (c i) (A i) (fun _ ↦ none)
      (some ∘ b i)) := by
  have ends : Act E (fun i ↦ .pair (.ends (fun _ : Fin (p i) ↦ none))
      (.ends (some ∘ b i))) := by
    refine mapAct u hb fun F h ↦ ?_
    refine Run.both (h.len.vec fun D _ _ ↦ ?_) (h.len.vec fun D l hj ↦ ?_)
    · exact ((Run.no D).both (Run.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
    exact (Run.yes D).both ((h.pull l).entry hj)
  exact (labels u hc.fst.len).pair
    (ha.pair (ends.fst.pair (ends.snd.pair hc)))

/-- Apply both maps of Paper II, Lemma H.1, to the upper bounds b. -/
private theorem reduce (solve : FullColumnMin) (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i)))
    (hf : Act E (fun i ↦ factorOutput (P i) (Q i)))
    (hr : ∀ i, (overQ (A i)).rank = s i)
    (hqp : ∀ i, Q i * P i = 1) (he : ∀ i, A i = A i * P i * Q i)
    (hm : ∀ i, RankMinors (A i * P i) 3) (hs : ∀ i, (overQ (A i * P i)).rank = s i) :
    Computes E fun i ↦ result (A i) (b i) (c i).val := by
  let L := fun i ↦ unit (n i)
  let l := fun i (_ : Fin (p i)) ↦ (none : Option ℤ)
  let r := fun i ↦ some ∘ b i
  let src := fun i ↦ factorInput (L i) (c i) (A i) (l i) (r i) (P i) (Q i)
  have input : Act E src := (intervals u ha hb hc).pair hf.snd
  have size := (((indexBound ha.len).add (indexBound hc.fst.len)).add
    (indexBound hf.fst)).add (.const 1)
  obtain ⟨pre,post,program⟩ := removingLineality.2
  obtain ⟨d,e,run⟩ := program Unit
  obtain ⟨out,hout,ok⟩ := subroutine input size fun i ↦
    run _ _ _ (A i) (P i) (Q i) (L i) (c i) (l i) (r i) (.refl Unit) (hr i) (hqp i) (he i).symm
  unfold LinealityReduction at ok
  choose H w ray saved hq _ _ info using ok
  have reduced := actCongr hout fun i ↦ (info i).1
  have arg := reduced.snd.snd.fst.pair (hb.pair reduced.snd.snd.snd.snd.snd)
  obtain ⟨q,dq,eq,applyFull⟩ := solve
  have dim := (indexBound ha.len).add (indexBound hf.fst)
  obtain ⟨reply,hreply,hvalid⟩ := subroutine arg dim fun i ↦
    applyFull ⟨p i,s i,A i * P i,b i,w i⟩ (hm i) (hs i)
  choose a heq valid using hvalid
  have ans (i) : RowAnswer (H i) (w i) (A i * P i) (l i) (r i) (a i) := by
    rw [row (H i) (quotient (hq i))]
    exact valid i
  have data := input.pair (reduced.fst.pair (actCongr hreply heq))
  obtain ⟨z,hz,hz'⟩ := subroutine data (wordBound data) fun i ↦
    (info i).2 (a i) (ans i)
  refine ⟨z,hz,fun i ↦ ?_⟩
  obtain ⟨result,eq,hres,_⟩ := hz' i
  refine ⟨result,eq,?_⟩
  rw [row (L i) (inferInstanceAs (Subsingleton Unit))] at hres
  exact hres

private theorem program (solve : FullColumnMin) (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i)))
    (hm : ∀ i, RankMinors (A i) 3) :
    Computes E fun i ↦ result (A i) (b i) (c i).val := by
  have hn := hc.fst.len
  have size := (indexBound ha.len).add (indexBound hn)
  obtain ⟨q,d,e,run⟩ := removingLineality.1 3 (by decide)
  obtain ⟨out,hout,ok⟩ := subroutine (hn.pair ha) size fun i ↦ run _ _ (A i) (hm i)
  choose P Q info using ok
  have hf := actCongr hout fun i ↦ (info i).1
  exact reduce (P := P) (Q := Q) solve u ha hb hc hf (fun _ ↦ rfl)
    (fun i ↦ (info i).2.1) (fun i ↦ (info i).2.2.1) (fun i ↦ (info i).2.2.2.1)
    (fun i ↦ (info i).2.2.2.2.1)

end

/-- Flip the numerator vector only. Even unreduced fractions are permitted. -/
def reverseCost {n : ℕ} (c : Fractions n) : Fractions n := ⟨-c.num,c.den,c.pos⟩

theorem evaluate_reverse {n : ℕ} (c : Fractions n) (x : Vec ℤ n) :
    evaluate (reverseCost c).val x = -evaluate c.val x := by
  simp [evaluate, reverseCost, Fractions.val, neg_div, Finset.sum_neg_distrib]

theorem correct_reverse (I : TrimodularIP.Instance) (a : Answer I.n) :
    Outcome (fun x ↦ I.A *ᵥ x ≤ I.b) (fun d ↦ I.A *ᵥ d ≤ 0)
      (evaluate (reverseCost I.c).val) a ↔ I.Correct a := by
  cases a <;> simp [Outcome, Instance.Correct, evaluate_reverse]

private theorem flipCost {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {c : ∀ i, Fractions (n i)}
    (u : Act E (fun _ ↦ Seed.seed true)) (hc : Act E (fun i ↦ .fractions (c i))) :
    Act E (fun i ↦ .fractions (reverseCost (c i))) := by
  refine mapAct u hc fun D h ↦ ?_
  refine Run.both (P := fun _ _ ↦ True) ?_ h.snd
  refine h.fst.len.vec fun F l hj ↦ ?_
  exact ((h.fst.pull l).entry hj).negQ.congr fun _ ↦ by simp [reverseCost]

private theorem allCases {Ω : Type*} {E : Env Ω} {I : Ω → TrimodularIP.Instance}
    (solve : FullColumnMin) (arg : Act E (fun i ↦ (I i).input))
    (h : ∀ i, RankMinors (I i).A 3) :
    Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a := by
  refine branchAct arg.snd.snd.fst.len.empty ?_ ?_
  · -- With zero columns the matrix already has full column rank.
    let C := fun i ↦ (I i).n = 0
    have a := actOn arg C
    have dim := (indexBound a.fst.len).add (indexBound a.snd.snd.fst.len)
    obtain ⟨q,d,e,run⟩ := solve
    have hr (i : {i // C i}) : (overQ (I i.val).A).rank = (I i.val).n := by
      have := rank_le_card_width (overQ (I i.val).A)
      rw [Fintype.card_fin] at this
      exact le_antisymm this ((le_of_eq i.property).trans (Nat.zero_le _))
    obtain ⟨z,hz,ok⟩ := subroutine a dim fun i ↦ run (I i.val) (h i.val) (hr i)
    refine ⟨z,hz,fun i ↦ ?_⟩
    obtain ⟨ans,eq,valid⟩ := ok i
    refine ⟨ans,eq,(correct_reverse _ _).mp ?_⟩
    have he : reverseCost (I i.val).c = (I i.val).c := by
      have hn : (I i.val).n = 0 := i.property
      have hnum : -(I i.val).c.num = (I i.val).c.num := by
        ext j
        have := j.isLt
        omega
      simp [reverseCost, hnum]
    rw [he]
    exact valid
  · have a := actOn arg (fun i ↦ (I i).n ≠ 0)
    have u := seedOfFractions a.snd.snd fun i ↦ Nat.pos_of_ne_zero i.property
    obtain ⟨z,hz,ok⟩ := program solve u a.fst a.snd.fst (flipCost u a.snd.snd) (fun i ↦ h i.val)
    refine ⟨z,hz,fun i ↦ ?_⟩
    obtain ⟨ans,eq,valid⟩ := ok i
    exact ⟨ans,eq,(correct_reverse _ _).mp valid⟩

end Lineality

/-- Proposition 2.3, opening reduction. The full-column-rank minimization
algorithm suffices for the original maximization problem at arbitrary rank.
In particular the lift handles a strictly improving kernel direction. -/
theorem trimodular_of_fullColumnMin (solve : FullColumnMin) : Trimodular := by
  let Ω := {I : TrimodularIP.Instance // RankMinors I.A 3}
  let N := fun i : Ω ↦ i.val.m + i.val.n
  let src := fun i : Ω ↦ i.val.input
  have words : Time N (fun i ↦ (src i).words) := inputWords.pull (fun i : Ω ↦ i.val)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,hout,ok⟩ := Lineality.allCases (I := fun i : Ω ↦ i.val) solve arg (fun i ↦ i.2)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i result ↦ ∃ a, result = .ipAnswer a ∧ i.val.Correct a) hout ok
  exact ⟨q,d,e,fun I h ↦ run ⟨I,h⟩⟩

end GroupOptimization.TrimodularIP
