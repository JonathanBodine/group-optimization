import TrimodularIP.SingleCall.Branch
import TrimodularIP.Timing.Finish
import TrimodularIP.Reduction.Lineality

/-!
# Proposition 2.3 with dependent columns and one optional short query

Use the preprocessor and the recovery algorithm of Paper II, Lemma H.1,
as in `Reduction.Lineality`. The call to the full-column reduction now
produces an optional query before any answer is available. The saved
lineality data is recovered from the original input in each continuation.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Polyhedra IP Matrix GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine Program Lineality
open scoped Classical
open private Lineality.intervals Lineality.flipCost from TrimodularIP.Reduction.Lineality

/-- The full-column reduction follows the minimization convention. -/
def Full : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {I : Ω → TrimodularIP.Instance},
    Act E (fun i ↦ (I i).input) → (∀ i, (overQ (I i).A).rank = (I i).n) →
    (∀ i, RankMinors (I i).A 3) →
      Once E (fun i ↦ 7 * (I i).m * (I i).n) (fun i ↦ Short.Translation.acceptable (I i))

private theorem adapt {Ω : Type} {E : Env Ω} {b : Ω → ℕ} {P Q : Ω → Value → Prop}
    (h : Once E b P) (f : ∀ i v, P i v → Q i v) : Once E b Q := by
  obtain ⟨q,ha,hb,hw,hc⟩ := h
  refine ⟨q,ha,hb,hw,?_⟩
  intro Δ D π hd v hv hr
  obtain ⟨y,hy,ok⟩ := hc D π hd hv hr
  exact ⟨y,hy,fun i ↦ f _ _ (ok i)⟩

section
variable {Ω : Type} {E : Env Ω} {p n s : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {b : ∀ i, Vec ℤ (p i)}
  {c : ∀ i, Fractions (n i)} {P : ∀ i, Mat ℤ (n i) (s i)} {Q : ∀ i, Mat ℤ (s i) (n i)}

/-- Apply both maps of Paper II, Lemma H.1, to the upper bounds b. -/
private theorem reduce (solve : Full) (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i)))
    (hf : Act E (fun i ↦ factorOutput (P i) (Q i)))
    (hr : ∀ i, (overQ (A i)).rank = s i)
    (hqp : ∀ i, Q i * P i = 1) (he : ∀ i, A i = A i * P i * Q i)
    (hm : ∀ i, RankMinors (A i * P i) 3) (hs : ∀ i, (overQ (A i * P i)).rank = s i) :
    Once E (fun i ↦ 7 * p i * n i)
      (fun i ↦ Short.Translation.acceptable ⟨p i,n i,A i,b i,c i⟩) := by
  let L := fun i ↦ unit (n i)
  let l := fun i (_ : Fin (p i)) ↦ (none : Option ℤ)
  let r := fun i ↦ some ∘ b i
  let src := fun i ↦ factorInput (L i) (c i) (A i) (l i) (r i) (P i) (Q i)
  have input : Act E src := (Lineality.intervals u ha hb hc).pair hf.snd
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
  let J := fun i ↦ Instance.mk (p i) (s i) (A i * P i) (b i) (w i)
  obtain ⟨q,haq,hbq,hwq,hpost⟩ := solve (I := J) arg hs hm
  have fits' (i) : fits (7 * p i * n i) (q i) := by
    have le := rank_le_card_width (overQ (A i))
    rw [Fintype.card_fin,hr] at le
    have bound := Nat.mul_le_mul_left (7 * p i) le
    have hf' : fits (7 * p i * s i) (q i) := hbq i
    cases hq' : q i with
    | none => exact trivial
    | some t =>
      rw [hq'] at hf'
      exact ⟨hf'.1.trans bound,hf'.2.1.trans bound,hf'.2.2⟩
  refine ⟨q,haq,fits',hwq,?_⟩
  intro Δ D π hd v hv hr'
  obtain ⟨ans,hans,hvalid⟩ := hpost D π hd hv hr'
  choose a heq valid using hvalid
  have ok' (j) : RowAnswer (H (π j)) (w (π j)) (A (π j) * P (π j))
      (l (π j)) (r (π j)) (a j) := by
    rw [row _ (quotient (hq (π j)))]
    exact valid j
  have data := (hd.act input).pair ((hd.act reduced.fst).pair (actCongr hans heq))
  obtain ⟨z,hz,hz'⟩ := subroutine data (wordBound data) fun j ↦
    (info (π j)).2 (a j) (ok' j)
  refine ⟨z,hz,fun j ↦ ?_⟩
  obtain ⟨result,eq,hres,_⟩ := hz' j
  refine ⟨result,eq,?_⟩
  rw [row (L (π j)) (inferInstanceAs (Subsingleton Unit))] at hres
  exact hres

private theorem program (solve : Full) (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i)))
    (hm : ∀ i, RankMinors (A i) 3) :
    Once E (fun i ↦ 7 * p i * n i)
      (fun i ↦ Short.Translation.acceptable ⟨p i,n i,A i,b i,c i⟩) := by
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


/-- An arbitrary-rank maximization instance reduces to at most one
short query, with both query dimensions bounded by the original 7mn.
At zero columns no nonzero seed is needed to reverse the objective. -/
theorem arbitrary {Ω : Type} {E : Env Ω} {I : Ω → TrimodularIP.Instance}
    (full : Full) (arg : Act E (fun i ↦ (I i).input)) (h : ∀ i, RankMinors (I i).A 3) :
    Once E (fun i ↦ 7 * (I i).m * (I i).n)
      (fun i out ↦ ∃ a, out = Value.ipAnswer a ∧ (I i).Correct a) := by
  let C := fun i ↦ (I i).n = 0
  refine Once.branch (C := C) arg.snd.snd.fst.len.empty ?_ ?_
  · have hr (i : {i // C i}) : (overQ (I i.val).A).rank = (I i.val).n := by
      have := rank_le_card_width (overQ (I i.val).A)
      rw [Fintype.card_fin] at this
      exact le_antisymm this ((le_of_eq i.property).trans (Nat.zero_le _))
    refine adapt (full (I := fun i : {i // C i} ↦ I i.val) (actOn arg C) hr (fun i ↦ h i.val)) ?_
    rintro i out ⟨ans,eq,valid⟩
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
  have a := actOn arg (fun i ↦ (I i).n ≠ 0)
  have u := seedOfFractions a.snd.snd fun i ↦ Nat.pos_of_ne_zero i.property
  refine adapt (program full u a.fst a.snd.fst (Lineality.flipCost u a.snd.snd) (fun i ↦ h i.val)) ?_
  rintro i out ⟨ans,eq,valid⟩
  exact ⟨ans,eq,(correct_reverse _ _).mp valid⟩

end GroupOptimization.TrimodularIP.SingleCall
