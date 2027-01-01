import GeneralDeltaIP.Paper1.Radix
import GeneralDeltaIP.Paper1.Separation
import GroupOptimization.LP.Product

/-! # Extraction and exact verification of the decoded point -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

def found (I : Slice) (p : I.Quote) : Prop :=
  I.exact (I.readPoint p) ∧ p.val 0 = I.profit (I.readPoint p)

def endTest (I : Slice) (p : I.Quote) := p.val 0 = 0 ∨ I.found p

def choice (I : Slice) (p : I.Quote) : Option I.Point :=
  if p.val 0 = 0 then none else some (I.readPoint p)

theorem stop (hp : ∀ y, I.X y → 0 < I.profit y) (s : I.supports m p.val)
    (h : I.endTest p) : I.tight (p.val 0) (I.choice p) := by
  by_cases e : p.val 0 = 0
  · rw [choice,ite_eq_left e]
    refine ⟨e,?_⟩
    rintro ⟨y,hy⟩
    have he := (below hy s).trans_eq e
    exact (hp _ hy.1).not_ge (by exact_mod_cast he)
  rw [choice,ite_eq_right e]
  have hx := h.resolve_left e
  exact optimum hx.1 s rfl hx.2

theorem advance (hp : ∀ y, I.X y → 0 < I.profit y) (dec : I.decodes)
    (h : I.Prefix m xs qs) (l : I.minimal m xs p) (s : I.supports m p.val)
    (failed : ¬ I.endTest p) : ¬ I.admits m := by
  intro a
  obtain ⟨_|x,hx⟩ := tight_equal h hp l s a
  · exact failed (.inl hx.1)
  have e := dec p x hx.1.1 hx.2.1
  exact failed (.inr (by rw [found,e]; exact ⟨hx.1,hx.2.1⟩))

theorem zero_code (pr : SP E fun i ↦ (ps i).encode) :
    SP E fun i ↦ .bit (decide ((ps i).val 0 = 0)) := by
  have z := pr.snd.entry (j := fun _ ↦ 0) (.zero E)
  exact (z.eqQ (.zeroQ E)).iff fun i ↦ by
    have hp : (0 : ℚ) < (ps i).den := by exact_mod_cast (ps i).pos
    simp [Gain.Price.val,div_eq_iff hp.ne']

theorem decode_code (hs : ∀ i, E.oracle i = silent) (a : SP E fun i ↦ (A i).input)
    (pr : SP E fun i ↦ (ps i).encode) (pos : ∀ i, 0 < (A i).J.S) :
    ISP E fun i ↦ .integerVector ((A i).readPoint (ps i)) := by
  have z := pr.snd.entry (j := fun _ ↦ 0) (.zero E)
  have q := a.fst.snd.snd.fst.castQ.congr fun i ↦
    show Value.rat (A i).J.S = .rat (((A i).J.S : ℤ) : ℚ) by simp
  refine (ISP.quotientZ hs z pr.fst).share hs fun F l v ↦ ?_
  have hl := l.silent hs
  have top := v.subZ (Run.literalInt F 1)
  refine ((a.snd.fst.len.pull l).integer hl).vec fun _ t j ↦ ?_
  have ht := t.silent hl
  have power := ((q.pull (t.trans l)).powQ j).congr fun i ↦
    show Value.rat ((((A i.1).J.S : ℤ) : ℚ)^i.2.val) =
      .rat ((((A i.1).J.S : ℤ)^i.2.val : ℤ) : ℚ) by simp
  refine (ISP.quotientZ ht (top.pull t) power).share ht fun _ r u ↦ ?_
  have hr := r.silent ht
  have d := ((u.both (q.pull (r.trans (t.trans l)))).integer hr).divMod
    (fun i ↦ by exact_mod_cast pos i.1)
  exact d.share hr fun _ e h ↦ h.snd.integer (e.silent hr)

theorem match_code {n : Ω → ℕ} {x y : ∀ i, Fin (n i) → ℤ}
    (a : SP E fun i ↦ .integerVector (x i)) (b : SP E fun i ↦ .integerVector (y i)) :
    SP E fun i ↦ .bit (decide (x i = y i)) := by
  refine (a.len.all (R := fun i j ↦ x i j = y i j) ?_).iff fun _ ↦ funext_iff.symm
  exact fun _ l j ↦ ((a.pull l).entry j).eqZ ((b.pull l).entry j)


theorem exact_act (ha : Act E fun i ↦ (A i).input)
    (hx : Act E fun i ↦ .integerVector (vs i)) :
    Act E fun i ↦ .bit (decide ((A i).exact (vs i))) := by
  refine computeAct ha.fst.fst (ha.pair hx) fun _ hs t ↦ ?_
  have s := t.fst.fst.snd.snd.snd
  have u := t.fst.snd.fst
  have x := t.snd
  have b := x.len.all (R := fun i j ↦ 0 ≤ vs i j ∧ vs i j ≤ (A i).u j) fun F l j ↦ by
    have v := (x.pull l).entry j
    exact (((Run.zeroQ F).leQ v).conj (v.leQ ((u.pull l).entry j))).iff fun _ ↦ by norm_cast
  have eq := match_code (s.snd.fst.matrixVecZ x) s.snd.snd.fst
  have w := t.fst.fst.snd.fst
  have target := match_code (w.fst.matrixVecZ x) w.snd
  refine (s.fst.evaluateZ (x := vs) x hs).share hs fun _ l y ↦ ?_
  have lab := y.eq (s.fst.snd.snd.pull l)
  refine (((b.pull l).conj ((eq.pull l).conj lab)).conj (target.pull l)).iff ?_ |>.integer (l.silent hs)
  intro i
  simp only [exact,X,Set.mem_Icc,Pi.le_def, Pi.zero_apply,forall_and,Fin.val_inj,
    id_eq,Equiv.apply_eq_iff_eq]
  rfl

theorem finish_act (ha : Act E fun i ↦ (A i).input) (hp : Act E fun i ↦ (ps i).encode)
    (hs : ∀ i, 0 < (A i).J.S) :
    (Act E fun i ↦ .bit (decide ((A i).endTest (ps i)))) ∧
      Act E fun i ↦ (A i).pointOut ((A i).choice (ps i)) := by
  have seed := ha.fst.fst
  have y := computeAct seed (ha.pair hp) fun _ h t ↦
    decode_code (A := A) (ps := ps) h t.fst t.snd hs
  have ex := exact_act (A := A) (vs := fun i ↦ (A i).readPoint (ps i)) ha y
  constructor
  · refine mapAct seed (ha.pair (hp.pair (y.pair ex))) fun _ t ↦ ?_
    have p := t.snd.fst
    have z := p.snd.entry (j := fun _ ↦ 0) (.zero _)
    have f := profit_code (A := A) (vs := fun i ↦ (A i).readPoint (ps i)) t.fst t.snd.snd.fst
    exact ((zero_code (ps := ps) p).disj (t.snd.snd.snd.conj (z.eqQ (f.mulQ p.fst)))).iff
      fun i ↦ by
        have pos : (0 : ℚ) < (ps i).den := by exact_mod_cast (ps i).pos
        simp only [endTest,found,Gain.Price.val,div_eq_iff pos.ne']
  refine mapAct seed (hp.pair y) fun F t ↦ ?_
  refine ((zero_code (ps := ps) t.fst).ite ((Run.no F).both (.no F))
    ((Run.yes F).both t.snd)).congr fun i ↦ ?_
  unfold choice
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
