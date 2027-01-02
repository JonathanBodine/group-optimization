import TrimodularIP.Reduction.OneCall
import TrimodularIP.Algorithm.Double

/-!
# Mathematical correctness at arbitrary rank
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP GroupSFM
open scoped Classical



/-- A record of the full-column part of the mathematical algorithm. The
search is run once, with a single threshold procedure including restarts. -/
inductive Solved (I : TrimodularIP.Instance) : Answer I.n → Prop
  | empty (h : I.MinCorrect .infeasible) : Solved I .infeasible
  | zero (hn : I.n = 0) (h : I.MinCorrect (.optimal 0)) : Solved I (.optimal 0)
  | query {r : ℕ} {X : UnitBox (Fin I.m ⊕ Fin r) (I.n+r)} {u : Vec ℤ (I.n+r)}
      {U : Mat ℤ I.n I.n} {s : Vec ℤ I.n} {d : Option (Vec ℤ I.n)}
      (h : SmallCall I.m I.n r X u) (hu : IsUnit U.det)
      (reply : ∀ ans, X.Optimum u ans → I.MinCorrect (decode U s d ans))
      {test : UnitBox (Fin I.m ⊕ Fin r) (I.n+r) → ℤ → ℕ → Bool}
      {k : ℕ} {o : Option (Vec ℤ (I.n+r))}
      (hq : UnitBox.GoodTest u test) (hr : UnitBox.Runs test X u k o) :
      Solved I (decode U s d o)

theorem Solved.correct {I : TrimodularIP.Instance} {a : Answer I.n} (h : Solved I a) :
    I.MinCorrect a := by
  cases h with
  | empty h => exact h
  | zero _ h => exact h
  | query h _ reply hq hr => exact reply _ (UnitBox.trial_sound h.valid hq hr.final)

theorem solve_full (hm : WeightOfChargedCircuits) (I : TrimodularIP.Instance)
    (h : RankMinors I.A 3) (hr : (overQ I.A).rank = I.n) : ∃ a, Solved I a := by
  rcases oneCall I h hr with hi | ⟨hn,ho⟩ | ⟨r,X,u,U,s,d,hX,hu,reply⟩
  · exact ⟨_,.empty hi⟩
  · exact ⟨_,.zero hn ho⟩
  obtain ⟨test,k,o,hq,hs,_⟩ := UnitBox.optimize hX.valid u hm
  exact ⟨_,.query hX hu reply hq hs⟩

/-- A complete mathematical trace, including reduction to rank-many
variables and recovery through the quotient map of Paper II. -/
def Trace (I : TrimodularIP.Instance) (a : Answer I.n) : Prop :=
  let r := (overQ I.A).rank
  ∃ (P : Mat ℤ I.n r) (Q : Mat ℤ r I.n) (w : Fractions r)
    (ray : Option (Vec ℤ I.n)) (b : Answer r),
    Q * P = 1 ∧ I.A * P * Q = I.A ∧ RankMinors (I.A * P) 3 ∧ (overQ (I.A * P)).rank = r ∧
    LinealityCost (Lineality.unit I.n) (Lineality.reverseCost I.c) P Q w ray ∧
    Solved ⟨I.m,r,I.A * P,I.b,w⟩ b ∧ LiftsThrough Q ray b a

/-- The optimization argument assuming the mass theorem. The conclusion
is a trace of mathematical subroutines. In particular it does not assert
the uniform machine and cost clauses of the main challenge. -/
theorem solve (hm : WeightOfChargedCircuits) (I : TrimodularIP.Instance)
    (h : RankMinors I.A 3) : ∃ a, Trace I a ∧ I.Correct a := by
  let L := Lineality.unit I.n
  let c := Lineality.reverseCost I.c
  let l := fun _ : Fin I.m ↦ (none : Option ℤ)
  let u := some ∘ I.b
  obtain ⟨q,_,_,hq⟩ := removingLineality.1 3 (by decide)
  obtain ⟨_,_,_,_,_,_,P,Q,_,hp,he,hd,hr,_⟩ := hq _ _ I.A h
  obtain ⟨pre,post,hpre⟩ := removingLineality.2
  obtain ⟨_,_,run⟩ := hpre Unit
  obtain ⟨_,_,_,_,_,_,H,w,ray,saved,hH,_,hc,_,lift⟩ :=
    run _ _ _ I.A P Q L c l u (.refl Unit) rfl hp he.symm
  obtain ⟨b,hb⟩ := solve_full hm ⟨_,_,I.A * P,I.b,w⟩ hd hr
  have ans : RowAnswer H w (I.A * P) l u b := by
    rw [Lineality.row H (Lineality.quotient hH)]
    exact hb.correct
  obtain ⟨_,_,_,_,_,_,a,_,ha,hβ⟩ := lift b ans
  refine ⟨a,⟨P,Q,w,ray,b,hp,he.symm,hd,hr,hc,hb,hβ⟩,(Lineality.correct_reverse I a).mp ?_⟩
  rw [Lineality.row L (inferInstanceAs (Subsingleton Unit))] at ha
  exact ha

end GroupOptimization.TrimodularIP.Short
