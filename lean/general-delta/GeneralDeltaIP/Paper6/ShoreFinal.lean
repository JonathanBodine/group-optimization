import GeneralDeltaIP.Paper6.ShoreCertificate

/-! # One final LP on the uncompressed residual objective -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Stable Certificates TrimodularIP.Program TrimodularIP.Margin
open private orientCode priceCode from GeneralDeltaIP.FlowMoves.Residual

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x : ∀ i, Fin (m i) → ℤ}

theorem dualCode
    {Z : ∀ i, Witness (Tariff.Row (Fin (m i))) (Col (Fin (n i)) (Fin (m i)))}
    (a : SP E (fun i ↦ graphCode (f i)))
    (z : SP E (fun i ↦ .pair (.rat (Z i).p) ((cN (n i) (m i)).weights (Z i).x))) :
    SP E (fun i ↦ (dual (Z i)).encode) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  have lev : SP E (fun i ↦ .vec (m i) fun j ↦ .integerVector (level (Z i).x j)) :=
    hm.vec fun _ l j ↦ levelCode (hn.pull l) (z.snd.pull l) j
  exact (z.fst.both (Tariff.priceCode hn z.snd)).both ((heightCode hn hm z.snd).both lev)

theorem emit
    (loc : ∀ i y, bits y → flux (f i) y = 0 → 0 ≤ c i ⬝ᵥ y)
    (seed : Act E (fun _ ↦ Seed.seed true))
    (g : Act E (fun i ↦ graphCode (f i))) (hc : Act E (fun i ↦ .integerVector (c i))) :
    ∃ D : ∀ i, Dual (n i) (m i), Act E (fun i ↦ (D i).encode) ∧
      ∀ i, (D i).Final (f i) (c i) := by
  let L := fun i ↦ rN (m i)
  let R := fun i ↦ cN (n i) (m i)
  let P := fun i ↦ model (f i) (c i) false
  let Q := fun i ↦ (P i).reindex (L i).e (R i).e
  have mat := mapAct seed g fun _ a ↦ matrixCode false a
  have b := mapAct seed hc fun _ a ↦ rhsCode false f a
  have r := mapAct seed g fun _ a ↦ objectiveCode false c a
  have data : Act E (fun i ↦ (Q i).input) := seed.pair (mat.pair (b.pair r))
  obtain ⟨q,d,e,run⟩ := FiniteLP.program 1
  have dim := (indexBound b.len).add (indexBound r.len)
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := d) (e := e) data dim fun i ↦
    run (Q i) (fun a j ↦ ternary (f i) (c i) false ((L i).e a) ((R i).e j))
      ((final_ok _ _ (loc i)).reindex (L i).e (R i).e)
  choose z cert he using reply
  let Z := fun i ↦ (z i).reindex (L i).e (R i).e
  have wf : Act E (fun i ↦ .pair (.rat (Z i).p) ((R i).weights (Z i).x)) := by
    refine actCongr (actCongr code he).fst fun i ↦ ?_
    simp [Z,R,Witness.reindex,Numbering.weights]
  exact ⟨fun i ↦ dual (Z i),mapAct seed (g.pair wf) fun _ a ↦ dualCode (Z := Z) a.fst a.snd,
    fun i ↦ final (Problem.unindex (L i).e (R i).e (cert i))⟩

namespace Job

def localCost (J : Job) (x : Fin J.m → ℤ) :=
  if flux J.f x = J.d then cost J.c x else 0

theorem nonnegative (J : Job) {x : Fin J.m → ℤ}
    (opt : Optimal J.f J.d J.c x (flux J.f x = J.d)) :
    ∀ y, bits y → flux (turn J.f x) y = 0 → 0 ≤ J.localCost x ⬝ᵥ y := by
  intro y hy hf
  unfold localCost
  split
  · rename_i feas
    have hx := (opt.1 feas).1
    have eq : flux J.f (Moves.toggle x y) = J.d := by
      rw [Moves.flux_add _ _ _ hx,feas]
      exact (congrArg (J.d + ·) hf).trans (add_zero _)
    have cmp := (opt.2 _ (Moves.toggle_bits _ _ hy) eq).2
    rw [Moves.cost_add _ _ _ hx] at cmp
    change 0 ≤ Flow.Cone.Moves.price J.c x ⬝ᵥ y
    linarith
  simp

theorem certificate {E : Env Job} {x : ∀ J : Job, Fin J.m → ℤ}
    (opt : ∀ J : Job, Optimal J.f J.d J.c (x J) (flux J.f (x J) = J.d))
    (arg : Act E src) (sol : Act E (fun J ↦ .integerVector (x J))) :
    ∃ D : ∀ J : Job, Dual J.n J.m,
      Act E (fun J ↦ .pair (.bit (decide (flux J.f (x J) = J.d)))
        (.pair (.integerVector (x J)) (D J).encode)) ∧
      ∀ J : Job, flux J.f (x J) = J.d → (D J).Final (turn J.f (x J)) (cost J.c (x J)) := by
  have flag := mapAct arg.fst (arg.pair sol) fun _ a ↦
    Flow.Cone.Moves.checkCode (f := Job.f) a.fst.snd.fst a.fst.snd.snd.fst a.snd
  have g := mapAct arg.fst (arg.snd.fst.pair sol) fun _ a ↦ orientCode (f := Job.f) a.fst a.snd
  have l : Act E (fun J ↦ .integerVector (J.localCost (x J))) := by
    refine mapAct arg.fst (flag.pair (arg.snd.snd.snd.pair sol)) fun F a ↦ ?_
    have w := priceCode (c := Job.c) a.snd.fst a.snd.snd
    have zero : SP F (fun J ↦ .integerVector (0 : Fin J.m → ℤ)) :=
      w.len.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp
    refine (a.fst.ite w zero).congr fun J ↦ ?_
    by_cases h : flux J.f (x J) = J.d <;> simp [localCost,h]
    rfl
  obtain ⟨D,out,h⟩ := emit (f := fun J : Job ↦ turn J.f (x J))
    (fun J ↦ J.nonnegative (opt J)) arg.fst g l
  exact ⟨D,flag.pair (sol.pair out),fun J yes ↦ by simpa [localCost,yes] using h J⟩

end Job

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore
