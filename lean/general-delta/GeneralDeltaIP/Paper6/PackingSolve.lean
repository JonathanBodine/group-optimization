import GeneralDeltaIP.Paper6.PackingLPCode
import GeneralDeltaIP.Paper6.StableStrong

/-! # Two strong LP calls for sparse odd-cycle packing

The first call obtains the compact parity-flow certificate. Each
positive path in each support decomposition supplies one simple odd
cycle. The second call selects an optimal vertex over these columns
and all edges, avoiding exponential cycle enumeration. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open GroupSFM.Machine
open private rhs objective from GeneralDeltaIP.WalkCode.Input

theorem packingRhs {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    (G : ∀ i, Graph (Fin (n i))) (A : ∀ i, Finset (Fin (n i))) (w : ∀ i, Fin (n i) → ℤ)
    (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (rows (n i)).weights (model (G i) (A i) (w i)).b) := rhs G A w h

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open Certificates TrimodularIP.Program TrimodularIP.Margin WalkLP
open private objective from GeneralDeltaIP.WalkCode.Input

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Stable.Graph (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {Z : ∀ i, WalkLP.Solution (Fin (n i))}

theorem solveWalk
    (sat : ∀ i, Supported (G i) univ (w i))
    (arg : Act E (fun i ↦ Stable.input (G i) univ (w i))) :
    ∃ Z : ∀ i, Solution (Fin (n i)), (∀ i, (model (G i) univ (w i)).Cert (Z i)) ∧
      Act E (fun i ↦ (rows (n i)).weights (Z i).y) := by
  let L := fun i ↦ rows (n i)
  let R := fun i ↦ columns (n i)
  let A := fun i ↦ (univ : Finset (Fin (n i)))
  let P := fun i ↦ model (G i) (A i) (w i)
  let Q := fun i ↦ (P i).reindex (L i).e (R i).e
  have ok := fun i ↦ Stable.validModel (G i) univ (w i) (sat i)
  have mat := mapAct arg.fst arg fun _ e ↦ constraints (G := G) (A := A) e.snd.fst e.snd.snd.fst
  have b := mapAct arg.fst arg fun _ e ↦ packingRhs G A w e.snd.snd.fst.len
  have c := mapAct arg.fst arg fun _ e ↦ objective G A (w := w) e.snd.snd.snd
  have data : Act E (fun i ↦ (Q i).input) := arg.fst.pair (mat.pair (b.pair c))
  obtain ⟨q,d,e,run⟩ := FiniteLP.program 2
  have dim := (indexBound b.len).add (indexBound c.len)
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := d) (e := e) data dim fun i ↦
    run (Q i) (fun r j ↦ (ok i).2 ((L i).e r) ((R i).e j))
      ((ok i).1.reindex (L i).e (R i).e)
  choose z cert he using reply
  refine ⟨fun i ↦ (z i).reindex (L i).e (R i).e,
    fun i ↦ FiniteLP.Problem.unindex _ _ (cert i),actCongr (actCongr code he).snd.snd ?_⟩
  intro i
  simp [L,FiniteLP.Witness.reindex,Stable.Numbering.weights]

theorem solveMenu {k : ℕ} (simple : ∀ i v, ¬(G i).adj v v)
    (pack : ∀ i, Pack (G i) univ k) (sat : ∀ i, Supported (G i) univ (w i))
    (arg : Act E (fun i ↦ Stable.input (G i) univ (w i))) :
    Computes E (fun i out ↦ ∃ (m : ℕ) (T : Fin m → Item (Fin (n i))) (x : IP.Fractions m),
      out = output T x ∧ Certificate (G i) (w i) k T x.val) := by
  obtain ⟨Z,cert,flow⟩ := solveWalk sat arg
  let T := fun i ↦ menu (G i) (Z i)
  have items : Act E (fun i ↦ encoded (T i)) :=
    mapAct arg.fst (arg.pair flow) fun _ e ↦ menuCode cert e.fst.snd.fst e.fst.snd.snd.fst e.snd
  have wts : Act E (fun i ↦ .integerVector (w i)) := arg.snd.snd.snd
  have A := mapAct arg.fst (wts.pair items) fun _ e ↦ matrixCode (T := T) e.fst.len e.snd
  have b := mapAct arg.fst (wts.pair items) fun _ e ↦ rhsCode (w := w) e.snd.len e.fst
  have c := mapAct arg.fst items fun _ e ↦ gainCode (T := T) e
  have dim := ((indexBound b.len).add (indexBound c.len)).add (.const 1)
  have input := arg.fst.fst.pair (A.pair ((Gain.PriceLP.rhsAct arg.fst b).pair
    (Gain.PriceLP.rhsAct arg.fst c)))
  obtain ⟨q,d,e,run⟩ := linearProgramming
  obtain ⟨out,code,ans⟩ := subroutine input dim fun i ↦
    run _ _ 1 (mat (T i)) (Gain.PriceLP.rhs (OddPacking.rhs (slots (n i)).n (w i)))
      (Gain.PriceLP.rhs (gain (T i))) (coeff_small _)
  simp only [Gain.PriceLP.rhs_val] at ans
  choose x y eq ok using fun i ↦ decode (sat i) (simple i) (pack i) (cert i) (ans i)
  exact ⟨_,items.pair (actCongr code eq).snd.fst,fun i ↦ ⟨_,T i,x i,rfl,ok i⟩⟩

structure Job (k : ℕ) where
  n : ℕ
  G : Stable.Graph (Fin n)
  w : Fin n → ℤ
  simple : ∀ v, ¬ G.adj v v
  pack : Pack G univ k
  sat : Supported G univ w

theorem sparseCertificate : SparseCertificate := by
  intro k
  let src := fun i : Job k ↦ Stable.input i.G univ i.w
  have words : Time (@Job.n k) (fun i ↦ (src i).words) :=
    Shelf.Job.words.pull (fun i : Job k ↦ ⟨i.n,i.G,univ,i.w,i.pack⟩)
  let E := make Job.n src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,code,ok⟩ := solveMenu (n := Job.n) (G := Job.G) (w := Job.w)
    Job.simple Job.pack Job.sat arg
  obtain ⟨q,u,e,run⟩ := Act.finish (N := Job.n) (src := src) (h := words)
    (accept := fun i out ↦ ∃ (m : ℕ) (T : Fin m → Item (Fin i.n)) (x : IP.Fractions m),
      out = output T x ∧ Certificate i.G i.w k T x.val) code ok
  exact ⟨q,u,e,fun {n} G w simple pack sat ↦ run ⟨n,G,w,simple,pack,sat⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

theorem weightedAndLists : WeightedAndLists :=
  ⟨strongStable,OddPacking.sparseCertificate,stableLists⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6
