import GeneralDeltaIP.FlowMoves.Iterate
import GeneralDeltaIP.BitPrograms.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Register

/-! # One residual optimization call and binary update -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}

private theorem orientCode (g : SP E (fun i ↦ graphCode (f i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ graphCode (orient (f i) (x i))) := by
  refine g.fst.both (hx.len.vec fun D l k ↦ ?_)
  have row := (g.snd.pull l).line (i := fun u ↦ u.2) k
  have zero := ((hx.pull l).entry k).eqQ (Run.zeroQ D)
  refine (g.fst.pull l).vector fun _ t j ↦ ?_
  have a := (row.pull t).entry j
  refine ((zero.pull t).ite a a.negQ).congr fun i ↦ ?_
  by_cases h : x i.1.1 i.1.2 = 0 <;> simp [change,h]

private theorem priceCode (hc : SP E (fun i ↦ .integerVector (c i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (price (c i) (x i))) := by
  refine hx.len.vector fun D l k ↦ ?_
  have a := (hc.pull l).entry k
  refine ((((hx.pull l).entry k).eqQ (Run.zeroQ D)).ite a a.negQ).congr fun i ↦ ?_
  by_cases h : x i.1 i.2 = 0 <;> simp [price,h]

private theorem toggleCode (hx : SP E (fun i ↦ .integerVector (x i)))
    (hz : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (toggle (x i) (z i))) := by
  refine hx.len.vector fun D l k ↦ ?_
  have a := (hz.pull l).entry k
  refine ((((hx.pull l).entry k).eqQ (Run.zeroQ D)).ite a ((Run.oneQ D).subQ a)).congr fun i ↦ ?_
  by_cases h : x i.1 i.2 = 0 <;> simp [toggle,h]

abbrev Auxiliary (m : Ω → ℕ) := Σ i, Fin (m i) → ℤ

def query (src : Ω → Value) (m : Ω → ℕ) (i : Auxiliary m) :=
  Value.pair (src i.1) (.integerVector i.2)

theorem update (step : Step) (seed : Binary src (fun _ ↦ Seed.seed true))
    (g : Binary src (fun i ↦ graphCode (f i)))
    (hc : Binary src (fun i ↦ .integerVector (c i))) :
    ∃ next : ∀ i, (Fin (m i) → ℤ) → Fin (m i) → ℤ,
      Binary (query src m) (fun i ↦ .integerVector (next i.1 i.2)) ∧
      ∀ i x, good (f i) x → Progress (f i) (c i) x (next i x) := by
  have arg : Binary (query src m) (query src m) := Binary.arg _ _
  have unit := arg.fst.seq (seed.pull Sigma.fst)
  have graph := arg.fst.seq (g.pull Sigma.fst)
  have cost := arg.fst.seq (hc.pull Sigma.fst)
  have gf := Binary.map unit (graph.pair arg.snd) fun _ h ↦ orientCode h.fst h.snd
  have cf := Binary.map unit (cost.pair arg.snd) fun _ h ↦ priceCode h.fst h.snd
  obtain ⟨z,hz,h⟩ := step unit.finish gf.finish cf.finish
  refine ⟨fun i x ↦ toggle x (z ⟨i,x⟩),?_,fun i x hx ↦ progress _ _ _ _ hx (h ⟨i,x⟩)⟩
  exact Binary.map unit (arg.snd.pair (bitData_iff.mp hz)) fun _ e ↦ toggleCode e.fst e.snd

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves
