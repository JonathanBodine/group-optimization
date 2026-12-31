import GeneralDeltaIP.FlowGlue.GraphCode
import GeneralDeltaIP.FlowGlue.QuoteCode
import GeneralDeltaIP.FlowTariff.Results
import GeneralDeltaIP.FlowCertificate.Results

/-! # Solving the glued transshipment and its residual pricing problem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GeneralDeltaIP.FarmLP.Numbering

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

open Moves
open private orientCode priceCode from GeneralDeltaIP.FlowMoves.Residual

variable {P : ∀ i, Setup (A i) (D i)} {yes : Ω → Prop} {u : ∀ i, E (D i) → ℤ}

theorem certificate (seed : Binary src (fun _ ↦ Seed.seed true))
    (num : Binary src (fun i ↦ .idx (n i))) (h : Binary src (fun i ↦ data (D i)))
    (graph : Binary src (fun i ↦ graphCode (P i).graph))
    (c : Binary src (fun i ↦ .integerVector (weights (D i))))
    (hu : Binary src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (u i))))
    (opt : ∀ i, Optimal (P i).graph (target (A i) (D i) (d i)) (weights (D i)) (u i) (yes i)) :
    ∃ t : ∀ i, Cert (n i) (D i), Binary src (fun i ↦ (quote (t i)).encode) ∧
      ∀ i, yes i → (t i).Valid (orient (P i).graph (u i)) (price (weights (D i)) (u i)) := by
  let w := fun i ↦ if yes i then price (weights (D i)) (u i) else (0 : E (D i) → ℤ)
  have shifted := Binary.map seed (graph.pair hu.snd) fun _ z ↦ orientCode z.fst z.snd
  have cost : Binary src (fun i ↦ .integerVector (w i)) := by
    refine Binary.map seed (c.pair hu) fun K z ↦ ?_
    have empty : SP K (fun i ↦ .integerVector (0 : E (D i) → ℤ)) :=
      z.fst.len.vector fun H _ _ ↦ (Run.zeroQ H).congr fun _ ↦ by simp
    exact (z.snd.fst.ite (priceCode z.fst z.snd.snd) empty).congr fun i ↦
      by by_cases e : yes i <;> simp [w,e]
  have good (i z) (hz : bits z) (eq : flux (orient (P i).graph (u i)) z = 0) :
      0 ≤ w i ⬝ᵥ z := by
    by_cases e : yes i
    · simpa only [w,ite_eq_left e] using local_opt (opt i) e z hz eq
    simp [w,e]
  obtain ⟨t,z,a⟩ := Cone.certificates seed.finish shifted.finish cost.finish good
  refine ⟨t,?_,fun i e ↦ by simpa only [w,ite_eq_left e] using a i⟩
  exact Binary.map seed (num.pair (h.pair (bitData_iff.mp z))) fun _ x ↦
    quoteCode (t := t) x.fst x.snd.fst x.snd.snd

theorem solve (P : ∀ i, Setup (A i) (D i))
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (b : Binary src (fun i ↦ .integerVector (d i)))
    (h : Binary src (fun i ↦ data (D i)))
    (a : Binary src (fun i ↦ paths (A i))) :
    ∃ (yes : Ω → Prop) (u : ∀ i, E (D i) → ℤ) (t : ∀ i, Cert (n i) (D i)),
      Binary src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (u i))) ∧
      Binary src (fun i ↦ (quote (t i)).encode) ∧
      (∀ i, Optimal (P i).graph (target (A i) (D i) (d i)) (weights (D i)) (u i) (yes i)) ∧
      ∀ i, yes i → (t i).Valid (orient (P i).graph (u i)) (price (weights (D i)) (u i)) := by
  have num := Binary.map seed b fun _ x ↦ x.len
  have graph := Binary.map seed (num.pair (h.pair a)) fun _ x ↦
    graphProgram P x.fst x.snd.fst x.snd.snd
  have goal := Binary.map seed (b.pair (h.pair a)) fun _ x ↦ targetCode x.fst x.snd.fst x.snd.snd
  have c := Binary.map seed h fun _ x ↦ Glue.weightsCode x
  obtain ⟨yes,u,hu,opt⟩ := Cone.optimize seed.finish graph.finish goal.finish c.finish
  obtain ⟨t,ht,g⟩ := certificate seed num h graph c (bitData_iff.mp hu) opt
  exact ⟨yes,u,t,bitData_iff.mp hu,ht,opt,g⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
