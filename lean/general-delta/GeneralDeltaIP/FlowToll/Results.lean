import GeneralDeltaIP.FlowToll.Input
import GeneralDeltaIP.FlowToll.Clear

/-! # Vertex tolls or a cheap robust subgraph, including empty graphs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℤ} {a : Ω → ℤ}

private theorem readPrice {tag : Ω → Bool} {payload : Ω → Value} {y : ∀ i, Fractions (n i)}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (num : Binary src (fun i ↦ .idx (n i)))
    (data : Binary src (fun i ↦ .pair (.bit (tag i)) (payload i)))
    (yes : ∀ i, tag i = true → payload i = .fractions (y i))
    (no : ∀ i, tag i = false → y i = PriceLP.rhs 0) :
    Binary src (fun i ↦ (PriceLP.price (y i)).encode) := by
  refine PriceLP.priceAct seed ?_
  refine Binary.split (C := fun i ↦ tag i = true) (data.fst.congr fun _ ↦ by simp) ?_ ?_
  · exact (data.snd.pull Subtype.val).congr fun i ↦ yes _ i.property
  have zero : Binary src (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) :=
    Binary.map seed num fun _ len ↦ len.vector fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp
  have blank : Binary src (fun i ↦ .fractions (PriceLP.rhs (0 : Fin (n i) → ℤ))) :=
    PriceLP.rhsAct seed zero
  exact (blank.pull Subtype.val).congr fun i ↦ by rw [no _ (by simpa using i.property)]

theorem flowToll : FlowToll := by
  intro h c
  obtain ⟨κ,hc,confine⟩ := enlarged h c
  refine ⟨Ξ₁ (h+2) κ,Ξ₂ (h+2) κ,by unfold Ξ₁; omega,by unfold Ξ₂ batchSize; positivity,?_⟩
  intro Ω src n e tail head L w a hs hn ht hh hl hw ha small cost pos
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have num := bitData_iff.mp hn
  obtain ⟨out,code,reply⟩ := invoke (tail := tail) (head := head) (L := L) (h+2) κ
    seed num (bitData_iff.mp ht) (bitData_iff.mp hh) (bitData_iff.mp hl) (bitData_iff.mp hw)
    (bitData_iff.mp ha) cost pos
  choose tag payload y he yes no using fun i ↦ decode (tail i) (head i) (L i) (w i) (a i)
    hc (by omega) confine ((small i).trans (Nat.le_add_right ..)) (cost i) (pos i) (reply i)
  have data := code.congr he
  have prices := readPrice (y := y) seed num data
    (fun i h ↦ (yes i h).1) (fun i h ↦ (no i h).1)
  exact ⟨tag,fun i ↦ PriceLP.price (y i),(data.fst.pair prices).finish,
    fun i ↦ ⟨fun h ↦ (yes i h).2,fun h ↦ (no i h).2⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tolls
