import GeneralDeltaIP.Catalogue.Request

/-! # A candidate list for every group of bounded order

The program does not need the labels. Its input is the graph, the
active region and the profits. The list works for every labelling
simultaneously at the fixed order bound.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem findCode (g r : ℕ) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i))) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Proposal (Fin (n i)),
      (∀ i, Finds g (G i) (A i) (w i) (a i)) ∧
      Binary src (fun i ↦ catalogue (Numbering.fin (n i)) (a i)) := by
  obtain ⟨K,hit⟩ := decksFind g
  have tilted := Binary.map arg.fst arg.snd.snd.snd fun _ z ↦ tiltCode (w := w) z
  have start : Binary src (fun i ↦ input (G i) (A i) (tilt (w i))) :=
    arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair tilted))
  obtain ⟨m,a,covers,data⟩ := deckCode (dealCode K r) start pack
  exact ⟨m,a,fun i ↦ hit _ _ _ _ (covers i),data⟩

private structure Task (r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r

theorem catalogueCode : CatalogueCode := by
  intro g r
  let src := fun i : Task r ↦ input i.G i.A i.w
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨m,a,hit,data⟩ := findCode g r (n := Task.n) (G := Task.G) (A := Task.A)
    (w := Task.w) arg Task.pack
  obtain ⟨q,d,e,run⟩ := data.finish
  refine ⟨q,d,e,fun {n} G A w pack ↦ ?_⟩
  let i : Task r := ⟨n,G,A,w,pack⟩
  obtain ⟨t,v,he,hn,ht,hb,hv⟩ := run i
  exact ⟨t,v,he,hn,ht,hb,m i,a i,hit i,hv⟩

end GroupOptimization.GeneralDeltaIP.Stable
