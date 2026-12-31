import GeneralDeltaIP.TrialCode.Array

/-! # From the walk LP to a binary-time shortlist program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin WalkLP
open scoped Classical

theorem scanCode (proof : TrialList) (r : ℕ)
    {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (vertices (n i)).graph (G i)))
    (set : Binary src (fun i ↦ (vertices (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (vertices (n i)).weights (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) (sat : ∀ i, Supported (G i) (A i) (w i)) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Cut (Fin (n i)),
      (∀ i, Shortlist (G i) (A i) (w i) (a i)) ∧
      Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)) := by
  obtain ⟨Z, cert, data⟩ := WalkLP.solve seed graph set weights sat
  refine ⟨_, fun i ↦ Scan.array (vertices (n i)) (G i) (A i) (Z i) (48*r),
    fun i ↦ proof _ _ _ _ _ r (pack i) (sat i) (cert i), ?_⟩
  exact Binary.map seed (graph.pair (set.pair data)) fun _ h ↦
    Scan.arrayCode (48*r) cert h.fst h.snd.fst h.snd.snd

private structure Request (r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r
  sat : Supported G A w

theorem shortlistOfTrials : TrialList → ShortlistCode := by
  intro proof r
  let src := fun i : Request r ↦ Stable.input i.G i.A i.w
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨m,a,ok,code⟩ := scanCode proof r (n := Request.n) (G := Request.G)
    (A := Request.A) (w := Request.w) arg.fst arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd
    Request.pack Request.sat
  obtain ⟨q,d,e,run⟩ := code.finish
  refine ⟨q,d,e,fun {n} G A w pack sat ↦ ?_⟩
  let i : Request r := ⟨n,G,A,w,pack,sat⟩
  obtain ⟨t,v,he,hn,ht,hb,hv⟩ := run i
  exact ⟨t,v,he,hn,ht,hb,m i,a i,ok i,hv⟩

end GroupOptimization.GeneralDeltaIP.Stable
