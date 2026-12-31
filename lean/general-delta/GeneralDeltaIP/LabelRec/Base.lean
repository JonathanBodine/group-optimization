import GeneralDeltaChallenges.StableAnswer
import GeneralDeltaIP.ChooseReply.Results
import GeneralDeltaIP.WeightedGap.Basic

/-! # Induction interface for one region and its proposed pattern -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

def OnCut (g r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Cut (Fin (n i))},
    Binary src (fun i ↦ request (G i) (A i) (L i) (w i)) →
    Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) →
    (∀ i, (L i).m ≤ g) → (∀ i, Pack (G i) (A i) r) →
    (∀ i, sound (G i) (A i) (a i)) →
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i)))

theorem noneEnabled {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (no : ∀ i, ¬ enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ failure _,?_,failCode arg.fst.fst (Binary.map arg.fst.fst arg.fst.snd.snd.fst fun _ h ↦ h.len)⟩
  refine fun i ↦ ⟨fun h ↦ h.elim,?_⟩
  rintro Y ok ⟨ready,eq⟩
  have sub : (a i).chosen ⊆ Y := eq ▸ inter_subset_left
  exact (no i ⟨ready, fun _ hu _ hv ↦ ok.2.1 (sub hu) (sub hv)⟩).elim

theorem emptyCut (g : ℕ) : OnCut g 0 := by
  intro Ω src n G A L w a arg _ _ pack valid
  refine noneEnabled arg fun i h ↦ ?_
  obtain ⟨sub,odd,_⟩ := valid i h.1
  exact Pack.no_odd (Pack.mono (pack i) sub) odd

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
