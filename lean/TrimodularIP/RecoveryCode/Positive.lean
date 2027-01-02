import TrimodularIP.RecoveryCode.Doubling
import TrimodularIP.RecoveryCode.Budget
import TrimodularIP.RecoveryCode.Start

/-! # Positive dimension with uncompressed input and output guarantees -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem original_reply {m n : ℕ} {X : UnitBox (Fin m) n} {w c : Vec ℤ n} {y : Value}
    (h : X.Admissible) (hn : 0 < n) (hc : Preserves (prices h w) c (cutoff n))
    (ok : X.reply (reward h c) y) : X.reply w y := by
  rcases ok with ⟨he,ho⟩|⟨x,he,ho⟩
  · exact .inl ⟨he,restore h hn hc ho⟩
  exact .inr ⟨x,he,restore h hn hc ho⟩

theorem positiveCodeFromBox (short : TimedCompression) (tests : PaddedTests)
    (mass : WeightOfChargedCircuits) (hx : ∀ i, (X i).Admissible) (hn : ∀ i, 0 < n i)
    (arg : Binary src (fun i ↦ (X i).encoded (w i))) :
    Computes (binaryEnv src) (fun i ↦ (X i).reply (w i)) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := seedOfBox (w := w) hx hn arg
  obtain ⟨f,c,hc,he,hp⟩ := compress (w := w) short hx hn seed arg
  have g := Binary.map seed (arg.pair hc) fun _ d ↦ weightedCode (w := w) (c := c) hx d.fst d.snd
  have hb := Binary.map seed (arg.pair hc) fun _ d ↦ boundsCode (w := w) (c := c) hx d.fst d.snd
  have hk := Binary.map seed hc fun _ d ↦ countCode d.len f
  obtain ⟨y,hy,ok⟩ := doubled (w := fun i ↦ reward (hx i) (c i)) tests mass hx seed g hb hk
    (fun i ↦ window (hx i) (he i))
  exact ⟨y,hy,fun i ↦ original_reply (hx i) (hn i) (hp i) (ok i)⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
