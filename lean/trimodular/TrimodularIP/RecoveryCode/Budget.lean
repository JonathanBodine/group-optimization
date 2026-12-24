import TrimodularIP.RecoveryCode.WeightCode
import TrimodularIP.RecoveryCode.Window

/-! # Computing and transferring the compressed search data -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem sumCode (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .rat (mass (c i))) := by
  have hv : SP E (fun i ↦ .rats (fun j ↦ |(c i j : ℚ)|)) :=
    hc.len.vector fun _ t hj ↦ ((hc.pull t).entry hj).absQ
  exact hv.sumQArray.congr fun _ ↦ by simp [mass]

theorem boundsCode (h : ∀ i, (X i).Admissible)
    (arg : SP E (fun i ↦ (X i).encoded (w i)))
    (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .integerPair (lower (h i) (c i)) (upper (h i) (c i))) := by
  have hs := sumCode hc
  have ho := Run.dotZ (x := c) (y := fun i ↦ offset (h i)) hc (offsetCode h arg)
  exact ((hs.negQ.subQ ho).both ((hs.addQ (Run.oneQ E)).subQ ho)).congr
    fun _ ↦ by simp [Value.integerPair,lower,upper]

theorem countCode (hn : SP E (fun i ↦ .idx (n i))) (f : ℕ) :
    SP E (fun i ↦ .idx (count (n i) f)) := by
  have p (k : ℕ) : SP E (fun i ↦ .idx ((n i+2)^k)) := by
    induction k with
    | zero => exact (Run.one E).congr fun _ ↦ by simp
    | succ k ih => exact (ih.mul (hn.add (Run.const E 2))).congr fun _ ↦ by rw [pow_succ]
  exact (hn.add (p f)).add (Run.const E 2)

theorem weightedCode (h : ∀ i, (X i).Admissible)
    (arg : SP E (fun i ↦ (X i).encoded (w i)))
    (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ (X i).encoded (reward (h i) (c i))) :=
  arg.fst.both (arg.snd.fst.both (arg.snd.snd.fst.both (rowProduct (basisCode h arg.fst) hc)))

theorem compress (short : TimedCompression) (h : ∀ i, (X i).Admissible)
    (hn : ∀ i, 0 < n i) (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i))) :
    ∃ (f : ℕ) (c : ∀ i, Vec ℤ (n i)), Binary src (fun i ↦ .integerVector (c i)) ∧
      (∀ i j, (c i j).natAbs ≤ 2 ^ ((n i+2)^f)) ∧
      ∀ i, Preserves (prices (h i) (w i)) (c i) (cutoff (n i)) := by
  have hp := Binary.map seed arg fun _ a ↦ pricesCode (w := w) h a
  obtain ⟨q,d,e,f,hq⟩ := short
  have hs := indexBound (Act.len hp)
  obtain ⟨y,hy,ok⟩ := subroutine (seed.pair hp) hs fun i ↦ hq _ (hn i)
  choose c he hc ht using ok
  exact ⟨f,c,actCongr hy he,hc,ht⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
