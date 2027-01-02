import TrimodularIP.Compression.Dialogue

/-!
# The compression program for Proposition 2.3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open OAI.Optimization.LinearProgramming GroupSFM GroupSFM.Machine
open scoped Classical



open PriceReduction Program Short
open GroupConstrainedIP Certificates

theorem compressedWidth : ∃ f : ℕ, ∀ n : ℕ,
    Lattice.radixWidth n (cutoff n) * n ≤ (n+2)^f := by
  have hn : Time (fun n : ℕ ↦ n) (fun n ↦ n) := Small.base
  have hm : Time (fun n : ℕ ↦ n) cutoff := (Small.const 12).mul (hn.pow 2)
  obtain ⟨f,hf⟩ := radixTime hn hm
  exact ⟨f,fun n ↦ by simpa using hf n 0 trivial⟩

structure CompressionRequest where
  n : ℕ
  w : Fin n → ℤ
  positive : 0 < n

namespace CompressionRequest

def source (I : CompressionRequest) :=
  Value.pair (Seed.seed true) (.integerVector I.w)

theorem sourceWords : Time n (fun i : CompressionRequest ↦ i.source.words) := by
  have hn : Time n n := Small.base
  simp only [source,Value.integerVector,Value.words,Value.rats_words]
  exact ((Small.const (Seed.seed true).words).add ((hn.add hn).add (.const 1))).add (.const 1)

theorem positive_cutoff (i : CompressionRequest) : 0 < cutoff i.n := by
  have h := i.positive
  unfold cutoff
  positivity

end CompressionRequest

/-- Strongly polynomial sign compression with the cutoff of Proposition 2.3.
All cost-dependent comparisons are implemented by the same fixed code.
No sign oracle or bit-length input is supplied to the machine. -/
theorem timedCompression : Short.TimedCompression := by
  obtain ⟨f,hf⟩ := compressedWidth
  let N := CompressionRequest.n
  let src := CompressionRequest.source
  let D := make N src CompressionRequest.sourceWords
  have a : Act D src := Act.arg _ rfl
  let z := fun i : CompressionRequest ↦ rounded i.w (cutoff i.n)
  have hz : Act D (fun i ↦ .integerVector (z i)) := by
    apply mapAct a.fst a.snd
    intro E x
    exact roundCode x ((Run.const E 12).mul (x.len.powIndex 2))
      CompressionRequest.positive CompressionRequest.positive_cutoff
  let accept := fun i : CompressionRequest ↦ fun out ↦
    ∃ c : Fin i.n → ℤ, out = Value.integerVector c ∧
      (∀ j, (c j).natAbs ≤ 2 ^ ((i.n+2)^f)) ∧ Preserves i.w c (cutoff i.n)
  have ok (i : CompressionRequest) : accept i (.integerVector (z i)) := by
    have h := rounded_spec i.w i.positive i.positive_cutoff
    exact ⟨_,rfl,fun j ↦ (h.1 j).le.trans (Nat.pow_le_pow_right (by decide) (hf i.n)),h.2⟩
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src)
    (h := CompressionRequest.sourceWords) (accept := accept) hz ok
  exact ⟨q,d,e,f,fun {n} w h ↦ r ⟨n,w,h⟩⟩

end GroupOptimization.TrimodularIP
