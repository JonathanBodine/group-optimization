import GeneralDeltaIP.Encoding.PackPlan

/-! # Compile a pricing plan into two charged programs

As in `TrimodularIP.SingleCall.Contract`, the second input family contains
every permitted reply to the query selected on the first input family.
The time parameter of both programs is the original dimension sum.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program
open TrimodularIP.SingleCall (Access)

variable {Δ a : ℕ}

/-- Even a reply with two vectors uses at most four words per variable
plus seven words for the vector lengths, pairs and tags. -/
theorem reply_words {q : Option Center.Data} {v : Value} (h : reply q v) :
    v.words ≤ 4 * cost q + 7 := by
  cases q with
  | none =>
    change v = noResult at h
    simp [h,noResult,Value.words,cost]
  | some J =>
    obtain ⟨z,rfl,_⟩ := h
    cases z <;> simp only [Value.ipAnswer,Value.integerVector,Value.rats_words,
      Value.words,cost,Center.Data.size] <;> omega

private theorem fits_of_cost {q : Option Center.Data} {b : ℕ}
    (h : fits Δ Δ a (cost q) q) (hb : cost q ≤ b) : fits Δ Δ a b q := by
  cases q with
  | none => trivial
  | some J => exact ⟨h.1,hb⟩

/-- No data from the first stage is added to the decoder's input. Access
to that computation is justified by projecting the original input out of
the pair and charging for the replay. -/
theorem shortReduction_of_once
    (h : ∀ {Ω : Type} {E : Env Ω} {I : Ω → Instance},
      Act E (fun i ↦ (I i).input) → (∀ i, (I i).Promised Δ) →
      (∀ i, d₂ (I i).kernel ≤ a) →
      Once Δ a E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z)) :
    ShortReductionAt Δ a := by
  let Ω := {I : Instance // I.Promised Δ ∧ d₂ I.kernel ≤ a}
  let N := fun i : Ω ↦ i.val.m + i.val.n
  let src := fun i : Ω ↦ i.val.input
  have sw : Time N (fun i ↦ (src i).words) := Program.inputWords.pull (fun i : Ω ↦ i.val)
  let E := make N src sw
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨q,hq,hf,ht,next⟩ :=
    h (I := fun i : Ω ↦ i.val) arg (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  obtain ⟨k,hk⟩ := ht.bound
  obtain ⟨pre,d,e,before⟩ := Act.finish (N := N) (src := src) (h := sw)
    (accept := fun i v ↦ v = message (q i)) hq (fun _ ↦ rfl)
  let Ξ := {j : Ω × Value // reply (q j.1) j.2}
  let π := fun j : Ξ ↦ j.val.1
  let v := fun j : Ξ ↦ j.val.2
  let data := fun j : Ξ ↦ Value.pair (src (π j)) (v j)
  have vw : Time (N ∘ π) (fun j ↦ (v j).words) :=
    ((((Small.const 4).mul ht).add (.const 7)).pull π).mono fun j ↦ reply_words j.2
  have words : Time (N ∘ π) (fun j ↦ (data j).words) :=
    ((sw.pull π).add vw).add (.const 1)
  let D := make (N ∘ π) data words
  have pair : Act D (fun j ↦ .pair (src (π j)) (v j)) := Act.arg _ rfl
  have access : Access D E π :=
    ⟨rfl,fun j _ hb ↦ (le_max_left _ (v j).width).trans hb,pair.fst⟩
  obtain ⟨z,hz,ok⟩ := next D π access pair.snd (fun j ↦ j.2)
  obtain ⟨post,d',e',after⟩ := Act.finish (N := N ∘ π) (src := data) (h := words)
    (accept := fun j out ↦ ∃ z, out = .ipAnswer z ∧ (π j).val.Correct z) hz ok
  refine ⟨pre,post,d,e,d',e',k,fun I hp ha ↦ ?_⟩
  let i : Ω := ⟨I,hp,ha⟩
  exact ⟨q i,fits_of_cost (hf i) (hk i),before i,fun y hy ↦ after ⟨(i,y),hy⟩⟩

end GroupOptimization.GeneralDeltaIP.Pricing
