import GeneralDeltaIP.FiberCode.Update
import GeneralDeltaIP.FiberCode.Iterate

/-! # Bounded cutting-plane iteration without oracle calls

The number of available rounds depends on the input dimension and
the fixed gain bounds. Early answers are carried through later rounds.
The final output drops the internal state tag.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates
open TrimodularIP.Margin TrimodularIP.RepresentativeCode TrimodularIP.Program

variable {Ω Ξ : Type} {J : Ω → Task}

set_option maxHeartbeats 1000000 in
theorem FactorCode.decideTest (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    (π : Ξ → Ω) (I : ∀ i, Box (J (π i)).n) (c : ∀ i, Fin (J (π i)).n → ℤ)
    (V : Ξ → ℤ) :
    Procedure (fun i ↦ (J (π i)).test (I i) (c i) (V i))
      (fun i out ↦ ∃ b : Bool, out = .bit b ∧ (b = true ↔ (J (π i)).lower (I i) (c i) (V i))) := by
  let K := fun i ↦ J (π i)
  let src := fun i ↦ (K i).test (I i) (c i) (V i)
  let n := fun i ↦ (K i).fuel R M
  let X := fun i k ↦ {v // (K i).Frame (I i) (c i) (V i) k v}
  let enc := fun i k (v : X i k) ↦ v.val
  let init := fun i ↦ (⟨.pair (.bit true) (WordList.encode ([] : List (Fin (K i).n → ℤ))),
    .inr ⟨⟨[],by simp [Oracles.Stored]⟩,rfl⟩⟩ : X i 0)
  have arg : Binary src src := Binary.arg _ _
  have count := Task.countCode (J := K) (I := I) (c := c) (V := V) R M arg
  have sizeCount : Time (fun i ↦ size (src i)) n := indexBound count
  have dim : Time (fun i ↦ size (src i)) (fun i ↦ (K i).n) :=
    indexBound (Act.len arg.fst.snd.snd)
  have loop : ∃ out : ∀ i, X i (n i), Binary src (fun i ↦ (out i).val) := by
    refine binaryIterate (n := n) (X := X) (enc := enc) (init := init) count
      (WordList.initial (fun i ↦ (K i).n) arg.fst.fst.fst) ?_ ?_
    · let f := fun i : States n X ↦ i.1.1
      have stages : Time (fun i ↦ size (src (f i))) (fun i ↦ i.1.2.val) :=
        (sizeCount.pull f).mono fun i ↦ i.1.2.isLt.le
      have row := ((dim.add dim).add (.const 1)).pull f
      exact (((stages.mul row).add stages).add (.const 6)).mono fun i ↦
        Task.Frame.space i.2.property
    let f := fun i : States n X ↦ i.1.1
    have a := Binary.arg (fun i : States n X ↦ src (f i))
      (fun i ↦ .pair (.idx i.1.2.val) i.2.val)
    have run := h.advance R M good (fun i ↦ π (f i)) (I := fun i ↦ I (f i))
      (c := fun i ↦ c (f i)) (V := fun i ↦ V (f i)) (k := fun i ↦ i.1.2.val)
      a.fst a.snd.snd (fun i ↦ i.2.property)
    obtain ⟨v,code,hv⟩ := Procedure.iff_binary.mp run
    exact ⟨fun i ↦ ⟨v i,hv i⟩,code⟩
  obtain ⟨out,code⟩ := loop
  choose b hb using fun i ↦ Task.Frame.complete (out i).property (good (π i))
  exact (code.congr hb).snd.result fun i ↦ ⟨_,rfl,(b i).property⟩

theorem decisionReduction : DecisionReduction := by
  intro Ω J R M good h
  let X := Σ i : Ω, Box (J i).n × (Fin (J i).n → ℤ) × ℤ
  obtain ⟨q,d,e,run⟩ := h.decideTest R M good (fun i : X ↦ i.1) (fun i ↦ i.2.1)
    (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2)
  exact ⟨q,d,e,fun i I c V ↦ run ⟨i,I,c,V⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
