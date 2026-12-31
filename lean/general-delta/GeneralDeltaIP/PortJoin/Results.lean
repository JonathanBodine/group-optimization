import GeneralDeltaChallenges.PortMarks
import GeneralDeltaIP.MarkStar.Results

/-! # Matching even triples without a surjectivity condition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open Binary.Glue Replication

theorem join : Join := by
  intro E F _ _ U V a b reg reg' sum sum'
  have eq : matching U V a b = matching U V (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
    ext z
    rw [mem_matching,mem_matching]
    refine ⟨fun h ↦ ⟨h.1,fun i ↦ h.2 i.castSucc⟩,fun h ↦ ⟨h.1,fun j ↦ ?_⟩⟩
    obtain ⟨left,right⟩ := mem_directSum.mp h.1
    fin_cases j
    · exact h.2 0
    · exact h.2 1
    exact (sum _ left).trans ((congrArg₂ (· + ·) (h.2 0) (h.2 1)).trans (sum' _ right).symm)
  rw [eq]
  obtain ⟨r,A,tu,rfl⟩ := reg
  obtain ⟨s,B,tv,rfl⟩ := reg'
  obtain ⟨_,u⟩ := compatible_of_relation tu (a := a) sum
  obtain ⟨_,v⟩ := compatible_of_relation tv (a := b) sum'
  exact regular_matching tu tv u v

theorem even_combo {a b : Triple} (ha : even a) (hb : even b) (x y : Bin) :
    even (x • a + y • b) := by
  simp only [even,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [ha,hb]
  ring

theorem plugOf (ad : Adapter) : Plug := by
  intro E _ W a b reg sum ha hb
  obtain ⟨small,mem⟩ := ad a b
  have add (u) (hu : u ∈ adapt a b) : even (u ∘ Sum.inl) := by
    rw [((mem u).mp hu).2]
    exact even_combo ha hb _ _
  have joined := join _ _ Sum.inl Sum.inr small reg add sum
  refine ⟨_,Replication.regular (Mark.Star.output E) joined,?_⟩
  intro z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨words,eq⟩ := mem_matching.mp hw
    obtain ⟨left,right⟩ := mem_directSum.mp words
    obtain ⟨parity,tag⟩ := (mem _).mp left
    refine ⟨parity,?_⟩
    have same : Sum.elim (w ∘ Sum.inr ∘ Sum.inl)
        (w (.inl (.inr 0)) • a + w (.inl (.inr 1)) • b) = w ∘ Sum.inr := by
      funext i
      cases i with
      | inl => rfl
      | inr j => exact (congrFun tag j).symm.trans (eq j)
    exact same.symm ▸ right
  rintro ⟨parity,hw⟩
  let tag := z (.inr 0) • a + z (.inr 1) • b
  let f := Sum.elim tag (z ∘ Sum.inr)
  let w := Sum.elim (z ∘ Sum.inl) tag
  have left : f ∈ adapt a b := (mem _).mpr ⟨parity,rfl⟩
  refine ⟨Sum.elim f w,mem_matching.mpr ⟨mem_directSum.mpr ⟨left,hw⟩,fun _ ↦ rfl⟩,?_⟩
  funext i
  cases i <;> rfl

end GroupOptimization.GeneralDeltaIP.PortChart
