import TrimodularIP.SingleCall.Plan

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

/-- Dispatch on the computed tag. Only the active branch needs a solver,
charged at the dimensions and register width of its actual query. -/
theorem Once.byMeasured {Ω : Type} {E : Env Ω} {b : Ω → ℕ} {P : Ω → Value → Prop}
    (h : Once E b P) (hb : Time E.N b) (arg : Act E E.src)
    (solve : ∀ (C : Ω → Prop) (x : {i // C i} → Query),
      Act (E.on C) (fun i ↦ (x i).X.encoded (x i).w) →
      (∀ i, fits (b i.val) (some (x i))) →
      Time (E.on C).N (fun i ↦ (x i).m + (x i).n + ((x i).X.encoded (x i).w).width) →
      Computes (E.on C) (fun i ↦ (x i).X.reply (x i).w)) :
    Computes E P := by
  obtain ⟨q,hq,hfit,hw,decode⟩ := h
  have tag (v : Value) : withResult v = .pair (.bit true) v := rfl
  let C := fun i ↦ ∃ x, q i = some x
  let payload := fun i ↦ match q i with
    | none => Value.bit false
    | some x => x.X.encoded x.w
  have data : Act E (fun i ↦ .pair (.bit (decide (C i))) (payload i)) := by
    refine actCongr hq fun i ↦ ?_
    cases he : q i <;> simp [C,payload,he,message,noResult,tag]
  suffices answer : Computes E (fun i ↦ reply (q i)) by
    obtain ⟨v,hv,ok⟩ := answer
    -- Cache the reply so the decoder can inspect it repeatedly at no
    -- additional solver cost. Every projection is still charged.
    obtain ⟨_,pair⟩ := arg.pair hv
    let src := fun i ↦ Value.pair (E.src i) (v i)
    let D : Env Ω := ⟨fun _ ↦ silent,E.N,src,E.pre,pair.out.1,pair.out.2⟩
    have a : Act D src := Act.arg _ rfl
    have access : Access D E id := ⟨rfl,fun _ _ h ↦ h,a.fst⟩
    obtain ⟨y,⟨_,run⟩,good⟩ := decode D id access a.snd ok
    exact ⟨y,⟨_,pair.comp run⟩,good⟩
  refine branchAct (C := C) data.fst ?_ ?_
  · choose x hx using fun i : {i // C i} ↦ show ∃ x, q i.val = some x from i.property
    have valid (i : {i // C i}) : fits (b i.val) (some (x i)) :=
      hx i ▸ hfit i.val
    have input : Act (E.on C) (fun i ↦ (x i).X.encoded (x i).w) := by
      refine actCongr (actOn data.snd C) fun i ↦ ?_
      simp [payload,hx i]
    have dim : Time (E.on C).N
        (fun i ↦ (x i).m + (x i).n + ((x i).X.encoded (x i).w).width) := by
      refine (((hb.add hb).add hw).pull Subtype.val).mono fun i ↦
        Nat.add_le_add (Nat.add_le_add (valid i).1 (valid i).2.1) ?_
      simp [width,hx i,message,tag,Value.width]
    obtain ⟨v,hv,ok⟩ := solve C x input valid dim
    refine ⟨v,hv,fun i ↦ ?_⟩
    change reply (q i.val) (v i)
    rw [hx i]
    exact ok i
  · let N := fun i ↦ ¬ C i
    refine ⟨_,actOn hq N,fun i ↦ ?_⟩
    change reply (q i.val) (message (q i.val))
    cases he : q i.val with
    | none => rfl
    | some x => exact (i.property ⟨x,he⟩).elim

end GroupOptimization.TrimodularIP.SingleCall
