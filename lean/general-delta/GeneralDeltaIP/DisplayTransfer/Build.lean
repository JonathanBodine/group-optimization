import GeneralDeltaIP.DisplayTransfer.Certificate
import GeneralDeltaIP.ChartCode.Results
import GeneralDeltaIP.Complement.Results

/-! # Packing and computing both charts with the supplied display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Comparison

open Finset Matrix Module Cap
open scoped Classical

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {z : Ω → Value} {src : Ω → Value} {F : Ω → Comparison}
    {I : ∀ i, Box (F i).n} {c : ∀ i, Fin (F i).n → ℤ}

theorem packDisplay {j r : Ω → ℕ} {P : ∀ i, Matrix (Fin (j i)) (Fin (F i).n) ℤ}
    {W : ∀ i, Matrix (Fin (r i)) (Fin (F i).n) ℤ}
    (arg : Binary src (fun i ↦ (F i).encoded (z i) (I i) (c i)))
    (branch : Binary src (fun i ↦ .integerMatrix (P i)))
    (gain : Binary src (fun i ↦ .integerMatrix (W i))) :
    Binary src (fun i ↦ ((F i).package (z i) (P i) (W i)).input (I i) (c i)) := by
  refine Binary.map arg.fst.fst ((arg.pair branch).pair gain) fun E data ↦ ?_
  have fixed := data.fst.fst.fst
  have eq := fixed.snd.fst
  have T := fixed.snd.snd.fst
  have rest := fixed.snd.snd.snd
  have tail := T.both ((zeroProgram T.len).both data.fst.fst.snd)
  have l := (Run.zero E).both (rest.fst.both tail)
  have head := fixed.fst.both ((data.snd.both (zeroProgram data.snd.len)).both l)
  exact (head.both rest.snd).both (eq.fst.both (eq.snd.both data.fst.snd))

theorem buildDisplay {E : Encoding} {D g k B : ℕ} (ok : Certified E D k B)
    (h : ∀ i, (F i).Close E D g k (z i))
    (arg : Binary src (fun i ↦ (F i).encoded (z i) (I i) (c i))) :
    ∃ (j r : Ω → ℕ) (P : ∀ i, Matrix (Fin (j i)) (Fin (F i).n) ℤ)
      (W : ∀ i, Matrix (Fin (r i)) (Fin (F i).n) ℤ),
      Binary src (fun i ↦ ((F i).package (z i) (P i) (W i)).input (I i) (c i)) ∧
      ∀ i, let Q := (F i).package (z i) (P i) (W i)
           Q.Valid k (maxEntry D) ∧ (∀ a x, |Q.J.W a x| ≤ (maxEntry (capJoint D k) : ℤ)) ∧
           Q.Covers (SplitData E D k (maxEntry (capJoint D k)) g B (capStack D k))
             (maxEntry (capJoint D k)) := by
  have seed := arg.fst.fst
  have H := arg.fst.snd.fst.fst
  have T := arg.fst.snd.snd.fst
  have dim := Act.len arg.fst.snd.snd.snd.snd.snd
  obtain ⟨U,uc,hU⟩ := chartCode D seed dim T (fun i ↦ (h i).basis) (fun i ↦ (h i).small)
  obtain ⟨j,P,pc,hp⟩ := complementCode seed H uc (fun i ↦ (h i).full)
  have joint (i) : rowSpace (stack (F i).H (P i)) = (F i).joint := by
    rw [(hp i).span,(hU i).1]
    rfl
  obtain ⟨K,kc,hK⟩ := chartCode (capJoint D k) seed dim
    (stackCode seed H pc) (fun i ↦ (hp i).full)
    (fun i ↦ by rw [joint]; exact (h i).capJoint_le)
  obtain ⟨r,W,wc,hw⟩ := complementCode seed T kc (fun i ↦ (h i).basis)
  refine ⟨j,r,P,W,packDisplay arg pc wc,fun i ↦ ?_⟩
  have hs := (hK i).1.trans (joint i)
  exact ⟨(h i).valid (hU i).1 (hU i).2.1 (hp i) hs (hw i),
    (h i).covered ok (P i) hs (hK i).2.1 (hK i).2.2 (hw i)⟩

end GroupOptimization.GeneralDeltaIP.Gain.Comparison
