import GeneralDeltaIP.Supplied.Panel
import GeneralDeltaIP.ChartCode.Results
import GeneralDeltaIP.Complement.Results

/-! # Computing both row complements and packing an internal panel -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Comparison

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {F : Ω → Comparison}
    {I : ∀ i, Box (F i).n} {c : ∀ i, Fin (F i).n → ℤ}

theorem pack {j r : Ω → ℕ} {P : ∀ i, Matrix (Fin (j i)) (Fin (F i).n) ℤ}
    {W : ∀ i, Matrix (Fin (r i)) (Fin (F i).n) ℤ}
    (arg : Binary src (fun i ↦ (F i).input (I i) (c i)))
    (branch : Binary src (fun i ↦ .integerMatrix (P i)))
    (gain : Binary src (fun i ↦ .integerMatrix (W i))) :
    Binary src (fun i ↦ ((F i).panel (P i) (W i)).input (I i) (c i)) := by
  refine Binary.map arg.fst ((arg.pair branch).pair gain) fun E data ↦ ?_
  have fixed := data.fst.fst
  have eq := fixed.snd.fst
  have T := fixed.snd.snd.fst
  have rest := fixed.snd.snd.snd
  have tail := T.both ((zeroProgram T.len).both (Run.no E))
  have l := (Run.zero E).both (rest.fst.both tail)
  have head := fixed.fst.both ((data.snd.both (zeroProgram data.snd.len)).both l)
  exact (head.both rest.snd).both (eq.fst.both (eq.snd.both data.fst.snd))

theorem build {D g k a : ℕ} (h : ∀ i, (F i).Promised D g k a)
    (arg : Binary src (fun i ↦ (F i).input (I i) (c i))) :
    ∃ (j r : Ω → ℕ) (P : ∀ i, Matrix (Fin (j i)) (Fin (F i).n) ℤ)
      (W : ∀ i, Matrix (Fin (r i)) (Fin (F i).n) ℤ),
      Binary src (fun i ↦ ((F i).panel (P i) (W i)).input (I i) (c i)) ∧
      ∀ i, let Q := (F i).panel (P i) (W i)
           Q.Valid k 1 ∧ (∀ a z, |Q.J.W a z| ≤ (entryBound D k : ℤ)) ∧
             Q.Covers (TUData a (entryBound D k) g (gainBound D k a)) (entryBound D k) := by
  have H := arg.snd.fst.fst
  have T := arg.snd.snd.fst
  obtain ⟨j,P,pc,hp⟩ := complementCode arg.fst H T (fun i ↦ (h i).full)
  have cap : ∀ i, Cap.rho (Cap.rowSpace (Gain.stack (F i).H (P i))) ≤ jointBound D k :=
    fun i ↦ by rw [(hp i).span]; exact (h i).joint_le
  obtain ⟨K,kc,hK⟩ := chartCode (jointBound D k) arg.fst (Act.len arg.snd.snd.snd.snd.snd)
    (stackCode arg.fst H pc) (fun i ↦ (hp i).full) cap
  obtain ⟨r,W,wc,hw⟩ := complementCode arg.fst T kc (fun i ↦ (h i).basis)
  refine ⟨j,r,P,W,pack arg pc wc,fun i ↦ ?_⟩
  have hs := (hK i).1.trans (hp i).span
  exact ⟨(h i).panel_valid (hp i) hs (hw i),
    (h i).covers (P i) hs (hK i).2.1 (hK i).2.2 (hw i)⟩

end GroupOptimization.GeneralDeltaIP.Gain.Comparison
