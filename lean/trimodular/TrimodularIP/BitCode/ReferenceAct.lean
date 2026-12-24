import TrimodularIP.BitCode.ShortQuery

/-! # Dimension-based preparation and decoding in Lemma 3.3(a) -/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Reference

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM GroupSFM.Machine
open Program Margin UnitBox
open scoped Classical

variable {K : ℕ} {E : Env (Reference K)}

/-- The number of input registers depends only on the dimensions. -/
theorem dimWords : Time (fun r : Reference K ↦ r.m + r.n) (fun r ↦ r.source.words) := by
  let N := fun r : Reference K ↦ r.m + r.n
  have hm : Time N (fun r ↦ r.m) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time N (fun r ↦ r.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hn.add hn).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have box := (mat.add ((rhs.add ((rhs.add row).add (.const 1))).add (.const 1))).add (.const 1)
  simp only [source, Value.words, Recovery.encoded_words, Value.rats_words, Value.mask_words]
  exact (box.add (((Small.const 1).add ((row.add rhs).add (.const 1))).add (.const 1))).add
    (.const 1)

/-- Recover the prime and slacks from the original data and start at the empty mask. -/
theorem startAct (h : Act E source) : Act E (fun r ↦ r.job.start.source) := by
  have u := Recovery.seedOfBox (fun r ↦ r.valid) (fun r ↦ r.positive) h.fst
  refine mapAct u (u.pair h) fun D a ↦ ?_
  have hs := Chart.slackCode a.snd.fst a.snd.snd.snd.fst
  have hj : SP D (fun r ↦ r.job.src) :=
    a.fst.both ((a.snd.fst.both (a.snd.snd.fst.both hs)).both
      (a.snd.snd.snd.snd.both (readPrime a.snd)))
  exact hj.both hj.snd.snd.fst.len.empty

/-- Keep a successful point or decode a failed search as a separating cut. -/
theorem finishAct (h : Act E (fun r ↦ r.job.start.source))
    (hresult : Computes E (fun r ↦ r.job.start.reply K)) : Computes E ok := by
  obtain ⟨v,hv,hr⟩ := hresult
  choose b z e hy hn using fun r ↦ Node.shape (hr r)
  have hj : Act E (fun r ↦ r.job.src) := h.fst
  have hp : Act E (fun r ↦ .pair (.bit (b r)) (z r)) := actCongr hv e
  let out := fun r ↦ if b r = true then Value.pair (.bit (b r)) (z r) else r.job.cut
  have ho : Act E out := mapAct hj.fst (hp.pair hj) fun D a ↦
    a.fst.fst.holds.ite a.fst ((Run.no D).both (Job.cutCode (I := job) a.snd))
  refine ⟨out,ho,fun r ↦ r.job.done (fun hb ↦ ?_) (hn r)⟩
  rw [← e r]
  exact hy r hb

end GroupOptimization.TrimodularIP.Nearby.Reference
