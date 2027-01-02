import TrimodularIP.Timing.Budget

/-!
Composition with a binary-time unit-box solver.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

open Program

variable {Ω : Type*} {E : Env Ω} {m n r t : Ω → ℕ}
  {p : ∀ u, Fin (r u) → Fin (m u)} {S : ∀ u, Strip (Fin (m u)) (n u)}
  {w : ∀ u, Vec ℤ (n u)}

/-- One invocation of the unit-box solver. The only addition to the
subroutine dimension is the actual width of its input. -/
theorem invoke (solve : UnitBox.BinarySolver)
    (hx : Act E (fun i ↦ (ordered (S i) (p i)).encoded (Strip.pad (r i) (w i))))
    (hm : Time E.N m) (hn : Time E.N n) (hr : Time E.N r) (ht : Time E.N t)
    (hv : ∀ i, ((S i).box (p i)).Admissible)
    (ha : ∀ i j k, |(S i).M j k| ≤ 3) (hl : ∀ i j, |(S i).l j| ≤ 6*(n i:ℤ))
    (hw : ∀ i j, (w i j).natAbs ≤ 2 ^ t i) :
    ∃ o : ∀ i, Option (Vec ℤ (n i+r i)), Act E (fun i ↦ vectorReply (o i)) ∧
      ∀ i, ((S i).box (p i)).Optimum (Strip.pad (r i) (w i)) (o i) := by
  have hb := ((ht.add ((Small.const 6).mul hn)).add (.const 3)).add (.const 3)
  have width := hb.mono fun i ↦ packed_width (S := S i) (p := p i) (ha i) (hl i) (hw i)
  have dim := ((hm.add hr).add (hn.add hr)).add width
  have valid (i) : (ordered (S i) (p i)).Admissible :=
    UnitBox.reindex_admissible _ _ (hv i)
  obtain ⟨q,d,e,hq⟩ := solve
  obtain ⟨z,hz,ok⟩ := subroutine hx dim fun i ↦
    hq (ordered (S i) (p i)) (Strip.pad (r i) (w i)) (rank_of_full (valid i).1)
      (rank_minors (valid i).1 (valid i).2)
  choose o he ho using fun i ↦ unpack_reply (S := S i) (p := p i) (w := w i) (ok i)
  exact ⟨o,actCongr hz he,ho⟩

theorem encodeAct (u : Act E (fun _ ↦ Seed.seed true))
    (hm : Act E (fun i ↦ .integerMatrix (S i).M))
    (hl : Act E (fun i ↦ .integerVector (S i).l))
    (hk : Act E (fun i ↦ .indices (S i).k))
    (hp : Act E (fun i ↦ .indices fun j ↦ (p i j).val))
    (hw : Act E (fun i ↦ .integerVector (w i))) :
    Act E (fun i ↦ (ordered (S i) (p i)).encoded (Strip.pad (r i) (w i))) := by
  refine mapAct u ((hm.pair hl).pair (hk.pair (hp.pair hw))) fun _ x ↦ ?_
  exact encodeCode (S := S) (p := p) x.fst.fst x.fst.snd x.snd.fst x.snd.snd.fst x.snd.snd.snd

end GroupOptimization.TrimodularIP.Short.Translation
