import GeneralDeltaIP.AstraWalks.PriceCode

/-! # Programmable threshold selection from the vertex breakpoints -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

namespace Code

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}


variable {P : ∀ i, Price (J i).graph} {v y : ∀ i, Fin (J i).n}
    {s : ∀ i, Stage (Fin (J i).n)} {F : ∀ i, Finset (Fin (J i).m)}

open Price

variable {B : ∀ i, Finset (Fin (J i).n)}

theorem freeCode (h : SP E (fun i ↦ (J i).data)) (d : SP E (fun i ↦ stage (s i))) :
    SP E (fun i ↦ .mask ((s i).free (J i).graph)) := by
  refine h.snd.len.mask fun _ l j ↦ ?_
  have e := (h.snd.pull l).get (i := fun i ↦ i.2) j
  have A := d.fst.pull l
  exact (((A.mem e.fst.fst).neg).conj ((A.mem e.snd.fst).neg)).iff fun _ ↦ by simp [Stage.free]

theorem border (h : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (F i)))
    (a : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (boundary (J i).graph (F i) (B i))) := by
  refine h.snd.len.mask fun _ l j ↦ ?_
  have e := (h.snd.pull l).get (i := fun i ↦ i.2) j
  have x := (a.pull l).mem e.fst.fst
  have y := (a.pull l).mem e.snd.fst
  refine (((u.pull l).mem j).conj (((x.imp y).conj (y.imp x)).neg)).iff fun i ↦ ?_
  simp only [boundary,mem_filter,iff_iff_implies_and_implies]

theorem near (h : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (F i)))
    (a : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (incidentTo (J i).graph (F i) (B i))) := by
  refine h.snd.len.mask fun _ l j ↦ ?_
  have e := (h.snd.pull l).get (i := fun i ↦ i.2) j
  have x := (a.pull l).mem e.fst.fst
  have y := (a.pull l).mem e.snd.fst
  exact (((u.pull l).mem j).conj (x.disj y)).iff fun _ ↦ by simp [incidentTo]

theorem test (p : SP E (fun i ↦ payload (P i))) (u : SP E (fun i ↦ .mask (F i)))
    (a : SP E (fun i ↦ .idx (v i).val)) (b : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .bit (decide ((P i).Good (F i) (v i) (B i)))) := by
  have d := p.snd.fst
  have A := b.len.all (R := fun i j ↦ j ∈ B i → (P i).p < (P i).score (v i) j) (by
    intro D l j
    refine ((b.pull l).mem j).imp (Q := fun _ _ ↦ True) ?_
    exact ((d.pull l).ltQ (scoreCode (p.pull l) (a.pull l) j)).iff fun _ ↦ Int.cast_lt)
  have c := (border p.fst u b).card.castQ
  have z := sumCode p u.len.univ
  have e := (c.mulQ d).leQ z
  have q := (c.eqQ (Run.zeroQ E)).disj (d.leQ (sumCode p (near p.fst u b)))
  refine ((b.mem a).conj (A.conj (e.conj q))).iff fun i ↦ ?_
  unfold Good
  norm_cast

theorem selected (p : SP E (fun i ↦ payload (P i))) (d : SP E (fun i ↦ stage (s i)))
    (a : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .idx ((P i).pick (s i) (v i)).val) := by
  have f := freeCode p.fst d
  refine p.fst.fst.selectIndex (fun i ↦ (P i).breakpoint (v i) ((s i).free (J i).graph)) ?_
  intro D l j
  exact test (p.pull l) (f.pull l) (a.pull l) (ballCode (p.pull l) (a.pull l) j)

theorem updateCode (p : SP E (fun i ↦ payload (P i))) (d : SP E (fun i ↦ stage (s i)))
    (a : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ stage ((P i).update (s i) (v i))) := by
  have B : SP E (fun i ↦ .mask ((P i).block (s i) (v i))) :=
    ballCode p a (selected p d a)
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact p.fst.fst.mask fun _ l j ↦
      (((d.fst.pull l).mem j).disj ((B.pull l).mem j)).iff fun _ ↦ by
        simp only [update,advance,mem_union]
  refine p.fst.fst.mask fun D l j ↦ ?_
  have fresh := ((B.pull l).mem j).conj ((d.fst.pull l).mem j).neg
  have flip := (heightCode (p.pull l) (a.pull l) j).ltQ (Run.zeroQ D)
  refine (((d.snd.pull l).mem j).disj (fresh.conj flip)).iff fun _ ↦ ?_
  simp [update,advance]

end Code
end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
