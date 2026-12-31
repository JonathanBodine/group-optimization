import GeneralDeltaIP.FlowAtlas.Index

/-! # Reading endpoints, marks and reduced costs from the selected rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {n m : Ω → ℕ}

theorem atomCode {v : ∀ i, State (Fin (n i))}
    (h : SP F (fun i ↦ .integerVector (atom (v i)))) :
    SP F (fun i ↦ (number (n i)).key (v i)) := by
  have ex (i) : ∃ j, j = (v i).1 := ⟨_,rfl⟩
  have k := h.len.selectIndex (R := fun i j ↦ j = (v i).1) ex fun K l j ↦
    (((h.pull l).entry j).eqQ (Run.zeroQ K)).neg.iff fun i ↦ by
      by_cases eq : i.2 = (v i.1).1 <;> cases e : (v i.1).2 <;> simp [atom,sgn,eq,e]
  have a : SP F (fun i ↦ .idx (v i).1.val) := k.congr fun i ↦ by rw [pick_spec (ex i)]
  have pos := (h.entry a).eqQ (Run.oneQ F)
  refine (pos.ite (WalkLP.nodeKey a true) (WalkLP.nodeKey a false)).congr fun i ↦ ?_
  cases e : (v i).2 <;> norm_num [atom,sgn,e] <;> rw [← e] <;> rfl

def record {m : ℕ} {J : Instance G} (e : Fin g ≃ G) (R : J.Roots (Fin m)) (j : Fin m) : Value :=
  .pair (.pair ((number J.n).key (R.dart j).tail) ((number J.n).key (R.dart j).head))
    (.pair (.rat (R.w j)) (.groupIndex e (R.gain j)))

variable {R : ∀ i, (J i).Roots (Fin (m i))} {k : ∀ i, Fin (m i)}

theorem recordCode (h : SP F (fun i ↦ (J i).input e))
    (j : SP F (fun i ↦ .idx ((R i).table (k i)).val))
    (u : SP F (fun i ↦ .idx ((R i).item (k i)).val))
    (p : SP F (fun i ↦ .idx ((R i).plus (k i)).val))
    (q : SP F (fun i ↦ .idx ((R i).minus (k i)).val)) :
    SP F (fun i ↦ record e (R i) (k i)) := by
  have path := h.fst.fst.get j
  have a : SP F (fun i ↦ .integerVector (atom ((R i).dart (k i)).tail)) :=
    (path.line p).congr fun i ↦ by simp [pathMatrix,(R i).atPlus,Instance.pin_atom,Value.integerVector]
  have b : SP F (fun i ↦ .integerVector (atom ((R i).dart (k i)).head)) :=
    (path.line q).congr fun i ↦ by simp [pathMatrix,(R i).atMinus,Instance.pin_atom,Value.integerVector]
  have menu := h.fst.snd.get j
  have old := menu.get (i := fun i ↦ (J i).x ((R i).table (k i))) (h.snd.fst.get j)
  have new := menu.get u
  have quote := h.snd.snd.fst
  have diff := quote.fst.fst.mulQ (new.snd.snd.subQ old.snd.snd)
  have loss := quote.snd.fst.snd.entry j
  have price := (quote.fst.snd.dot a).subQ (quote.fst.snd.dot b)
  refine ((atomCode a).both (atomCode b)).both (Run.both (P := fun _ _ ↦ True) ?_
    (groupMap₂ e (· - ·) new.snd.fst old.snd.fst))
  refine ((diff.subQ price).addQ (loss.addQ loss)).congr fun i ↦ ?_
  simp [Instance.Roots.w,Instance.weight,(R i).contrib_eq,Values,Dart.val,
    dotProduct,Finset.sum_sub_distrib,mul_sub,two_mul]


theorem records (h : SP F (fun i ↦ (J i).input e)) (ok : ∀ i, (J i).Ready r) :
    SP F (fun i ↦ .vec (keep (J i)).card (record e (roots (ok i)))) := by
  have ix := (maskCode h).orderedIndices (r := fun i ↦ (keep (J i)).card) fun _ ↦ rfl
  refine ix.len.vec fun _ l k ↦ ?_
  have a := (ix.pull l).get (i := fun i ↦ i.2) k
  obtain ⟨j,u,p,q⟩ := parts (J := fun i : Steps (fun i ↦ (keep (J i)).card) ↦ J i.1)
    (u := fun i ↦ (keep (J i.1)).orderEmbOfFin rfl i.2) (h.pull l) a
  exact recordCode (J := fun i : Steps (fun i ↦ (keep (J i)).card) ↦ J i.1)
    (m := fun i ↦ (keep (J i.1)).card) (R := fun i ↦ roots (ok i.1)) (k := fun i ↦ i.2) (h.pull l) j u p q

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
