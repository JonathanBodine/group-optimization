import GeneralDeltaIP.FlowAtlas.Data
import GeneralDeltaIP.FlowAtlas.Scale

/-! # Computing the quotient graph, including both orientations -/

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

variable {R : ∀ i, (J i).Roots (Fin (m i))} {h : ℕ} (H : AddSubgroup G)
  (d : Fin h ≃ G ⧸ H) (U C : ℕ)

theorem mateCode {v : ∀ i, State (Fin (n i))}
    (num : SP F (fun i ↦ .idx (n i)))
    (key : SP F (fun i ↦ (number (n i)).key (v i))) :
    SP F (fun i ↦ (number (n i)).key (mate (v i))) := by
  obtain ⟨x,b⟩ := WalkLP.nodeParts num key
  have test := (b.eqFin (WalkLP.side true)).iff (B := fun i ↦ (v i).2 = true)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  refine (test.ite (WalkLP.nodeKey x false) (WalkLP.nodeKey x true)).congr fun i ↦ ?_
  cases he : (v i).2 <;> simp [mate,he] <;> rfl

theorem orientations (f : ∀ i, State (Fin (m i)) → Value)
    (a : SP F (fun i ↦ .vec (m i) fun j ↦ f i (j,true)))
    (b : SP F (fun i ↦ .vec (m i) fun j ↦ f i (j,false))) :
    SP F (fun i ↦ (number (m i)).table (f i)) := by
  refine NumberLP.prodTable (fun i ↦ .fin (m i)) (fun _ ↦ .binary) f (Run.const F 2)
    (a.len.vec fun _ l j ↦ ?_)
  refine Run.fixedVector fun k ↦ ?_
  cases Numbering.binary.e k
  · exact ((b.pull l).get (i := fun i ↦ i.2) j)
  exact ((a.pull l).get (i := fun i ↦ i.2) j)

theorem startCode (num : SP F (fun i ↦ .idx (J i).n))
    (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (start (R i) k).val) := by
  refine orientations (m := m) (fun i j ↦ (number (J i).n).key ((R i).graph.tail j))
    (a.len.vec fun _ l j ↦ ?_) (a.len.vec fun _ l j ↦ ?_)
  · exact ((a.pull l).get (i := fun i ↦ i.2) j).fst.fst
  exact mateCode (n := fun i : Steps m ↦ (J i.1).n) (v := fun i ↦ ((R i.1).dart i.2).head) (num.pull l)
    ((a.pull l).get (i := fun i ↦ i.2) j).fst.snd

theorem stopCode (num : SP F (fun i ↦ .idx (J i).n))
    (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (stop (R i) k).val) := by
  refine orientations (m := m) (fun i j ↦ (number (J i).n).key ((R i).graph.head j))
    (a.len.vec fun _ l j ↦ ?_) (a.len.vec fun _ l j ↦ ?_)
  · exact ((a.pull l).get (i := fun i ↦ i.2) j).fst.snd
  exact mateCode (n := fun i : Steps m ↦ (J i.1).n) (v := fun i ↦ ((R i.1).dart i.2).tail) (num.pull l)
    ((a.pull l).get (i := fun i ↦ i.2) j).fst.fst

theorem labelCode (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ (labels (R i) H d).input) := by
  have table : SP F (fun _ ↦ .fixedTable d) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const F _
  have single : SP F (fun i ↦ .vec (m i) fun j ↦
      .groupIndex d (QuotientAddGroup.mk' H ((R i).gain j))) :=
    a.len.vec fun _ l j ↦ groupMap e d (QuotientAddGroup.mk' H)
      ((a.pull l).get (i := fun i ↦ i.2) j).snd.snd
  have both := orientations (fun i j ↦
    .groupIndex d (QuotientAddGroup.mk' H ((R i).gain j.1))) single single
  exact table.both (both.both (Run.const F (d.symm 0).val))

theorem billCode (a : SP F (fun i ↦ .vec (m i) (record e (R i)))) :
    SP F (fun i ↦ .integerVector (bill (R i) U C)) := by
  have single : SP F (fun i ↦ .vec (m i) fun j ↦
      .rat ((U:ℤ) * C * (R i).w j : ℤ)) := by
    refine a.len.vec fun K l j ↦ ?_
    have w := ((a.pull l).get (i := fun i ↦ i.2) j).snd.fst
    exact (((Run.const K U).castQ.mulQ (Run.const K C).castQ).mulQ w).congr fun _ ↦ by simp
  exact orientations (fun i j ↦ .rat ((U:ℤ) * C * (R i).w j.1 : ℤ)) single single

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
