import GeneralDeltaIP.FlowAtlas.Network

/-! # Computing symmetric arc lengths and reindexing the plan -/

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

theorem tollCode {y : ∀ i, Gain.Price (number (n i)).n}
    (a : SP F (fun i ↦ (y i).encode)) :
    SP F (fun i ↦ .rats (toll (y i))) := by
  refine a.snd.len.vector fun _ l j ↦ ?_
  exact (((a.snd.pull l).entry j).divQ (a.fst.pull l) fun i ↦ by
    exact_mod_cast (y i.1).pos.ne').absQ

theorem lengthCode {y : ∀ i, Gain.Price (number (J i).n).n} {t : Ω → ℤ}
    (num : SP F (fun i ↦ .idx (J i).n))
    (a : SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (start (R i) k).val))
    (b : SP F (fun i ↦ .vec (number (m i)).n fun k ↦ .idx (stop (R i) k).val))
    (cost : SP F (fun i ↦ .integerVector (bill (R i) U C)))
    (data : SP F (fun i ↦ (y i).encode))
    (ht : SP F (fun i ↦ .rat (t i))) (pos : ∀ i, 0 < t i) :
    SP F (fun i ↦ .rats (length4 (R i) (y i) (t i) U C)) := by
  have arr := tollCode (n := fun i ↦ (J i).n) data
  refine a.len.vector fun K l j ↦ ?_
  have first := (a.pull l).get (i := fun i ↦ i.2) j
  have last := (b.pull l).get (i := fun i ↦ i.2) j
  let X := Steps (fun i ↦ (number (m i)).n)
  have flipped := mateCode (n := fun i : X ↦ (J i.1).n) (num.pull l)
    (WalkLP.atKey (fun i : X ↦ number (J i.1).n) (j := fun i : X ↦ start (R i.1) i.2) first)
  have A := (arr.pull l).entry (j := fun i : X ↦ stop (R i.1) i.2) last
  have B := (arr.pull l).entry (j := fun i : X ↦ mirror (start (R i.1) i.2)) flipped
  have base := ((cost.pull l).entry j).divQ (ht.pull l) fun i ↦ by
    exact_mod_cast (pos i.1).ne'
  exact ((Run.const K 4).castQ.mulQ ((base.addQ A).addQ B)).congr fun _ ↦ by simp [length4]

theorem bits_eq {n : ℕ} (X : Finset (Id n)) :
    (number n).bits (liftSet X) = Value.mask X := by
  refine congrArg (Value.vec _) (funext fun _ ↦ ?_)
  simp

theorem input_eq {n : ℕ} (e : Fin g ≃ G) (y : Gain.Price (number n).n)
    (p : Orders.Plan (number n).n (G ⧸ H)) :
    (restore H y p).input e =
    .pair (.rats (toll y)) (.pair (.vec p.count fun j ↦ .mask (p.state j))
      (.pair (.vec (number n).n fun j ↦ .mask (p.close j))
        (.vec (number n).n fun j ↦ .vec (number n).n fun k ↦ .groupIndex e (p.tag j k).out))) := by
  simp only [input,restore,bits_eq,Numbering.table,Equiv.symm_apply_apply]
  rfl

theorem restoreCode {y : ∀ i, Gain.Price (number (n i)).n}
    {p : ∀ i, Orders.Plan (number (n i)).n (G ⧸ H)} (e : Fin g ≃ G)
    (a : SP F (fun i ↦ (y i).encode))
    (b : SP F (fun i ↦ (p i).input d)) :
    SP F (fun i ↦ (restore H (y i) (p i)).input e) := by
  simp_rw [input_eq]
  refine (tollCode (n := n) a).both (b.fst.both (b.snd.fst.both (Q := fun _ _ ↦ True) ?_))
  refine a.snd.len.vec fun _ l j ↦ (a.snd.len.pull l).vec fun _ r k ↦ ?_
  have row := (b.snd.snd.pull l).get (i := fun i ↦ i.2) j
  exact groupMap d e Quotient.out ((row.pull r).get (i := fun i ↦ i.2) k)

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
