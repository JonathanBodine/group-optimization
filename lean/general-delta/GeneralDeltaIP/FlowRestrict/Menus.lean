import GeneralDeltaIP.FlowRestrict.KeepCode
import GeneralDeltaIP.FlowRestrict.Correction

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}


variable {H : AddSubgroup G} {k : ℕ} (u : Fin k ≃ H) (D : ℕ)
    (p : ∀ i, Good r (C i) H)

theorem rowCode (hs : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e))
    (a : SP E (fun i ↦ .idx (j i).val)) :
    ISP E (fun i ↦ (menu e D (p i) (j i)).input u) := by
  have row := data.fst.snd.get (i := j) a
  have mask := keptCode D (fun i ↦ (p i).pos) data h a
  have ix := mask.orderedIndices (r := fun i ↦ (menu e D (p i) (j i)).size) (fun _ ↦ rfl)
  refine (ix.len.integer hs).vec fun _ l b ↦ ?_
  let P := Steps fun i ↦ (menu e D (p i) (j i)).size
  let y (i : P) := read e D (p i.1) (j i.1) i.2
  have key : SP _ (fun i : P ↦ .idx (y i).val) := (ix.pull l).get (i := fun i ↦ i.2) b
  have price := ((row.pull l).get (i := y) key).snd.snd
  have mov := moveCode (K := fun i : P ↦ K i.1) (j := fun i ↦ j i.1)
    (x := y) (data.pull l) (a.pull l) key
  have gain := labelCode (K := fun i : P ↦ K i.1) (j := fun i ↦ j i.1)
    (x := y) (l.silent hs) (data.pull l) (h.pull l) (a.pull l) key
  refine gain.share (l.silent hs) fun _ l' tag ↦ ?_
  exact ((mov.pull l').both ((groupMap e u (lower H) tag).both (price.pull l'))).integer
    (l'.silent (l.silent hs))

theorem menusCode (hs : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e)) :
    ISP E (fun i ↦ menus (menu e D (p i)) u) := by
  refine (data.fst.snd.len.integer hs).vec fun _ l j ↦ ?_
  exact rowCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) u D (fun i ↦ p i.1) (l.silent hs) (data.pull l) (h.pull l) j

theorem restoreCode {y : ∀ i, Pick (menu e D (p i))}
    (data : SP E (fun i ↦ (K i).input e)) (h : SP E (fun i ↦ (C i).data e))
    (keys : SP E (fun i ↦ .vec (K i).s fun j ↦ .idx (y i j).val)) :
    SP E (fun i ↦ (K i).keys (restore e D (p i) (y i))) := by
  refine keys.len.vec fun _ l j ↦ ?_
  have mask := keptCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) D (fun i ↦ (p i.1).pos) (data.pull l) (h.pull l) j
  have ix := mask.orderedIndices (r := fun i ↦ (menu e D (p i.1) i.2).size) (fun _ ↦ rfl)
  exact ix.get (i := fun i ↦ y i.1 i.2) ((keys.pull l).get (i := fun i ↦ i.2) j)

theorem memberCode {a : Ω → G} (H : AddSubgroup G)
    (key : SP E (fun i ↦ .groupIndex e (a i))) :
    SP E (fun i ↦ .bit (decide (a i ∈ H))) := by
  refine groupBranch e (body := fun x _ ↦ .bit (decide (x ∈ H))) key fun x ↦ ?_
  cases decide (x ∈ H)
  · exact Run.no E
  exact Run.yes E

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
