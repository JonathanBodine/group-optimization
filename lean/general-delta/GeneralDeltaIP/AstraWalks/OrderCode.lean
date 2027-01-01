import GeneralDeltaIP.AstraWalks.ArcCode

/-! # Adaptive search in time polynomial in the size of the successful list -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


namespace Code

open GroupSFM GroupSFM.Machine Stable

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}

variable {w : Ω → ℕ} {S T : ∀ i, Finset (Fin (J i).n)}
    {v : ∀ i, Fin (J i).n}

def opt (J : Job) := scan J.graph J.m

def order (J : Job) := place J.graph (opt J)

def rankCode {n : ℕ} (r : Fin n → ℕ) := Value.vec n fun v ↦ .idx (r v)

theorem search (d : SP E (fun i ↦ (J i).data))
    (h : Time E.N (fun i ↦ ((J i).m+1)^opt (J i))) :
    SP E (fun i ↦ .idx (opt (J i))) := by
  let B i t := Value.idx (scan (J i).graph t)
  have store : Storage E (fun i ↦ (J i).m) B (fun _ _ _ ↦ True) := by
    constructor
    · exact (d.snd.len.idx_time.pull Sigma.fst).mono fun i ↦
        Nat.succ_le_of_lt ((scan_size _ _).trans_lt i.2.isLt)
    exact .const 0
  refine d.snd.len.fold (s := B) (Run.zero E) store ?_
  intro D l j g
  unfold B at g ⊢
  have size : Time D.N (fun i ↦ ((J i.1).m+1)^scan (J i.1).graph i.2.val) :=
    (l.time h).mono fun _ ↦ Nat.pow_le_pow_right (by omega) (scan_le (found _) _)
  have u := liveCode (d.pull l) g (optionsCode (d.pull l) g size) (d.fst.empty.pull l)
  exact (u.iteIdx g (g.add (Run.const D 1))).congr fun _ ↦ by rw [scan]

theorem chainCode (d : SP E (fun i ↦ (J i).data))
    (p : SP E (fun i ↦ .idx (w i))) (a : SP E (fun i ↦ listCode (J i) (w i)))
    {k : Ω → ℕ} (z : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .mask (chain (J i).graph (w i) (k i))) := by
  let B i t := Value.mask (chain (J i).graph (w i) t)
  refine z.fold (s := B) d.fst.empty (Storage.masks d.fst.idx_time) fun D l _ s ↦ ?_
  exact advanceCode (E := D) (J := fun i ↦ J i.1) (w := fun i ↦ w i.1) (S := fun i ↦ chain (J i.1).graph (w i.1) i.2.val)
    (d.pull l) (p.pull l) (a.pull l) s

theorem ranks (d : SP E (fun i ↦ (J i).data))
    (h : Time E.N (fun i ↦ ((J i).m+1)^opt (J i))) :
    SP E (fun i ↦ rankCode (order (J i))) := by
  have p := search d h
  have a := optionsCode d p h
  refine d.fst.vec fun D l j ↦ ?_
  unfold order place
  refine Run.card ((d.fst.pull l).mask fun H r k ↦ ?_)
  have s := chainCode (d.pull (r.trans l)) (p.pull (r.trans l))
    (a.pull (r.trans l)) (k.add (Run.const H 1))
  exact (s.mem (j.pull r)).neg.iff fun _ ↦ by simp

end Code
end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

