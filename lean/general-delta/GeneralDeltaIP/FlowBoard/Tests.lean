import GeneralDeltaIP.FlowPiece.Results
import GeneralDeltaIP.FlowRestrict.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}

open Atlas.Code

theorem subsetCode {n : Ω → ℕ} {X Y : ∀ i, Finset (State (Fin (n i)))}
    (x : SP F (fun i ↦ (Atlas.number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (Atlas.number (n i)).bits (Y i))) :
    SP F (fun i ↦ .bit (decide (X i ⊆ Y i))) := by
  refine (x.len.all (R := fun i k ↦ (Atlas.number (n i)).e k ∈ X i →
      (Atlas.number (n i)).e k ∈ Y i) ?_).iff fun i ↦ ?_
  · intro _ l j
    exact (readBit (j := fun i ↦ i.2) (x.pull l) j).imp
      (readBit (j := fun i ↦ i.2) (y.pull l) j)
  exact ⟨fun h v hv ↦ by
    obtain ⟨k,rfl⟩ := (Atlas.number (n i)).e.surjective v
    exact h k hv,fun h _ hv ↦ h hv⟩

omit [AddCommGroup G] in
theorem edgeCode (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i)))
    (y : SP F (fun i ↦ (Atlas.number (K i).n).bits (Y i)))
    (hx : ∀ i, X i ∈ Set.range (A i).state) (hy : ∀ i, Y i ∈ Set.range (A i).state) :
    SP F (fun i ↦ .bit (decide ((A i).Edge (X i) (Y i)))) := by
  have xy := difference x y
  have close := x.len.any (R := fun i k ↦ centers (A i) (X i \ Y i) k) ?_
  · refine (((subsetCode y x).conj (subsetCode x y).neg).conj close).iff fun i ↦ ?_
    rw [Atlas.Edge,and_iff_right (hx i),and_iff_right (hy i)]
    exact and_congr Iff.rfl ⟨fun ⟨k,h⟩ ↦ ⟨_,h⟩,hasCenter⟩
  intro _ l j
  have row := (data.snd.snd.fst.pull l).get (i := fun i ↦ i.2) j
  exact (subsetCode (Y := fun i : Steps (fun i ↦ (Atlas.number (K i).n).n) ↦ (A i.1).close ((Atlas.number (K i.1).n).e i.2))
    (xy.pull l) row).iff fun _ ↦ Iff.rfl

theorem rareCode (H : AddSubgroup G) (data : SP F (fun i ↦ (K i).input e))
    (time : SP F (fun i ↦ .rat (t i))) :
    SP F (fun i ↦ .mask ((K i).rare H (t i))) := by
  refine data.fst.snd.len.mask fun _ l j ↦ ?_
  have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have old := row.get (i := fun i ↦ (K i.1).x i.2) ((data.snd.fst.pull l).get (i := fun i ↦ i.2) j)
  let T := Steps fun i ↦ (K i).s
  refine (row.len.any (R := fun (i : T) k ↦ (K i.1).move i.2 k = 0 ∧
    (K i.1).shift i.2 k ∉ H ∧
    (((K i.1).q.scale * (((K i.1).T i.2).c k - ((K i.1).T i.2).c ((K i.1).x i.2)) : ℤ) : ℚ) ≤ t i.1)
    ?_).iff fun _ ↦ by simp [rare]
  intro _ u k
  have now := (row.pull u).get (i := fun i ↦ i.2) k
  have gain := groupMap₂ e (· - ·) now.snd.fst (old.snd.fst.pull u)
  have loss := (data.snd.snd.fst.fst.fst.pull (u.trans l)).mulQ
    (now.snd.snd.subQ (old.snd.snd.pull u))
  have eq := now.fst.heightsEq (old.fst.pull u)
  exact (eq.conj ((Limit.memberCode H gain).neg.conj (loss.leQ (time.pull (u.trans l))))).iff
    fun i ↦ by simp [move,shift,sub_eq_zero]

end Board

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
