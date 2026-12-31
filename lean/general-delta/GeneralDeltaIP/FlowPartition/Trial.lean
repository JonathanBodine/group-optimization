import GeneralDeltaIP.FlowPartition.Call

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

open Graphic.Grid

def live (J : Instance G) := univ.filter J.q.active

def cuts (J : Instance G) := (live J).orderEmbOfFin rfl

def tasks (J : Instance G) (m g : ℕ) := (live J).card*m*g

def proposal {m : ℕ} (J : Instance G) (w : Fin m → J.Word) (a : Fin (tasks J m g)) :=
  side J (J.q.shore (cuts J (row (row a)))) (w (col (row a)))

theorem hard {m : ℕ} {w : Fin m → J.Word} (a : Fin (tasks J m g)) (ok : J.Ready r) :
    ¬balance J.A (proposal J w a).S ∧ ¬balance J.A (proposal J w a).Sᶜ :=
  ok.quoted.hard _ (mem_filter.mp ((live J).orderEmbOfFin_mem rfl (row (row a)))).2

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}
variable {m : Ω → ℕ} {src : Ω → Value} {W : ∀ i, Fin (m i) → (K i).Word}

omit [AddCommGroup G] in
theorem liveCode (data : SP E (fun i ↦ (K i).input e)) :
    SP E (fun i ↦ .mask (live (K i))) := by
  have q := data.snd.snd.fst.snd.snd
  refine q.len.mask fun F l j ↦ ?_
  exact ((q.pull l).get (i := fun i ↦ i.2) j).fst.iff fun i ↦ by simp [live]

omit [AddCommGroup G] in
theorem proposalCode {a : ∀ i, Fin (tasks (K i) (m i) g)}
    (data : SP E (fun i ↦ (K i).input e))
    (list : SP E (fun i ↦ .vec (m i) fun j ↦ (K i).keys (W i j)))
    (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .pair (proposal (K i) (W i) (a i)).info (.groupIndex e (e (col (a i))))) := by
  have mask := liveCode data
  have ix := mask.orderedIndices (r := fun i ↦ (live (K i)).card) fun _ ↦ rfl
  have prod := ix.len.mul list.len
  have z := prod.gridRow (Run.const E g) idx
  have tag := (Run.const E g).unpackVertex prod idx
  have j := ix.len.gridRow list.len z
  have k := list.len.unpackVertex ix.len z
  have u := ix.get (i := fun i ↦ row (row (a i))) j
  have hs := (data.snd.snd.fst.snd.snd.get (i := fun i ↦ cuts (K i) (row (row (a i)))) u).snd
  have w := list.get (i := fun i ↦ col (row (a i))) k
  refine (sideCode (K := K) data.fst.fst hs w).both (Q := fun _ _ ↦ True) ?_
  exact tag.congr fun i ↦ by simp [Value.groupIndex,Graphic.Grid.col]

theorem trials (solve : ∀ u, u < r → FixedPrice u e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (data : Binary src (fun i ↦ (K i).input e))
    (list : Binary src (fun i ↦ .vec (m i) fun j ↦ (K i).keys (W i j)))
    (ok : ∀ i, (K i).Ready r) :
    ∃ B : ∀ i, Fin (tasks (K i) (m i) g) → Marks.Bid (K i).T,
      Binary src (fun i ↦ .vec (tasks (K i) (m i) g) fun j ↦ (B i j).data) ∧
      ∀ i j, matchGoal (proposal (K i) (W i) j) (e (col j)) (B i j) := by
  let n (i : Ω) := tasks (K i) (m i) g
  have count : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map seed (data.pair list) fun E h ↦
      ((liveCode h.fst).card.mul h.snd.len).mul (Run.const E g)
  let arg := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have ww := arg.fst.seq (list.pull Sigma.fst)
  have inpt := Binary.map ss (dd.pair (ww.pair arg.snd)) fun _ h ↦
    proposalCode (K := fun i : Steps n ↦ K i.1) (W := fun i ↦ W i.1)
      (a := fun i ↦ i.2) h.fst h.snd.fst h.snd.snd
  obtain ⟨b,code,spec⟩ := call (K := fun i : Steps n ↦ K i.1)
    (D := fun i ↦ proposal (K i.1) (W i.1) i.2) (a := fun i ↦ e (col i.2))
    solve ss dd inpt.fst inpt.snd (fun i ↦ ok i.1) (fun i ↦ hard i.2 (ok i.1))
  exact ⟨fun i j ↦ b ⟨i,j⟩,Binary.tab count code,fun i j ↦ spec ⟨i,j⟩⟩

end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables
