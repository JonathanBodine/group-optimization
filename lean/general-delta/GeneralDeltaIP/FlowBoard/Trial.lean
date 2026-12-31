import GeneralDeltaIP.FlowBoard.Flags

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

open Graphic.Grid

section

variable {m : ℕ} (e : Fin g ≃ G) (A : Atlas J.n G) (w : Fin m → J.Word)
  (d : J.Word)

def count {n : ℕ} (A : Atlas n G) (m g : ℕ) := A.count*A.count*g*g*m

def trial (i : Fin (count A m g)) : J.Trial :=
  ⟨A.state (row (row (row (row i)))), A.state (col (row (row (row i)))),
    e (col (row (row i))), e (col (row i)), w (col i)⟩

def mask := univ.filter fun i : Fin (count A m g) ↦
  A.Edge (trial e A w i).X (trial e A w i).Y ∧ J.separate d (trial e A w i).p

def choose (i : Fin (mask e A w d).card) : J.Trial :=
  trial e A w ((mask e A w d).orderEmbOfFin rfl i)

omit [AddCommGroup G] in
theorem selected (i : Fin (mask e A w d).card) : A.Edge (choose e A w d i).X
    (choose e A w d i).Y ∧ J.separate d (choose e A w d i).p :=
  (mem_filter.mp ((mask e A w d).orderEmbOfFin_mem rfl i)).2

omit [AddCommGroup G] in
theorem covers (rich : ∀ y, (Few.diff J y).card ≤ 2*B → ∃ i, w i = y)
    (t : J.Trial) (edge : A.Edge t.X t.Y) (sep : J.separate d t.p)
    (sm : (Few.diff J t.p).card ≤ 2*B) : ∃ i, choose e A w d i = t := by
  obtain ⟨i,hi⟩ := edge.1
  obtain ⟨j,hj⟩ := edge.2.1
  obtain ⟨k,hk⟩ := rich t.p sm
  let idx : Fin (count A m g) := Graphic.Grid.pack (Graphic.Grid.pack
    (Graphic.Grid.pack (Graphic.Grid.pack i j) (e.symm t.a)) (e.symm t.b)) k
  have hit : trial e A w idx = t := by simp [trial,idx,hi,hj,hk]
  have mem : idx ∈ mask e A w d := mem_filter.mpr ⟨mem_univ _,by rw [hit];exact ⟨edge,sep⟩⟩
  obtain ⟨l,hl⟩ := ((mask e A w d).range_orderEmbOfFin rfl).ge mem
  exact ⟨l,by unfold choose; rw [hl,hit]⟩

end

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}
    {W : ∀ i, (K i).Trial} {τ : Ω → ℚ} {d : ∀ i, (K i).Word}

variable {m : Ω → ℕ} {w : ∀ i, Fin (m i) → (K i).Word}

omit [AddCommGroup G] in
theorem trialCode {a : ∀ i, Fin (count (A i) (m i) g)}
    (data : SP F (fun i ↦ (A i).input e))
    (list : SP F (fun i ↦ .vec (m i) fun j ↦ (K i).keys (w i j)))
    (idx : SP F (fun i ↦ .idx (a i).val)) :
    SP F (fun i ↦ input e (trial e (A i) (w i) (a i))) := by
  have v := data.snd.fst
  have pairs := v.len.mul v.len
  have gs := Run.const F g
  have gap := pairs.mul gs
  have full := gap.mul gs
  have h0 := full.gridRow list.len idx
  have h1 := gap.gridRow gs h0
  have h2 := pairs.gridRow gs h1
  have x := v.get (i := fun i ↦ row (row (row (row (a i))))) (v.len.gridRow v.len h2)
  have y := v.get (i := fun i ↦ col (row (row (row (a i))))) (v.len.unpackVertex v.len h2)
  have p := list.get (i := fun i ↦ col (a i)) (list.len.unpackVertex full idx)
  have marks := (gs.unpackVertex pairs h1).both (gs.unpackVertex gap h0)
  refine (x.both y).both (p.both (Q := fun _ _ ↦ True) ?_)
  exact marks.congr fun i ↦ by simp [Value.groupIndex,trial,Graphic.Grid.col]

omit [AddCommGroup G] in
theorem separateCode (data : SP F (fun i ↦ (K i).input e))
    (a : SP F (fun i ↦ (K i).keys (d i))) (b : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ .bit (decide ((K i).separate (d i) (y i)))) := by
  refine (a.len.all (R := fun i j ↦ d i j ≠ (K i).x j → y i j = (K i).x j) ?_).iff
    fun _ ↦ Iff.rfl
  intro _ l j
  have x := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have u := (a.pull l).get (i := fun i ↦ i.2) j
  have v := (b.pull l).get (i := fun i ↦ i.2) j
  exact (u.eqFin x).neg.imp (v.eqFin x)

omit [AddCommGroup G] in
theorem maskCode (data : SP F (fun i ↦ (K i).input e))
    (atlas : SP F (fun i ↦ (A i).input e)) (keys : SP F (fun i ↦ (K i).keys (d i)))
    (list : SP F (fun i ↦ .vec (m i) fun j ↦ (K i).keys (w i j))) :
    SP F (fun i ↦ .mask (mask e (A i) (w i) (d i))) := by
  have v := atlas.snd.fst.len
  have gs := Run.const F g
  have size : SP F (fun i ↦ .idx (count (A i) (m i) g)) :=
    (((v.mul v).mul gs).mul gs).mul list.len
  refine size.mask fun _ l j ↦ ?_
  let P := Steps fun i ↦ count (A i) (m i) g
  have h := trialCode (K := fun i : P ↦ K i.1) (w := fun i ↦ w i.1) (a := fun i ↦ i.2)
    (atlas.pull l) (list.pull l) j
  have edge := edgeCode (K := fun i : P ↦ K i.1) (atlas.pull l) h.fst.fst h.fst.snd
    (fun _ ↦ ⟨_,rfl⟩) (fun _ ↦ ⟨_,rfl⟩)
  have sep := separateCode (data.pull l) (keys.pull l) h.snd.fst
  exact (edge.conj sep).iff fun _ ↦ by simp [mask]

omit [AddCommGroup G] in
theorem chooseCode {a : ∀ i, Fin (mask e (A i) (w i) (d i)).card}
    (atlas : SP F (fun i ↦ (A i).input e))
    (list : SP F (fun i ↦ .vec (m i) fun j ↦ (K i).keys (w i j)))
    (msk : SP F (fun i ↦ .mask (mask e (A i) (w i) (d i))))
    (idx : SP F (fun i ↦ .idx (a i).val)) :
    SP F (fun i ↦ input e (choose e (A i) (w i) (d i) (a i))) := by
  have ar := msk.orderedIndices (r := fun i ↦ (mask e (A i) (w i) (d i)).card) (fun _ ↦ rfl)
  exact trialCode (K := K) (w := w)
    (a := fun i ↦ (mask e (A i) (w i) (d i)).orderEmbOfFin rfl (a i))
    atlas list (ar.get (i := a) idx)

end Board

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
