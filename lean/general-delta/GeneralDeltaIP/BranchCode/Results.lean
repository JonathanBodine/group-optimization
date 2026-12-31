import GeneralDeltaIP.BranchCode.Call
import GeneralDeltaIP.PanelList.Results
import GeneralDeltaIP.PanelBest.Results

/-! # Uniform composition of the comparison branches -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

theorem Panel.solve {Ω : Type} {D : Ω → Panel} {k L M : ℕ} {P : Task → Prop}
    (solver : UniformExact P) (h : ∀ i, (D i).Valid k L)
    (hw : ∀ i a j, |(D i).J.W a j| ≤ (M : ℤ)) (cover : ∀ i, (D i).Covers P M)
    (I : ∀ i, Box (D i).J.n) (c : ∀ i, Fin (D i).J.n → ℤ) :
    Procedure (fun i ↦ (D i).input (I i) (c i)) (fun i ↦ (D i).optimal (I i) (c i)) := by
  let src := fun i ↦ (D i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst.fst
  have bound : Binary src (fun i ↦ .idx ((D i).J.n * L)) :=
    Binary.map seed arg.fst.snd.snd fun E a ↦ a.len.mul (Run.const E L)
  obtain ⟨l,v,list,covers⟩ := Panel.tuplesCode k (fun i ↦ (h i).few) seed
    (Act.len arg.snd.snd.snd) bound
  have a := Binary.arg (fun i : Steps l ↦ src i.1) (fun i ↦ .idx i.2.val)
  have val : Binary (fun i : Steps l ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ .integerVector (v i.1 i.2)) :=
    Binary.map (a.fst.seq (seed.pull Sigma.fst)) ((a.fst.seq (list.pull Sigma.fst)).pair a.snd)
      fun _ g ↦ g.fst.get (i := fun i ↦ i.2) g.snd
  have run := Panel.offerCode (D := fun i : Steps l ↦ D i.1) (I := fun i ↦ I i.1)
    (c := fun i ↦ c i.1) (v := fun i ↦ v i.1 i.2) solver (fun i ↦ h i.1)
    (fun i ↦ hw i.1) (fun i ↦ cover i.1) a.fst val
  obtain ⟨ys,items,hy⟩ := Procedure.tab
    (p := fun i j ↦ (D i).Offer (I i) (c i) (v i j)) (Act.len list) run
  have best := Panel.bestCode (c := c) (v := ys) seed arg.fst.snd.snd items
    fun i j ↦ (hy i j).candidate
  exact best.mono fun i _ hb ↦ Panel.combine (h i) (covers i) (hy i) hb

theorem panelTransfer : PanelTransfer := by
  intro P k L M solver
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ D : Panel, (D.Valid k L ∧
      (∀ i j, |D.J.W i j| ≤ (M : ℤ)) ∧ D.Covers P M) ∧
      ∃ (I : Box D.J.n) (c : Fin D.J.n → ℤ),
      ¬ Runs a.1 a.2.1 a.2.2 (cost (D.input I c)) (D.input I c) (D.optimal I c) := by
    by_contra h
    exact bad ⟨a.1,a.2.1,a.2.2,fun D hd I c ↦ not_not.mp fun hf ↦ h ⟨D,hd,I,c,hf⟩⟩
  choose D h I c hn using failure
  obtain ⟨q,d,e,run⟩ := Panel.solve (D := D) solver (fun i ↦ (h i).1)
    (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2) I c
  exact hn (q,d,e) (run (q,d,e))

end GroupOptimization.GeneralDeltaIP.Gain
