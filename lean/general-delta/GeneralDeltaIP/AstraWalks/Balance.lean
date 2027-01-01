import GeneralDeltaIP.AstraWalks.PickCode

/-! # A uniform polynomial machine for balancing by edge deletion -/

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

theorem iterate (p : SP E (fun i ↦ payload (P i))) :
    SP E (fun i ↦ stage ((P i).sweep (J i).n)) := by
  let S i t := stage ((P i).sweep t)
  have n := p.fst.fst
  have d := (n.idx_time.add n.idx_time).add (.const 1)
  have room : Storage E (fun i ↦ (J i).n) S (fun _ _ _ ↦ True) := by
    constructor
    · refine (((d.add d).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
      simp [S,stage,Value.words]
    exact (Small.const 0).mono fun i ↦ by simp [S,stage,Value.width]
  refine n.fold (s := S) ?_ room ?_
  · exact (n.empty.both n.empty).congr fun _ ↦ by simp [S,stage,sweep]
  intro D l j g
  refine (updateCode (J := fun i ↦ J i.1) (P := fun i ↦ P i.1) (v := fun i ↦ i.2) (s := fun i ↦ (P i.1).sweep i.2.val) (p.pull l) g j).congr fun i ↦ ?_
  unfold S
  rw [sweep_succ]

theorem xorBit {a b : Ω → Bool} (p : SP E (fun i ↦ .bit (a i)))
    (q : SP E (fun i ↦ .bit (b i))) : SP E (fun i ↦ .bit (a i ^^ b i)) := by
  exact ((p.and q.not).or (p.not.and q)).congr fun i ↦ by cases a i <;> cases b i <;> rfl

theorem output (h : SP E (fun i ↦ (J i).data)) (d : SP E (fun i ↦ stage (s i))) :
    SP E (fun i ↦ (J i).reply (s i).sign) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  case refine_2 =>
    exact d.snd.congr fun _ ↦ by unfold Value.mask Stage.sign; congr! 4
  refine h.snd.len.mask fun D l j ↦ ?_
  have e := (h.snd.pull l).get (i := fun i ↦ i.2) j
  have x := xorBit e.fst.snd ((d.snd.pull l).mem e.fst.fst)
  have y := xorBit e.snd.snd ((d.snd.pull l).mem e.snd.fst)
  have aux (a b : Bool) : (a ^^ b) = decide (a ≠ b) := by cases a <;> cases b <;> rfl
  refine ((xorBit x y).congr (y := fun i ↦ .bit (decide
    (recolor (s i.1).sign ((J i.1).graph i.2).tail ≠
    recolor (s i.1).sign ((J i.1).graph i.2).head))) ?_).iff fun i ↦ ?_
  · intro i
    rw [aux]
    unfold recolor Stage.sign
    congr! 8
  simp [unsatisfied]

theorem solve :
    ∃ P : ∀ J : Job, Price J.graph,
      Binary Job.src (fun J ↦ payload (J := J) (P J)) ∧
      ∀ J k (X : Finset (Fin J.m)), X.card ≤ k → (∃ η, Direct J.graph η (univ \ X)) →
      (P J).weight univ ≤ 8*k*(P J).p := by
  have arg : Binary Job.src Job.src := Binary.arg _ _
  have seed : Binary Job.src (fun _ ↦ Seed.seed true) := arg.fst
  have data : Binary Job.src Job.data := arg.snd
  obtain ⟨Z,c,prog⟩ := NumberLP.solve rows cols (fun J ↦ model J.graph) 3
    (invoke (J := id) seed data) (fun J ↦ small J.graph) (fun J ↦ ok J.graph)
  refine ⟨fun J ↦ prices (c J),Binary.map seed (data.pair prog.fst)
    (fun _ d ↦ load (J := id) c d.fst d.snd),?_⟩
  rintro J k X le ⟨η,g⟩
  apply costs (c J) X le η
  convert g using 2
  congr! 2

end Code

open TrimodularIP.Margin

theorem polynomialBalance : PolynomialBalance := by
  obtain ⟨P,prog,limit⟩ := Code.solve
  let σ (J : Job) := ((P J).sweep J.n).sign
  refine ⟨σ,?_,fun J ↦ ⟨?_,fun k X le h ↦ (P J).result k (limit J k X le h)⟩⟩
  · have arg : Binary Job.src Job.src := Binary.arg _ _
    apply bitData_iff.mpr
    exact Binary.map arg.fst prog fun E d ↦
      Code.output (J := id) (s := fun J ↦ (P J).sweep J.n) d.fst (Code.iterate d)
  intro i m
  exact Classical.byContradiction fun ne ↦ (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,ne⟩)

end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
