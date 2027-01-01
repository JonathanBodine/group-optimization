import GeneralDeltaIP.Paper1.Blocks

/-! # Parallel slicing and least pricing from normalized equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Source
open Gain.Comparison

variable {Ω : Type} {n : Ω → ℕ} {src : Ω → Value} {D g C K R Z B : ℕ}
    {S : ∀ i, Source (n i)} {E : Gain.Encoding}

def dummy (n : ℕ) : Gain.Box n := ⟨0,1,fun _ ↦ ⟨le_rfl,zero_le_one,le_rfl⟩⟩

def comparison {n : ℕ} (S : Source n) (A : Gain.Block n) : Gain.Comparison :=
  ⟨n,S.p,A.h,S.L,S.H,S.b,A.T⟩

def entry (K R : ℕ) := max (maxEntry K) (maxEntry (capJoint K R))

theorem arrange (alg : Available D K R Z E) (cert : Certified E K R B)
    (v : ∀ i, (S i).Valid D g C) (arg : Binary src fun i ↦ (S i).input) :
    ∃ A : ∀ i, Layout (n i), (Binary src fun i ↦ (A i).input) ∧
      ∀ i, Layout.Good (S i) (A i) K R (entry K R) Z B := by
  obtain ⟨A,code,ok⟩ := alg.run v arg
  let F := fun i ↦ comparison (S i) (A i)
  let z := fun i ↦ (A i).extra
  let J := fun i ↦ dummy (n i)
  let c := fun i ↦ (S i).c
  have cl (i) : (F i).Close E K g R (z i) :=
    ⟨(v i).full,(v i).cap.trans alg.le,(v i).order,(ok i).1.full,(ok i).1.cap,
      (ok i).2,(ok i).1.display⟩
  have xx : Binary src (fun i ↦ (J i).input) := by
    refine Binary.map arg.fst arg.snd.snd.snd.fst fun H u ↦ ?_
    refine (zeroProgram u.len).both (u.len.vector fun A _ _ ↦ ?_)
    exact (Run.oneQ A).congr fun _ ↦ by simp [J,dummy]
  have a : Binary src (fun i ↦ (F i).encoded (z i) (J i) (c i)) :=
    (arg.fst.pair (arg.snd.fst.pair (code.fst.pair (arg.snd.snd.fst.pair
      (xx.pair arg.snd.snd.snd.snd.fst))))).pair code.snd
  obtain ⟨j,r,P,W,t,h⟩ := buildDisplay (F := F) (I := J) (c := c) cert cl a
  let L : ∀ i, Layout (n i) := fun i ↦ ⟨(A i).h,j i,r i,(A i).T,P i,W i,z i⟩
  refine ⟨L,code.pair (t.snd.snd.snd.pair t.fst.fst.snd.fst.fst),fun i ↦ ?_⟩
  have a := (h i).1
  have s := (h i).2.2 0 0 (by intro j; simp; positivity)
  refine ⟨⟨a.few,?_,a.full,a.same⟩,s.rank,?_,(ok i).1.full,Cap.rho_le_iff.mp (ok i).1.cap,
    s.split,(ok i).2,alg.signed _ _ _ (ok i).1.display⟩
  · exact fun j k ↦ (a.entry j k).trans (Int.ofNat_le.mpr (le_max_left _ _))
  exact fun j k ↦ ((h i).2.1 j k).trans (Int.ofNat_le.mpr (le_max_right _ _))

def Program (D R L Z : ℕ) : Prop :=
  ∀ g C, 0 < g → ∃ (M : ℕ) (q : ICode) (d e : ℕ),
    ∀ n (S : Source n), S.Valid D g C →
      Runs q d e (Gain.cost S.input) S.input (S.report R L Z M)

theorem program (D : ℕ) (hD : 0 < D) : ∃ R L Z, Program D R L Z := by
  obtain ⟨K,R,Z,E,alg⟩ := available D hD
  have hK := hD.trans_le alg.le
  obtain ⟨B,hB,cert⟩ := certified (P := fun n X ↦ ∃ z, E n X z) hK
    (fun _ _ z h ↦ ⟨z,h⟩) alg.split R
  refine ⟨R,entry K R,Z,?_⟩
  intro g C hg
  refine ⟨Slice.ceiling R g B,?_⟩
  by_contra bad
  let T := ICode × ℕ × ℕ
  have fail (t : T) : ∃ (n : ℕ) (S : Source n), S.Valid D g C ∧
      ¬ Runs t.1 t.2.1 t.2.2 (Gain.cost S.input) S.input (S.report R (entry K R) Z (Slice.ceiling R g B)) := by
    by_contra no
    exact bad ⟨t.1,t.2.1,t.2.2,fun n S h ↦ not_not.mp fun e ↦ no ⟨n,S,h,e⟩⟩
  choose n S hv hn using fail
  let src := fun i ↦ (S i).input
  have arg : Binary src src := Act.arg _ rfl
  obtain ⟨A,code,h⟩ := arrange alg cert hv arg
  obtain ⟨q,d,e,run⟩ := Layout.enumerate h hK hg hB hv arg code
  exact hn (q,d,e) (run (q,d,e))

end Source

end GroupOptimization.GeneralDeltaIP.Paper.S1
