import GeneralDeltaIP.Paper6.AssemblyCode
import GeneralDeltaIP.Paper1.Core

/-! # Strongly polynomial composition across arbitrary many components

Each group element is tried on each component. The assignment problem
uses a totally unimodular unit-column matrix, so Paper II's Theorem 1.1
applies. Only its resource analysis takes the maximum over all group
laws on at most g elements. The program receives just one group table. -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Finset Certificates
open TrimodularIP.Program

private theorem absorb {s C d t b : ℕ} (h : t ≤ C * (s+2)^d) (hb : C+d ≤ b) :
    t ≤ 1 * (s+2)^b := by
  rw [one_mul]
  refine h.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) hb))
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))

/-- Uniformity over bounded group orders, adapting `Pricing.rankOrderBounded`. -/
theorem tuBounded (g : ℕ) : ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data, J.L.m ≤ g →
    TotallyUnimodular J.sys.T → Solves q d e J.size J.input J.problem.Correct := by
  obtain ⟨q,d,e,_,_,prog⟩ := tuOptimization
  let law (m : ℕ) : Finite (AddCommGroup (Fin m)) := Finite.of_injective
    (fun H : AddCommGroup (Fin m) ↦ H.toAdd.add)
    (fun _ _ he ↦ AddCommGroup.ext he)
  let Family := Σ m : Fin (g+1), AddCommGroup (Fin m.val)
  choose C run using fun M : Family ↦ @prog (Fin M.1.val) M.2 _
  obtain ⟨b,hb⟩ := Finite.exists_le (fun M : Family ↦ C M + d M.1.val + e M.1.val)
  refine ⟨q,b,b,fun J hm h ↦ ?_⟩
  let M : Family := ⟨⟨J.L.m,Nat.lt_succ_of_le hm⟩,J.L.e.addCommGroup⟩
  have iso := @AddEquiv.symm _ _ J.L.e.add J.L.add.toAdd J.L.e.addEquiv
  have bd : C M + d J.L.m + e J.L.m ≤ b := hb M
  obtain ⟨t,y,exec,calls,time,bits,ok⟩ := run M J iso h
  exact ⟨t,y,exec,calls,absorb time (by omega),absorb bits (by omega),ok⟩

/-- Paper III's `tabulateAct` with universe-polymorphic instance indexing
so that the component family can carry a numbered group of arbitrary type. -/
private theorem tabulate {Ω : Type*} {E : Env Ω} {x : Ω → Value} {n : Ω → ℕ}
    {p : ∀ i, Fin (n i) → Value → Prop}
    (arg : Act E x) (count : Act E (fun i ↦ .idx (n i)))
    (body : ∀ D : Env (Steps n), Act D (fun i ↦ x i.1) →
      Act D (fun i ↦ .idx i.2.val) → Computes D (fun i ↦ p i.1 i.2)) :
    ∃ y : ∀ i, Fin (n i) → Value, Act E (fun i ↦ .vec (n i) (y i)) ∧
      ∀ i j, p i j (y i j) := by
  let src := fun i : Steps n ↦ Value.pair (E.src i.1) (.idx i.2.val)
  have hi : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    ((indexBound count).pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) := ⟨fun _ ↦ silent,fun i ↦ E.N i.1,src,fun i ↦ E.pre i.1,
    ((E.words.pull Sigma.fst).add hi).add (.const 1),(E.width.pull Sigma.fst).max (.const 0)⟩
  have h : Act D src := Act.arg _ rfl
  have hx : Act D (fun i ↦ x i.1) := by
    obtain ⟨_,first⟩ := h.fst
    obtain ⟨q,t,e,tt,wt⟩ := arg
    exact ⟨_,first.comp (q := q)
      ⟨fun i ↦ t i.1, fun i ↦ e i.1, tt.pull Sigma.fst, wt.pull Sigma.fst⟩⟩
  obtain ⟨y,⟨q,b⟩,ok⟩ := body D hx h.snd
  have hn := indexBound count
  obtain ⟨a,s,hs,st,sw⟩ := count
  obtain ⟨t,he,ht,hw⟩ := b
  have mt := (Small.sum (f := fun u i ↦ (t ⟨u,i⟩).time) ht hn).add
    ((hn.add (.const 1)).pow 2)
  have mw := Small.sup (f := fun u i ↦ (t ⟨u,i⟩).bits) hw
  exact ⟨fun i j ↦ y ⟨i,j⟩,⟨.tab a q,fun u ↦ (s u).join (.many fun i ↦ t ⟨u,i⟩),
    fun u ↦ .tab (hs u) fun i ↦ he ⟨u,i⟩,(st.add mt).add (.const 1),sw.max mw⟩,
    fun i j ↦ ok ⟨i,j⟩⟩

variable {D g : ℕ} {Ω : Type*} {E : Env Ω} {I : Ω → SumBox}

private theorem pieceWords {N : Ω → ℕ} (n : Time N (fun i ↦ (I i).N))
    (b : Time N (fun i ↦ (I i).b)) (ok : ∀ i, (I i).Promised D g) :
    Time N (fun i ↦ (Value.vec (I i).b (fun k ↦ ((I i).P k).input)).words) := by
  let J := fun i : Steps (fun i ↦ (I i).b) ↦ (I i.1).part i.2 (I i.1).L.r
  have hw := S1.Box.words (I := J) (N := fun i ↦ N i.1)
    (n.pull Sigma.fst) (fun i ↦ (ok i.1).2 i.2)
  obtain ⟨d,t⟩ := Time.bound hw
  refine (((b.mul ((Small.base.add (.const 2)).pow d)).add b).add (.const 1)).mono fun i ↦ ?_
  rw [Value.words]
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  have le (k : Fin (I i).b) : ((I i).P k).input.words ≤ (N i + 2)^d := by
    refine le_trans ?_ (t ⟨i,k⟩)
    simp only [Piece.input,J,part,S1.Box.input,Value.words]
    omega
  simpa using sum_le_sum (s := univ) (fun k _ ↦ le k)

theorem words {N : Ω → ℕ} (n : Time N (fun i ↦ (I i).N))
    (b : Time N (fun i ↦ (I i).b)) (ok : ∀ i, (I i).Promised D g) :
    Time N (fun i ↦ (I i).input.words) := by
  have m : Time N (fun i ↦ (I i).L.m) := (Small.const g).mono fun i ↦ (ok i).1
  have grp := ((((m.mul (((m.mul m).add m).add (.const 1))).add m).add (.const 1)).add
    (((((n.mul m).add n).add (.const 1)).add m).add (.const 1))).add (.const 1)
  have cost := (n.add n).add (.const 1)
  have ps := pieceWords n b ok
  refine (((grp.add cost).add ps).add (.const 10)).mono fun i ↦ ?_
  have h := labelWords (I i).L
  simp only [input,Value.words,Value.integerVector,Value.rats_words]
  omega

theorem localRuns (solve : S1.BoxSolverAt D g)
    (arg : Act E (fun i ↦ (I i).input)) (ok : ∀ i, (I i).Promised D g) :
    ∃ a : ∀ i, (I i).Replies, Act E (fun i ↦ transcript (I i) (a i)) ∧ ∀ i, (I i).Valid (a i) := by
  obtain ⟨p,d,e,exec⟩ := solve
  have queries := mapAct arg.fst arg fun _ v ↦ queryCode (I := I) v
  let P := fun i k y ↦ ∃ z, y = Value.ipAnswer z ∧ ((I i).request k).Correct z
  have all : ∃ y : ∀ i, Fin (I i).count → Value, Act E (fun i ↦ .vec (I i).count (y i)) ∧
      ∀ i k, P i k (y i k) := by
    refine tabulate (p := P) (arg.fst.pair queries) queries.len ?_
    intro F v j
    let J := fun i : Steps (fun i ↦ (I i).count) ↦ (I i.1).request i.2
    have inp : Act F (fun i ↦ (J i).input) :=
      mapAct v.fst (v.snd.pair j) fun _ x ↦ x.fst.get x.snd
    have dim : Time F.N (fun i ↦ (J i).N) :=
      indexBound inp.snd.snd.snd.snd.snd.snd.len
    exact subroutine inp dim fun i ↦ exec (J i) ((ok i.1).2 _)
  obtain ⟨y,code,ans⟩ := all
  choose a ha hv using ans
  refine ⟨a,actCongr code fun i ↦ congrArg (Value.vec (I i).count) (funext (ha i)),hv⟩

theorem execute (solve : S1.BoxSolverAt D g)
    (arg : Act E (fun i ↦ (I i).input)) (ok : ∀ i, (I i).Promised D g) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z := by
  obtain ⟨a,log,ha⟩ := localRuns solve arg ok
  have data := mapAct arg.fst (arg.pair log) fun _ v ↦
    assignmentCode (I := I) (a := a) v.fst v.snd
  have dim : Time E.N (fun i ↦ ((I i).assignment (a i)).size) :=
    ((indexBound arg.snd.snd.snd.len).add (indexBound log.len)).add
      (indexBound arg.snd.fst.fst.len)
  obtain ⟨p,d,e,exec⟩ := tuBounded g
  obtain ⟨y,out,ans⟩ := subroutine data dim fun i ↦
    exec _ (ok i).1 ((I i).assignmentTU (a i))
  choose z he hz using ans
  have code := mapAct arg.fst (arg.pair (log.pair (actCongr out he))) fun _ v ↦
    finishCode (I := I) (a := a) (q := z) v.fst v.snd.fst v.snd.snd
  exact ⟨_,code,fun i ↦ ⟨_,rfl,finishCorrect (ha i) (hz i)⟩⟩

theorem solveSum (solve : S1.BoxSolverAt D g) :
    ∃ (q : ICode) (d e : ℕ), ∀ J : SumBox, J.Promised D g →
      Solves q d e (J.N+J.b) J.input J.Correct := by
  let X := {J : SumBox // J.Promised D g}
  let K : X → SumBox := Subtype.val
  let N := fun i ↦ (K i).N + (K i).b
  let src := fun i ↦ (K i).input
  have n : Time N (fun i ↦ (K i).N) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have b : Time N (fun i ↦ (K i).b) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have w : Time N (fun i ↦ (src i).words) := words (I := K) n b fun i ↦ i.property
  let F := make N src w
  have arg : Act F src := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := execute (I := K) solve arg fun i ↦ i.property
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := w)
    (accept := fun i out ↦ ∃ z, out = .ipAnswer z ∧ (K i).Correct z) code ok
  exact ⟨q,d,e,fun J h ↦ r ⟨J,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox
