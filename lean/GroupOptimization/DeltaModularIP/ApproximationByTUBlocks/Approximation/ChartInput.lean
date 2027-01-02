import GroupOptimization.DeltaModularIP.ApproximationByTUBlocks.Approximation.Instance
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SigningNestedTULifts
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TreeWithTUBranches

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open GroupConstrainedIP.Certificates TrimodularIP.Program Approx
open scoped Classical
open Shared

section

variable {Ω : Type} {E : Env Ω} {n r s : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    {L U : ∀ i, RationalSpace (Fin (n i))}

/-- On a rational presentation of a minor of the TU comparison, obtain a
TU chart first. Only the original lift needs an unrestricted integral basis. -/
private theorem approximationByTUBlocks_aux_chartInput {P : Ω → Value → Prop}
    (seed : Act E (fun _ ↦ Seed.seed true)) (data : Act E (fun i ↦ OddPivot.input (B i)))
    (cmp : Act E (fun i ↦ OddPivot.input (A i)))
    (repr : ∀ i, IntegralBasis (A i)ᵀ (U i)) (unit : ∀ i, μ (U i) = 1)
    (body : ∀ T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ,
      (∀ i, TU (T i)) → (∀ i, row₂ (T i) = bin (U i)) →
      ∀ F : Env Ω, F.pre = E.pre → Act F (fun i ↦ start (comparisonInput (B i)ᵀ (T i))) →
      Time F.N (fun i ↦ r i + n i) → Time F.N (fun i ↦ s i + n i) →
      ProgramBounds.ComputesProgram F P) :
    ProgramBounds.ComputesProgram E P := by
  obtain ⟨p,a,b,charts⟩ := smallChartsAtFixedMu 1 le_rfl
  have dim := approximationByTUBlocks_aux_rowsTime (A := A) cmp
  have size := approximationByTUBlocks_aux_rowsTime (A := B) data
  have call : ProgramBounds.ComputesProgram E (fun i ↦ SmallCharts 1 (U i) (r i)) := by
    apply ProgramBounds.call (q := p) (d := a) (e := b) (x := fun i ↦
      OddPivot.input (A i)) (seed.pair cmp) dim
    intro i
    have eq : row (A i) = U i := (repr i).2
    rw [← eq]
    exact charts _ (repr i).1 ((congrArg μ eq).trans (unit i)).le
  refine ProgramBounds.recover (seed.pair data) call fun z ok F hf hp input reply ↦ ?_
  choose I C good _ _ _ _ eq using ok
  choose T tu ht using fun i ↦ Saturation.integral_of_rational_tu
    ((spacesWithMuOne.1 (U i)).2.1.mp (unit i) _ _ (good i))
  have red (i) : row₂ (T i) = bin (U i) := by
    have span : row (T i) = U i := by
      change Submodule.span ℚ (Set.range ((T i).map (Int.castRingHom ℚ)).row) = _
      rw [ht]
      exact (good i).1.2
    rw [← span]
    exact (Binary.tu_lift (tu i)).2.symm
  have mat : Act F (fun i ↦ .integerMatrix (T i)) :=
    actCongr (actCongr reply eq).snd fun i ↦ congrArg Value.mat (ht i).symm
  have tr : Act F (fun i ↦ .integerMatrix (B i)ᵀ) := by
    refine mapAct input.fst input.snd fun G x ↦ ?_
    have m : SP G (fun i ↦ .mat (overQ (B i))) := x.snd
    exact m.transposed x.fst
  rw [← hf] at dim size
  exact body T tu red F hp (input.fst.pair (tr.pair mat)) dim size

private theorem approximationByTUBlocks_aux_compare
    (seed : Act E (fun _ ↦ Seed.seed true)) (data : Act E (fun i ↦ OddPivot.input (B i)))
    (cmp : Act E (fun i ↦ OddPivot.input (A i)))
    (basis : ∀ i, IntegralBasis (B i)ᵀ (L i)) (repr : ∀ i, IntegralBasis (A i)ᵀ (U i))
    (unit : ∀ i, μ (U i) = 1) :
    ProgramBounds.ComputesProgram E (fun i y ↦ y = .bit (decide (Exact (L i) (bin (U i))))) := by
  refine approximationByTUBlocks_aux_chartInput (B := B) (A := A) seed data cmp repr unit
    fun T tu red F _ input dim size ↦ ?_
  obtain ⟨test,d,e,run⟩ := spacesWithMuOne.2
  refine ProgramBounds.call (q := test) (d := d) (e := e)
    (x := fun i ↦ comparisonInput (B i)ᵀ (T i)) input
    ((size.add dim).mono (x := fun i ↦ n i + s i + r i) fun _ ↦ by omega) fun i ↦ ?_
  rw [← red i]
  exact run _ _ _ (basis i) (tu i)

end

section

variable {Ω : Type} {E : Env Ω} {n r s v : Ω → ℕ}
    {L : ∀ i, RationalSpace (Fin (n i))}
    {Φ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ}
    {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {S : ∀ i, ComparisonTree (n i) (v i)}

private theorem approximationByTUBlocks_aux_optionTest (p : Bool)
    {X : ∀ i, Set (Fin (n i))}
    (input : Act E (fun i ↦ start (comparisonInput (Φ i) (T i))))
    (mask : Act E (fun i ↦ .vec (n i) fun x ↦ .bit (decide (x ∈ X i))))
    (basis : ∀ i, IntegralBasis (Φ i) (L i)) (tu : ∀ i, TU (T i)) :
    ProgramBounds.ComputesProgram E (fun i y ↦
      y = .bit (decide (Exact (optionAt (L i) (X i) p) (optionAt (row₂ (T i)) (X i) p)))) := by
  let A := fun i ↦ (X i).toFinset
  have data : Act E (fun i ↦ .mask (A i)) := by
    refine actCongr mask fun i ↦ ?_
    simp [Value.mask,A]
  have tr := approximationByTUBlocks_aux_transpose input basis
  obtain ⟨_,B,code,h⟩ := approximationByTUBlocks_aux_minor (A := fun i ↦ (Φ i)ᵀ)
    (X := A) p tr.fst tr.snd data
  obtain ⟨_,C,cmp,u⟩ := approximationByTUBlocks_aux_minor (A := T)
    (X := A) p tr.fst (input.snd.fst.len.pair input.snd.snd) data
  obtain ⟨q,t,y,exec,silent,time,bits,eq⟩ :=
    approximationByTUBlocks_aux_compare (A := C) (B := B)
      (L := fun i ↦ DisplayTree.segment (row (Φ i)ᵀ) (A i) p)
      (U := fun i ↦ DisplayTree.segment (row (T i)) (A i) p)
      tr.fst code cmp h u (fun i ↦ (approximationByTUBlocks_aux_segmentTU (tu i) (A i) p).1)
  refine ⟨q,t,y,exec,silent,time,bits,fun i ↦ (eq i).trans (congrArg Value.bit ?_)⟩
  have pres : row (Φ i)ᵀ = L i := (basis i).2
  rw [decide_eq_decide,pres,(approximationByTUBlocks_aux_segmentTU (tu i) (A i) p).2,
    approximationByTUBlocks_aux_numbered]
  have ex (U V : Set (Fin (n i))) (f : Fintype U) (g : Fintype V) (eq : U = V) :
      @Exact _ f (optionAt (L i) U p) (optionAt (row₂ (T i)) U p) ↔
        @Exact _ g (optionAt (L i) V p) (optionAt (row₂ (T i)) V p) := by
    subst V
    rw [Subsingleton.elim f g]
  exact ex _ _ _ _ (Set.coe_toFinset _)

private def approximationByTUBlocks_aux_flags {n v : ℕ} (L : RationalSpace (Fin n))
    (V : BinarySpace (Fin n)) (S : ComparisonTree n v) : Value :=
  .vec v fun a ↦ .vec v fun b ↦
    .pair (.bit (decide (Exact (proj L (S.side a b)) (proj V (S.side a b)))))
      (.bit (decide (Exact (sect L (S.side a b)) (sect V (S.side a b)))))

private theorem approximationByTUBlocks_aux_tests
    (input : Act E (fun i ↦ start (comparisonInput (Φ i) (T i))))
    (tree : Act E (fun i ↦ (S i).output))
    (basis : ∀ i, IntegralBasis (Φ i) (L i)) (tu : ∀ i, TU (T i)) :
    ProgramBounds.ComputesProgram E (fun i y ↦
      y = approximationByTUBlocks_aux_flags (L i) (row₂ (T i)) (S i)) := by
  refine approximationByTUBlocks_aux_tab tree.fst.len (input.pair tree) fun F _ arg a ↦ ?_
  refine approximationByTUBlocks_aux_tab arg.snd.fst.len (arg.pair a) fun G _ src b ↦ ?_
  let Z := Steps (fun i : Steps v ↦ v i.1)
  let X := fun i : Z ↦ (S i.1.1).side i.1.2 i.2
  have mask : Act G (fun i ↦ .vec (n i.1.1) fun e ↦ .bit (decide (e ∈ X i))) := by
    refine mapAct src.fst.fst.fst ((src.fst.snd.pair src.snd).pair b) fun _ d ↦ ?_
    exact approximationByTUBlocks_aux_sideCode (S := fun i : Z ↦ S i.1.1)
      (a := fun i ↦ i.1.2) (b := fun i ↦ i.2) d.fst.fst d.fst.snd d.snd
  have check (p) := approximationByTUBlocks_aux_optionTest
    (Φ := fun i : Z ↦ Φ i.1.1) (T := fun i ↦ T i.1.1) (L := fun i ↦ L i.1.1)
    p (X := X) src.fst.fst mask (fun i ↦ basis i.1.1) (fun i ↦ tu i.1.1)
  obtain ⟨q,t,y,ex,zero,time,bits,eq⟩ := check false
  obtain ⟨q',t',y',ex',zero',time',bits',eq'⟩ := check true
  have w := time.mono (x := fun i ↦ (y i).words) fun i ↦
    (ProgramBounds.execSize (ex i)).2.2.1
  have w' := time'.mono (x := fun i ↦ (y' i).words) fun i ↦
    (ProgramBounds.execSize (ex' i)).2.2.1
  have u := bits.mono (x := fun i ↦ (y i).width) fun i ↦
    (ProgramBounds.execSize (ex i)).2.2.2
  have u' := bits'.mono (x := fun i ↦ (y' i).width) fun i ↦
    (ProgramBounds.execSize (ex' i)).2.2.2
  exact ⟨.pair q q',fun i ↦ .pair (t i) (t' i) (y i) (y' i),fun i ↦ .pair (y i) (y' i),
    fun i ↦ .pair (ex i) (ex' i),fun i ↦ by simp [Cost.pair,Cost.join,zero,zero'],
    ((time.add time').add (.const 1)).add
      (((((Small.const 1).add w).add w').add ((w.add w').add (.const 1))).pow 2),
    (bits.max bits').max (u.max u'),fun i ↦ congrArg₂ Value.pair (eq i) (eq' i)⟩

end

section

variable {n v : ℕ} (S : ComparisonTree n v)
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))

private def approximationByTUBlocks_aux_double (u w : Fin v) : Prop :=
  S.graph.Adj u w ∧ Bad L V (S.side u w) ∧ Bad L V (S.side w u)

private theorem approximationByTUBlocks_aux_reverse {u w : Fin v} (edge : S.graph.Adj u w) :
    Bad L V (S.side w u) ↔ Bad L V (S.side u w)ᶜ := by
  have swap (Y Z : Set (Fin n)) (a : Fintype Y) (b : Fintype Z) (eq : Y = Z) :
      @Bad _ L V Y a ↔ @Bad _ L V Z b := by
    subst Z
    rw [Subsingleton.elim a b]
  exact swap _ _ _ _ (approximationByTUBlocks_aux_compl S edge)

private theorem approximationByTUBlocks_aux_findSink
    (h : ¬ ∃ u w, approximationByTUBlocks_aux_double S L V u w) :
    ∃ c, ∀ u, S.graph.Adj c u → ¬ Bad L V (S.side u c) := by
  rcases approximationByTUBlocks_aux_fork S L V with ⟨u,w,edge,i,j,t⟩ | ready
  · exact (h ⟨u,w,edge,t.1,(approximationByTUBlocks_aux_reverse S L V edge).mpr t.2.1⟩).elim
  exact ready

end

section

variable {Ω : Type} {E : Env Ω} {n v : Ω → ℕ}
    {S : ∀ i, ComparisonTree (n i) (v i)}
    {L : ∀ i, RationalSpace (Fin (n i))} {V : ∀ i, BinarySpace (Fin (n i))}
    {u w : ∀ i, Fin (v i)}

private theorem approximationByTUBlocks_aux_badCode
    (flags : SP E (fun i ↦ approximationByTUBlocks_aux_flags (L i) (V i) (S i)))
    (a : SP E (fun i ↦ .idx (u i).val)) (b : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .bit (decide (Bad (L i) (V i) ((S i).side (u i) (w i))))) := by
  have data := (flags.get (i := u) a).get (i := w) b
  exact (data.fst.neg.disj data.snd.neg).iff fun i ↦ by
    simp [Bad,Bool.exists_bool,optionAt]

private theorem approximationByTUBlocks_aux_doubleCode
    (tree : SP E (fun i ↦ (S i).output))
    (flags : SP E (fun i ↦ approximationByTUBlocks_aux_flags (L i) (V i) (S i)))
    (a : SP E (fun i ↦ .idx (u i).val)) (b : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .bit (decide (approximationByTUBlocks_aux_double (S i) (L i) (V i)
      (u i) (w i)))) := by
  have edge := (tree.fst.get (i := u) a).get (i := w) b
  exact (edge.conj ((approximationByTUBlocks_aux_badCode flags a b).conj
    (approximationByTUBlocks_aux_badCode flags b a))).iff fun _ ↦ Iff.rfl

private theorem approximationByTUBlocks_aux_partner
    (tree : SP E (fun i ↦ (S i).output))
    (flags : SP E (fun i ↦ approximationByTUBlocks_aux_flags (L i) (V i) (S i)))
    (a : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (∃ w,
      approximationByTUBlocks_aux_double (S i) (L i) (V i) (u i) w))) := by
  refine tree.fst.len.any fun _ f b ↦ ?_
  exact approximationByTUBlocks_aux_doubleCode (S := fun i : Steps v ↦ S i.1)
    (L := fun i ↦ L i.1) (V := fun i ↦ V i.1) (u := fun i ↦ u i.1) (w := fun i ↦ i.2)
    (tree.pull f) (flags.pull f) (a.pull f) b

private theorem approximationByTUBlocks_aux_sinkCode
    (tree : SP E (fun i ↦ (S i).output))
    (flags : SP E (fun i ↦ approximationByTUBlocks_aux_flags (L i) (V i) (S i)))
    (a : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (∀ w, (S i).graph.Adj (u i) w →
      ¬ Bad (L i) (V i) ((S i).side w (u i))))) := by
  refine tree.fst.len.all fun _ g b ↦ ?_
  have edge := ((tree.fst.get (i := u) a).pull g).get (i := fun i ↦ i.2) b
  exact edge.imp (approximationByTUBlocks_aux_badCode
    (S := fun i : Steps v ↦ S i.1) (L := fun i ↦ L i.1) (V := fun i ↦ V i.1)
    (u := fun i ↦ i.2) (w := fun i ↦ u i.1) (flags.pull g) b (a.pull g)).neg

private theorem approximationByTUBlocks_aux_selectSink
    (tree : SP E (fun i ↦ (S i).output))
    (flags : SP E (fun i ↦ approximationByTUBlocks_aux_flags (L i) (V i) (S i)))
    (ex : ∀ i, ∃ c, ∀ u, (S i).graph.Adj c u →
      ¬ Bad (L i) (V i) ((S i).side u c)) :
    SP E (fun i ↦ .idx (pick (ex i)).val) := by
  refine tree.fst.len.selectIndex ex fun _ f a ↦ ?_
  exact approximationByTUBlocks_aux_sinkCode (S := fun i : Steps v ↦ S i.1)
    (L := fun i ↦ L i.1) (V := fun i ↦ V i.1) (u := fun i ↦ i.2)
    (tree.pull f) (flags.pull f) a

private theorem approximationByTUBlocks_aux_selectEdge
    (seed : Act E (fun _ ↦ Seed.seed true)) (tree : Act E (fun i ↦ (S i).output))
    (flags : Act E (fun i ↦ approximationByTUBlocks_aux_flags (L i) (V i) (S i)))
    (ex : ∀ i, ∃ u w, approximationByTUBlocks_aux_double (S i) (L i) (V i) u w) :
    ∃ (a b : ∀ i, Fin (v i)), Act E (fun i ↦ .pair (.idx (a i).val) (.idx (b i).val)) ∧
      ∀ i, approximationByTUBlocks_aux_double (S i) (L i) (V i) (a i) (b i) := by
  let a := fun i ↦ pick (ex i)
  let exist := fun i ↦ pick_spec (ex i)
  let b := fun i ↦ pick (exist i)
  refine ⟨a,b,?_,fun i ↦ pick_spec (exist i)⟩
  refine mapAct seed (tree.pair flags) fun F data ↦ ?_
  have first : SP F (fun i ↦ .idx (a i).val) := by
    refine data.fst.fst.len.selectIndex ex fun _ f x ↦ ?_
    exact approximationByTUBlocks_aux_partner (S := fun i : Steps v ↦ S i.1)
      (L := fun i ↦ L i.1) (V := fun i ↦ V i.1) (u := fun i ↦ i.2)
      (data.fst.pull f) (data.snd.pull f) x
  refine first.both (Q := fun _ _ ↦ True) (data.fst.fst.len.selectIndex exist fun _ f y ↦ ?_)
  exact approximationByTUBlocks_aux_doubleCode (S := fun i : Steps v ↦ S i.1)
    (L := fun i ↦ L i.1) (V := fun i ↦ V i.1) (u := fun i ↦ a i.1) (w := fun i ↦ i.2)
    (data.fst.pull f) (data.snd.pull f) (first.pull f) y

end

private theorem approximationByTUBlocks_aux_pickOptions {n : ℕ}
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) (X : Set (Fin n))
    (l : Bad L V X) (r : Bad L V Xᶜ) :
    let lp := Exact (proj L X) (proj V X)
    let ls := Exact (sect L X) (sect V X)
    let rp := Exact (proj L Xᶜ) (proj V Xᶜ)
    let rs := Exact (sect L Xᶜ) (sect V Xᶜ)
    SplitChoice L V X (decide (¬lp ∧ (ls ∨ rs))) (decide (¬rp ∧ (rs ∨ ¬lp))) := by
  intro lp ls rp rs
  have hl : ¬lp ∨ ¬ls := by
    obtain ⟨i,hi⟩ := l
    cases i
    · exact .inl hi
    · exact .inr hi
  have hr : ¬rp ∨ ¬rs := by
    obtain ⟨i,hi⟩ := r
    cases i
    · exact .inl hi
    · exact .inr hi
  refine ⟨l,r,?_⟩
  by_cases a : lp <;> by_cases b : ls <;> by_cases c : rp <;> by_cases d : rs <;>
    simp_all [lp,ls,rp,rs,optionAt,Bool.forall_bool]

private theorem approximationByTUBlocks_aux_splitInfo {Ω : Type} {E : Env Ω} {n v : Ω → ℕ}
    {S : ∀ i, ComparisonTree (n i) (v i)}
    {L : ∀ i, RationalSpace (Fin (n i))} {V : ∀ i, BinarySpace (Fin (n i))}
    (seed : Act E (fun _ ↦ Seed.seed true)) (tree : Act E (fun i ↦ (S i).output))
    (flags : Act E (fun i ↦ approximationByTUBlocks_aux_flags (L i) (V i) (S i)))
    (ex : ∀ i, ∃ u w, approximationByTUBlocks_aux_double (S i) (L i) (V i) u w)
    (order : ∀ i u w, (S i).graph.Adj u w → conn (V i) ((S i).side u w) ≤ 2) :
    ∃ (X : ∀ i, Set (Fin (n i))) (a b : Ω → Bool),
      Act E (fun i ↦ .vec (n i) fun e ↦ .bit (decide (e ∈ X i))) ∧
      Act E (fun i ↦ .bit (a i)) ∧ Act E (fun i ↦ .bit (b i)) ∧
      ∀ i, conn (V i) (X i) ≤ 2 ∧ SplitChoice (L i) (V i) (X i) (a i) (b i) := by
  obtain ⟨u,w,pair,h⟩ := approximationByTUBlocks_aux_selectEdge
    (S := S) (L := L) (V := V) seed tree flags ex
  let X := fun i ↦ (S i).side (u i) (w i)
  let lp := fun i ↦ Exact (proj (L i) (X i)) (proj (V i) (X i))
  let ls := fun i ↦ Exact (sect (L i) (X i)) (sect (V i) (X i))
  let rp := fun i ↦ Exact (proj (L i) (X i)ᶜ) (proj (V i) (X i)ᶜ)
  let rs := fun i ↦ Exact (sect (L i) (X i)ᶜ) (sect (V i) (X i)ᶜ)
  have read : Act E (fun i ↦ .pair (.pair (.bit (decide (lp i))) (.bit (decide (ls i))))
        (.pair (.bit (decide (rp i))) (.bit (decide (rs i))))) := by
    refine mapAct seed (flags.pair pair) fun _ d ↦ ?_
    have left := (d.fst.get (i := u) d.snd.fst).get (i := w) d.snd.snd
    have right := (d.fst.get (i := w) d.snd.snd).get (i := u) d.snd.fst
    refine left.both (Q := fun _ _ ↦ True) (right.congr fun i ↦ ?_)
    have eq := approximationByTUBlocks_aux_compl (S i) (h i).1
    have swap (Y Z : Set (Fin (n i))) (a : Fintype Y) (b : Fintype Z) (p : Bool)
        (e : Y = Z) :
        @Exact _ a (optionAt (L i) Y p) (optionAt (V i) Y p) ↔
        @Exact _ b (optionAt (L i) Z p) (optionAt (V i) Z p) := by
      subst Z
      rw [Subsingleton.elim a b]
    exact congrArg₂ Value.pair (congrArg Value.bit (decide_eq_decide.mpr (swap _ _ _ _ false eq)))
      (congrArg Value.bit (decide_eq_decide.mpr (swap _ _ _ _ true eq)))
  refine ⟨X,fun i ↦ decide (¬lp i ∧ (ls i ∨ rs i)),fun i ↦ decide (¬rp i ∧ (rs i ∨ ¬lp i)),
    ?_,?_,?_,fun i ↦ ⟨order i _ _ (h i).1,approximationByTUBlocks_aux_pickOptions
      (L i) (V i) (X i) (h i).2.1
      ((approximationByTUBlocks_aux_reverse (S i) _ _ (h i).1).mp (h i).2.2)⟩⟩
  · exact mapAct seed (tree.pair pair) fun _ x ↦ approximationByTUBlocks_aux_sideCode
      (S := S) (a := u) (b := w) x.fst x.snd.fst x.snd.snd
  · exact mapAct seed read fun _ d ↦ d.fst.fst.neg.conj (d.fst.snd.disj d.snd.snd)
  · exact mapAct seed read fun _ d ↦ d.snd.fst.neg.conj (d.snd.snd.disj d.fst.fst.neg)

section

variable {p q n c₀ : ℕ}

private def approximationByTUBlocks_aux_entries (F : EdgeSum p) (g : Fin p → Fin n)
    (i : Fin F.count) : Value :=
  .pair (.vec (F.size i) fun j ↦ .idx (g (F.coord ⟨i,j⟩)).val)
    (.pair (.bit (F.useKernel i)) (F.system i).input)

private def approximationByTUBlocks_aux_report {n N : ℕ} (c₀ : ℕ)
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) (g : Fin n → Fin N) (ys : List Value) : Prop :=
  ∃ (R : RationalSpace (Fin n)) (F : EdgeSum n) (b : Fin F.count → ℕ) (m : ℕ),
    approximationByTUBlocks_aux_tree c₀ L V R (∑ i, b i) m ∧ F.Presents R ∧
    (∀ i, (F.system i).linkGraph.PackingAtMost (b i)) ∧
      ys = List.ofFn (approximationByTUBlocks_aux_entries F g)

private theorem approximationByTUBlocks_aux_vecList {n : ℕ} (f : Fin n → Value) :
    Value.list id (List.ofFn f) = Value.vec n f := by
  refine Value.vec_eq List.length_ofFn fun i j eq ↦ ?_
  simp [eq]

private theorem approximationByTUBlocks_aux_reportId {L : RationalSpace (Fin n)}
    {V : BinarySpace (Fin n)} {ys : List Value}
    (h : approximationByTUBlocks_aux_report c₀ L V id ys) :
    approximationByTUBlocks_aux_output c₀ L V (.list id ys) := by
  obtain ⟨R,F,b,m,t,p,u,rfl⟩ := h
  exact ⟨R,F,b,m,t,p,u,approximationByTUBlocks_aux_vecList _⟩

/-- Enumerate an arbitrary finite family of factors in a prescribed order. -/
private theorem approximationByTUBlocks_aux_enumerate {N : ℕ} (g : Fin n → Fin N) {J : Type} [Fintype J] {m : ℕ}
    {L R : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    (c : Fin p ≃ J) (s : J → ℕ) (hs : ∀ i, 0 < s i)
    (coord : (Σ i, Fin (s i)) ≃ Fin n) (sys : ∀ i, TUBlocks (s i)) (u : J → Bool)
    (b : J → ℕ) (tree : approximationByTUBlocks_aux_tree c₀ L V R (∑ i, b i) m)
    (form : ∀ i, (sys i).EdgeForm)
    (mem : ∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (coord ⟨i,j⟩)) ∈ (sys i).space (u i))
    (pack : ∀ i, (sys i).linkGraph.PackingAtMost (b i)) :
    approximationByTUBlocks_aux_report c₀ L V g (List.ofFn fun i ↦
      .pair (.vec (s (c i)) fun j ↦ .idx (g (coord ⟨c i,j⟩)).val)
        (.pair (.bit (u (c i))) (sys (c i)).input)) := by
  let F : EdgeSum n := ⟨p, s ∘ c, fun i ↦ hs (c i),
    (Equiv.sigmaCongr c (fun i ↦ Equiv.refl (Fin (s (c i))))).trans coord,
    fun i ↦ sys (c i), u ∘ c⟩
  refine ⟨R,F,b ∘ c,m,?_,⟨fun i ↦ form (c i),?_⟩,fun i ↦ pack (c i),rfl⟩
  · change approximationByTUBlocks_aux_tree c₀ L V R (∑ i, b (c i)) m
    rwa [Equiv.sum_comp c b]
  · intro x
    rw [mem]
    exact c.surjective.forall

private theorem approximationByTUBlocks_aux_restrict {X : Set (Fin n)}
    (e : Fin p ≃ X) (R : RationalSpace (Fin p)) (x : Fin n → ℚ) :
    (fun j : X ↦ x j) ∈ Replication.copies R e.symm ↔ (fun i ↦ x (e i)) ∈ R := by
  rw [Replication.mem_copies]
  constructor
  · rintro ⟨y,h,eq⟩
    have key : (fun i ↦ x (e i)) = y := by
      funext i
      simpa using (congrFun eq (e i)).symm
    rwa [key]
  · intro h
    exact ⟨_,h,funext fun j ↦ by simp⟩

/-- The physical labels in each child are read through its inclusion into
the parent. Concatenation preserves the order within each child. -/
private theorem approximationByTUBlocks_aux_join {N : ℕ} (g : Fin n → Fin N) {X : Set (Fin n)}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)} {a b : Bool}
    (reg : Regular V) (nz : L ≠ ⊥) (bad : ¬ Exact L V)
    (order : conn V X ≤ 2) (choice : SplitChoice L V X a b)
    (e : Fin p ≃ X) (f : Fin q ≃ ↥Xᶜ)
    {U : RationalSpace (Fin p)} {W : RationalSpace (Fin q)}
    (F : EdgeSum p) (G : EdgeSum q) (r : Fin F.count → ℕ) (s : Fin G.count → ℕ)
    {m t : ℕ}
    (left : approximationByTUBlocks_aux_tree c₀ (Replication.copies (optionAt L X a) e)
      (Replication.copies (optionAt V X a) e) U (∑ i, r i) m)
    (right : approximationByTUBlocks_aux_tree c₀ (Replication.copies (optionAt L Xᶜ b) f)
      (Replication.copies (optionAt V Xᶜ b) f) W (∑ i, s i) t)
    (fp : F.Presents U) (gp : G.Presents W)
    (fr : ∀ i, (F.system i).linkGraph.PackingAtMost (r i))
    (gs : ∀ i, (G.system i).linkGraph.PackingAtMost (s i)) :
    approximationByTUBlocks_aux_report c₀ L V g (List.ofFn
      (Fin.append (approximationByTUBlocks_aux_entries F (fun i ↦ g (e i).val))
        (approximationByTUBlocks_aux_entries G (fun i ↦ g (f i).val)))) := by
  let R := cutSum X (Replication.copies U e.symm) (Replication.copies W f.symm)
  let size := Sum.elim F.size G.size
  let sys : ∀ i, TUBlocks (size i) := Sum.rec F.system G.system
  let use := Sum.elim F.useKernel G.useKernel
  let cost := Sum.elim r s
  let coord : (Σ i, Fin (size i)) ≃ Fin n :=
    (Equiv.sumSigmaDistrib (fun i ↦ Fin (size i))).trans
      ((Equiv.sumCongr (F.coord.trans e) (G.coord.trans f)).trans (Equiv.Set.sumCompl X))
  have tree : approximationByTUBlocks_aux_tree c₀ L V R (∑ i, cost i) (m+t+1) := by
    rw [Fintype.sum_sum_type]
    refine .split reg nz bad order choice (.relabel e ?_) (.relabel f ?_)
    · rwa [Replication.copies_leftInverse U
        (show Function.RightInverse e e.symm from e.symm_apply_apply)]
    · rwa [Replication.copies_leftInverse W
        (show Function.RightInverse f f.symm from f.symm_apply_apply)]
  have pos : ∀ i, 0 < size i := by
    rintro (i|i)
    · exact F.nonempty i
    · exact G.nonempty i
  have form : ∀ i, (sys i).EdgeForm := by
    rintro (i|i)
    · exact fp.1 i
    · exact gp.1 i
  have pack : ∀ i, (sys i).linkGraph.PackingAtMost (cost i) := by
    rintro (i|i)
    · exact fr i
    · exact gs i
  have mem : ∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (coord ⟨i,j⟩)) ∈ (sys i).space (use i) := by
    intro x
    change ((fun j : X ↦ x j) ∈ Replication.copies U e.symm ∧
      (fun j : ↥Xᶜ ↦ x j) ∈ Replication.copies W f.symm) ↔ _
    rw [approximationByTUBlocks_aux_restrict,approximationByTUBlocks_aux_restrict,
      fp.2,gp.2,Sum.forall]
    rfl
  have result := approximationByTUBlocks_aux_enumerate g
    (finSumFinEquiv (m := F.count) (n := G.count)).symm size pos coord sys use cost tree form mem pack
  refine Eq.mp (congrArg (fun v ↦ approximationByTUBlocks_aux_report c₀ L V g v)
    (congrArg List.ofFn ?_)) result
  funext j
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left,finSumFinEquiv_symm_apply_castAdd]; rfl
  | right i => rw [Fin.append_right,finSumFinEquiv_symm_apply_natAdd]; rfl

end

section

variable {Ω : Type} {E : Env Ω} {p q n : Ω → ℕ} {c₀ : ℕ}

private theorem approximationByTUBlocks_aux_entryCode
    {F : ∀ i, EdgeSum (p i)} {g : ∀ i, Fin (p i) → Fin (n i)}
    (labels : SP E (fun i ↦ .vec (p i) fun j ↦ .idx (g i j).val))
    (factors : SP E (fun i ↦ (F i).output)) :
    SP E (fun i ↦ .vec (F i).count (approximationByTUBlocks_aux_entries (F i) (g i))) := by
  unfold EdgeSum.output at factors
  refine factors.len.vec fun _ f j ↦ ?_
  have row := (factors.pull f).get (i := fun i ↦ i.2) j
  refine Run.both (P := fun _ _ ↦ True) ?_ row.snd
  refine row.fst.len.vec fun _ h k ↦ ?_
  have old := (row.fst.pull h).get (i := fun i ↦ i.2) k
  exact (labels.pull (h.trans f)).get
    (i := fun i ↦ (F i.1.1).coord ⟨i.1.2,i.2⟩) old

end

/-! ## Keeping the minor relative to the original matrices -/

private structure approximationByTUBlocks_aux_node (n : ℕ) where
  size : ℕ
  label : Fin size ↪ Fin n
  free : Set (Fin n)

section

variable {n p : ℕ} {K : Type} [Field K]

local notation "MinorB" => approximationByTUBlocks_aux_node

private def approximationByTUBlocks_aux_read (A : MinorB n)
    (L : Submodule K (Fin n → K)) :=
  Replication.copies (approximationByTUBlocks_aux_pin L A.free) A.label

private def approximationByTUBlocks_aux_next (A : MinorB n)
    {X : Set (Fin A.size)} (e : Fin p ≃ X) (a : Bool) : MinorB n where
  size := p
  label := ⟨fun j ↦ A.label (e j),fun _ _ h ↦ e.injective (Subtype.ext (A.label.injective h))⟩
  free := {x | x ∈ A.free ∧ (a = true → ∀ j, A.label j = x → j ∈ X)}

private theorem approximationByTUBlocks_aux_memPin (U : Submodule K (Fin n → K))
    (S : Set (Fin n)) (x : Fin n → K) :
    x ∈ approximationByTUBlocks_aux_pin U S ↔ x ∈ U ∧ ∀ j, j ∉ S → x j = 0 := by
  refine ⟨fun hx ↦ ⟨hx.1,approximationByTUBlocks_aux_zeroOff U hx⟩,fun hx ↦ ?_⟩
  exact ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦ hx.2 _ i.2)⟩

/-- Passing to a section adds equations on the discarded labels. A projection
changes only the label list. Thus one elimination from the root always suffices. -/
private theorem approximationByTUBlocks_aux_descend (A : MinorB n)
    {X : Set (Fin A.size)} (e : Fin p ≃ X) (a : Bool) (L : Submodule K (Fin n → K)) :
    approximationByTUBlocks_aux_read (approximationByTUBlocks_aux_next A e a) L =
      Replication.copies (optionAt (approximationByTUBlocks_aux_read A L) X a) e := by
  have pin (x : Fin n → K) :
      x ∈ approximationByTUBlocks_aux_pin L (approximationByTUBlocks_aux_next A e a).free ↔
      x ∈ approximationByTUBlocks_aux_pin L A.free ∧
        (a = true → ∀ j, j ∉ X → x (A.label j) = 0) := by
    rw [approximationByTUBlocks_aux_memPin,approximationByTUBlocks_aux_memPin]
    constructor
    · rintro ⟨h,off⟩
      exact ⟨⟨h,fun i hi ↦ off i (fun t ↦ hi t.1)⟩,fun ha j hj ↦
        off _ fun t ↦ hj (t.2 ha j rfl)⟩
    · rintro ⟨⟨h,off⟩,w⟩
      refine ⟨h,fun i hi ↦ ?_⟩
      by_cases g : i ∈ A.free
      · by_contra ne
        exact hi ⟨g,fun ha j hj ↦ by
          subst i
          exact Classical.byContradiction fun t ↦ ne (w ha j t)⟩
      · exact off i g
  have mem (y : Fin A.size → K) :
      (y ∈ approximationByTUBlocks_aux_read A L ∧
        (a = true → ∀ j, j ∉ X → y j = 0)) ↔
      y ∈ (if a then approximationByTUBlocks_aux_pin (approximationByTUBlocks_aux_read A L) X
        else approximationByTUBlocks_aux_read A L) := by
    cases a <;> simp [approximationByTUBlocks_aux_memPin]
  have eq : optionAt (approximationByTUBlocks_aux_read A L) X a =
      proj (if a then approximationByTUBlocks_aux_pin (approximationByTUBlocks_aux_read A L) X
        else approximationByTUBlocks_aux_read A L) X := by cases a <;> rfl
  rw [eq]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,v⟩ := (pin x).mp hx
    exact ⟨_,⟨Replication.read K A.label x,(mem _).mp ⟨⟨x,u,rfl⟩,v⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨⟨x,u,rfl⟩,v⟩ := (mem _).mpr hy
    exact ⟨x,(pin x).mpr ⟨u,v⟩,rfl⟩

private def approximationByTUBlocks_aux_nodeInput (A : MinorB n) :=
  Value.pair (.indices fun j ↦ (A.label j).val) (.vec n fun i ↦ .bit (decide (i ∈ A.free)))

private def approximationByTUBlocks_aux_isolate (S : Set (Fin n)) : Ports n 1 :=
  ⟨Sᶜ,fun _ ↦ S,fun _ ↦ 0⟩

private theorem approximationByTUBlocks_aux_isolated (L : RationalSpace (Fin n)) (S : Set (Fin n)) :
    approximationByTUBlocks_aux_sections (approximationByTUBlocks_aux_isolate S) L =
      approximationByTUBlocks_aux_pin L S := by
  simp [approximationByTUBlocks_aux_sections,approximationByTUBlocks_aux_isolate]

end

section

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

variable {Ω : Type} {E : Env Ω} {n s : Ω → ℕ} {A : ∀ i, approximationByTUBlocks_aux_node (n i)}
    {H : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ} {L : ∀ i, RationalSpace (Fin (n i))}

private theorem approximationByTUBlocks_aux_nodeBasis
    (data : SP E (fun i ↦ OddPivot.input (H i))) (repr : ∀ i, row (H i) = L i)
    (node : SP E (fun i ↦ approximationByTUBlocks_aux_nodeInput (A i))) :
    ∃ (r : Ω → ℕ) (M : ∀ i, Matrix (Fin (r i)) (Fin (A i).size) ℤ),
      SP E (fun i ↦ OddPivot.input (M i)) ∧
      ∀ i, IntegralBasis (M i)ᵀ (approximationByTUBlocks_aux_read (A i) (L i)) := by
  let D := fun i ↦ approximationByTUBlocks_aux_isolate (A i).free
  have part (i) : (D i).Partition := by
    refine ⟨fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim,?_⟩
    exact (congrArg (fun S : Set (Fin (n i)) ↦ Sᶜ) (Set.iUnion_const (ι := Fin 1) (A i).free)).symm
  have mask : SP E (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i)) := by
    refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
    · refine node.snd.len.vec fun _ f j ↦ ?_
      exact ((node.snd.pull f).get (i := fun i ↦ i.2) j).neg.iff fun _ ↦ Iff.rfl
    · exact (Run.one E).vec fun _ f _ ↦ node.snd.pull f
  obtain ⟨a,B,code,good⟩ := approximationByTUBlocks_aux_sectionCode (A := H) (L := L)
    (D := D) data mask part repr
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := code
  have dim (i) : (overQ (B i)).rank = a i := by
    rw [rank_eq_finrank_span_cols, ← Set.finrank,
      ← (linearIndependent_iff_card_eq_finrank_span.mp (good i).1), Fintype.card_fin]
  let M := fun i ↦ (B i)ᵀ.submatrix id (A i).label
  have rows : SP E (fun i ↦ .mat (overQ (M i))) := by
    have tr := mat.transposed (mat.matrixRank.congr fun i ↦ congrArg Value.idx (dim i))
    exact tr.pickColumns (C := fun i ↦ (A i).label) node.fst
  refine ⟨_,fun i ↦ independent (M i),node.fst.len.both
    (rows.pickRows (rows.greedyOrder rows.len.empty (fun _ ↦ rfl))),fun i ↦ ?_⟩
  have pres : row (B i)ᵀ = approximationByTUBlocks_aux_pin (L i) (A i).free :=
    (good i).2.trans (approximationByTUBlocks_aux_isolated _ _)
  have eq : row (M i) = approximationByTUBlocks_aux_read (A i) (L i) := by
    rw [approximationByTUBlocks_aux_read,← pres]
    exact Replication.span_read (B i)ᵀ (A i).label
  exact ⟨(sameRows (M i)).1,(sameRows (M i)).2.trans eq⟩

private theorem approximationByTUBlocks_aux_recompute
    (seed : Act E (fun _ ↦ Seed.seed true))
    (data : Act E (fun i ↦ OddPivot.input (H i))) (repr : ∀ i, row (H i) = L i)
    (node : Act E (fun i ↦ approximationByTUBlocks_aux_nodeInput (A i))) :
    ∃ (r : Ω → ℕ) (M : ∀ i, Matrix (Fin (r i)) (Fin (A i).size) ℤ),
      Act E (fun i ↦ OddPivot.input (M i)) ∧
      ∀ i, IntegralBasis (M i)ᵀ (approximationByTUBlocks_aux_read (A i) (L i)) := by
  obtain ⟨_,src⟩ := data.pair node
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,fun i ↦ (OddPivot.input (H i)).pair
    (approximationByTUBlocks_aux_nodeInput (A i)),E.pre,src.out.1,src.out.2⟩
  obtain ⟨a,B,code,good⟩ := approximationByTUBlocks_aux_nodeBasis (E := F) (A := A) (H := H)
    (Run.arg F).fst repr (Run.arg F).snd
  obtain ⟨_,u⟩ := seed
  obtain ⟨_,run⟩ := Seed.Integral.simulated (code.integer (fun _ ↦ rfl))
  exact ⟨a,B,⟨_,(u.pair src).comp run⟩,good⟩

end

def approximationByTUBlocks_aux_labelsOf {n : ℕ} (X : Set (Fin n)) :
    Fin X.toFinset.card ≃ X :=
  (X.toFinset.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (fun j ↦ X.mem_toFinset (a := j)))

private theorem approximationByTUBlocks_aux_nextCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {A : ∀ i, approximationByTUBlocks_aux_node (n i)} {X : ∀ i, Set (Fin (A i).size)}
    {a : Ω → Bool}
    (node : SP E (fun i ↦ approximationByTUBlocks_aux_nodeInput (A i)))
    (mask : SP E (fun i ↦ .vec (A i).size fun j ↦ .bit (decide (j ∈ X i))))
    (pin : SP E (fun i ↦ .bit (a i))) :
    SP E (fun i ↦ approximationByTUBlocks_aux_nodeInput
      (approximationByTUBlocks_aux_next (A i) (approximationByTUBlocks_aux_labelsOf (X i)) (a i))) := by
  have m : SP E (fun i ↦ .mask (X i).toFinset) :=
    mask.congr fun i ↦ by simp [Value.mask]
  have labels := m.orderedIndices (r := fun i ↦ (X i).toFinset.card) fun _ ↦ rfl
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine labels.len.vec fun _ f j ↦ ?_
    exact (node.fst.pull f).get
      (i := fun i ↦ (approximationByTUBlocks_aux_labelsOf (X i.1) i.2).val)
      ((labels.pull f).get (i := fun i ↦ i.2) j)
  · refine node.snd.len.vec fun _ f x ↦ ?_
    have free := (node.snd.pull f).get (i := fun i ↦ i.2) x
    have test : SP E (fun i ↦ .bit (decide (a i = true))) := pin.congr fun _ ↦ by simp
    refine (free.conj (Q := fun _ _ ↦ True) ((test.pull f).imp (Q := fun _ _ ↦ True)
      (B := fun i : Steps n ↦ ∀ j : Fin (A i.1).size, (A i.1).label j = i.2 → j ∈ X i.1) ?_)).iff fun _ ↦ Iff.rfl
    refine (mask.len.pull f).all fun _ g j ↦ ?_
    have label := (node.fst.pull (g.trans f)).get (i := fun i ↦ i.2) j
    exact (label.eqFin (i := fun i ↦ (A i.1.1).label i.2) (x.pull g)).imp
      ((mask.pull (g.trans f)).get (i := fun i ↦ i.2) j)

private theorem approximationByTUBlocks_aux_nextTU {n p : ℕ} (A : approximationByTUBlocks_aux_node n)
    {X : Set (Fin A.size)} (e : Fin p ≃ X) (a : Bool) (U : RationalSpace (Fin n))
    (h : μ (approximationByTUBlocks_aux_read A U) = 1) :
    let B := approximationByTUBlocks_aux_next A e a
    μ (approximationByTUBlocks_aux_read B U) = 1 ∧
      bin (approximationByTUBlocks_aux_read B U) =
        Replication.copies (optionAt (bin (approximationByTUBlocks_aux_read A U)) X a) e := by
  dsimp only
  rw [approximationByTUBlocks_aux_descend]
  obtain ⟨p₁,s₁,p₂,s₂⟩ := (spacesWithMuOne.1 _).2.2.2 h X
  cases a
  · exact approximationByTUBlocks_aux_copies e e.surjective p₁ p₂
  · exact approximationByTUBlocks_aux_copies e e.surjective s₁ s₂

private theorem approximationByTUBlocks_aux_nodeCost {n : ℕ}
    (A : approximationByTUBlocks_aux_node n) :
    A.size ≤ n ∧ (approximationByTUBlocks_aux_nodeInput A).words ≤ n*n + 3*n + 3 ∧
      (approximationByTUBlocks_aux_nodeInput A).width = 0 := by
  have size : A.size ≤ n := by simpa using Fintype.card_le_of_embedding A.label
  have sum : (∑ j, ((A.label j).val + 1)) ≤ n*n := by
    calc
      _ ≤ ∑ _j : Fin A.size, n := Finset.sum_le_sum fun i _ ↦ (A.label i).isLt
      _ = A.size*n := by simp
      _ ≤ n*n := Nat.mul_le_mul_right _ size
  refine ⟨size,?_,?_⟩
  · simp [approximationByTUBlocks_aux_nodeInput,Value.indices,Value.words]
    omega
  · simp [approximationByTUBlocks_aux_nodeInput,Value.indices,Value.width]

private theorem approximationByTUBlocks_aux_inhabited {n : ℕ}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)} {X : Set (Fin n)}
    [Fintype X] (bad : Bad L V X) : X.Nonempty := by
  obtain ⟨i,ne⟩ := bad
  by_contra h
  have : IsEmpty X := ⟨fun j ↦ h ⟨j.val,j.property⟩⟩
  apply ne
  rw [approximationByTUBlocks_aux_exactIff]
  exact ⟨approximationByTUBlocks_aux_unit (V := optionAt V X i)
    (.inr (Subsingleton.elim _ _)),Subsingleton.elim _ _⟩

private theorem approximationByTUBlocks_aux_children {n p q : ℕ}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)} {X : Set (Fin n)} {a b : Bool}
    (e : Fin p ≃ X) (f : Fin q ≃ ↥Xᶜ) (h : SplitChoice L V X a b) :
    p + q = n ∧ p < n ∧ q < n := by
  have size : p + q = n := by
    simpa using Fintype.card_congr
      ((Equiv.sumCongr e f).trans (Equiv.Set.sumCompl X))
  obtain ⟨x,hx⟩ := approximationByTUBlocks_aux_inhabited h.1
  obtain ⟨y,hy⟩ := approximationByTUBlocks_aux_inhabited h.2.1
  have := (e.symm ⟨x,hx⟩).isLt
  have := (f.symm ⟨y,hy⟩).isLt
  omega

section

variable {Ω : Type} {E : Env Ω} {n s : Ω → ℕ}
    {B : ∀ i, Block (Fin (n i))} {ξ : ∀ i, Fin (n i) → ℤˣ}

def approximationByTUBlocks_aux_blockData {n : ℕ} (B : Block (Fin n)) :=
  Value.pair (.vec B.b fun j ↦ .idx (B.I j).val) (.pair (.integerMatrix B.T) (.integerMatrix B.A))

theorem approximationByTUBlocks_aux_signEntry {x : Ω → ℤ} {ε : Ω → ℤˣ}
    (num : SP E (fun i ↦ .rat (x i))) (sign : SP E (fun i ↦ .bit (decide (ε i = -1)))) :
    SP E (fun i ↦ .rat ((x i * (ε i : ℤ) : ℤ) : ℚ)) := by
  refine (sign.iteQ num.negQ num).congr fun i ↦ ?_
  rcases Int.units_eq_one_or (ε i) with eq | eq <;> simp [eq]

private theorem approximationByTUBlocks_aux_signCode
    (mat : SP E (fun i ↦ approximationByTUBlocks_aux_blockData (B i)))
    (sign : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (ξ i j = -1)))) :
    SP E (fun i ↦ approximationByTUBlocks_aux_blockData
      (approximationByTUBlocks_aux_signed (B i) (ξ i))) := by
  refine mat.fst.both (Q := fun _ _ ↦ True) (Run.both (P := fun _ _ ↦ True)
    (Q := fun _ _ ↦ True) ?_ ?_)
  · refine mat.snd.fst.len.vec fun _ f j ↦ (sign.len.pull f).vec fun _ g x ↦ ?_
    have a := (mat.fst.pull f).get (i := fun i ↦ i.2) j
    have piv := (sign.pull f).get (i := fun i ↦ (B i.1).I i.2) a
    have row := (mat.snd.fst.pull f).get (i := fun i ↦ i.2) j
    have col := (sign.pull (g.trans f)).get (i := fun i ↦ i.2) x
    have cell := (row.pull g).entry (j := fun i ↦ i.2) x
    refine (approximationByTUBlocks_aux_signEntry
      (approximationByTUBlocks_aux_signEntry cell col) (piv.pull g)).congr fun i ↦ ?_
    exact congrArg Value.rat (congrArg (Int.cast : ℤ → ℚ) (mul_comm _ _))
  · refine mat.snd.snd.len.vec fun _ f j ↦ (sign.len.pull f).vec fun _ g x ↦ ?_
    have row := (mat.snd.snd.pull f).get (i := fun i ↦ i.2) j
    have col := (sign.pull (g.trans f)).get (i := fun i ↦ i.2) x
    exact approximationByTUBlocks_aux_signEntry ((row.pull g).entry (j := fun i ↦ i.2) x) col

/-- Simultaneous signing from Lemma 10.8 followed by compensating signs
at the pivot rows. Both target spaces are now presented on the same labels. -/
theorem approximationByTUBlocks_aux_signRun
    {U W : ∀ i, RationalSpace (Fin (n i))}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (pre : E.pre = fun _ _ ↦ True) (seed : Act E (fun _ ↦ Seed.seed true))
    (data : Act E (fun i ↦ approximationByTUBlocks_aux_blockData (B i)))
    (basis : Act E (fun i ↦ OddPivot.input (A i))) (tu : ∀ i, TU (A i))
    (pres : ∀ i, IntegralBasis (A i)ᵀ (U i)) (good : ∀ i, (B i).Good)
    (nested : ∀ i, Nested (B i) (U i) (W i)) :
    ProgramBounds.ComputesProgram E (fun i out ↦
      ∃ ξ : Fin (n i) → ℤˣ, let C := approximationByTUBlocks_aux_signed (B i) ξ
        row C.T = U i ∧ row C.stack = W i ∧ out = approximationByTUBlocks_aux_blockData C) := by
  obtain ⟨q,d,e,run⟩ := signingNestedTULifts.2
  obtain ⟨_,count⟩ := data.fst.len
  have b : Time E.N (fun i ↦ (B i).b) := count.out.1.mono fun _ ↦ Nat.le_succ _
  have bound := approximationByTUBlocks_aux_rowsTime (A := A) basis
  have call := approximationByTUBlocks_aux_bitCall pre (q := q) (d := d) (e := e)
    (x := fun i ↦ .pair (.idx (n i)) (.pair (.integerMatrix (B i).T) (.integerMatrix (A i))))
    (P := fun i y ↦ ∃ Ξ, Matches (B i) (U i) (W i) Ξ ∧
      y = .vec (n i) (fun j ↦ .bit (decide (Ξ j = -1))))
    (seed.pair (basis.fst.pair (data.snd.fst.pair basis.snd)))
    ((b.add bound).mono (x := fun i ↦ n i + (B i).b + s i) fun _ ↦ by omega)
    (fun i ↦ run (B i) (U i) (W i) (A i) (good i) (nested i) (tu i) (pres i))
  refine ProgramBounds.recover (seed.pair data) call fun z ok F _ _ arg res ↦ ?_
  choose ξ h eq using ok
  have code : Act F (fun i ↦ approximationByTUBlocks_aux_blockData
      (approximationByTUBlocks_aux_signed (B i) (ξ i))) :=
    mapAct arg.fst (arg.snd.pair (actCongr res eq)) fun _ x ↦
      approximationByTUBlocks_aux_signCode (B := B) (ξ := ξ) x.fst x.snd
  obtain ⟨q,t,y,exec,silent,time,bits,ans⟩ := approximationByTUBlocks_aux_value code
  refine ⟨q,t,y,exec,silent,time,bits,fun i ↦ ⟨ξ i,?_,?_,ans i⟩⟩
  · exact (approximationByTUBlocks_aux_spanRows _ _).trans (h i).1
  · rw [approximationByTUBlocks_aux_stackSigns,approximationByTUBlocks_aux_spanRows]
    exact (h i).2

end

private abbrev approximationByTUBlocks_aux_active :=
  {i : approximationByTUBlocks_aux_instance (fun _ ↦ True) //
    ¬ Exact i.L (row₂ i.T) ∧ i.L ≠ ⊥}

section

local notation "CasesB" => approximationByTUBlocks_aux_active

private def approximationByTUBlocks_aux_sizeB (i : CasesB) :=
  i.1.n + i.1.r + i.1.s + (start (comparisonInput i.1.Φ i.1.T)).width

private def approximationByTUBlocks_aux_request (i : CasesB) :=
  Value.pair (.idx i.1.n) (.integerMatrix i.1.T)

private def approximationByTUBlocks_aux_ready (v : CasesB → ℕ)
    (S : ∀ i : CasesB, ComparisonTree i.1.n (v i)) (node : Program) (d e : ℕ) : Prop :=
  Time approximationByTUBlocks_aux_sizeB v ∧
    (∀ i u w, (S i).graph.Adj u w → conn (row₂ i.1.T) ((S i).side u w) ≤ 2) ∧
    ∀ i (c : Fin (v i)), BitRun node d e (i.1.r + i.1.n + v i)
      (.pair (approximationByTUBlocks_aux_request i) (.pair (S i).output (.idx c.val)))
      ((S i).NodeOutput (row₂ i.1.T) c)

private def approximationByTUBlocks_aux_continue (c₀ : ℕ) : Prop :=
  ∀ (v : CasesB → ℕ) (S : ∀ i : CasesB, ComparisonTree i.1.n (v i))
    (node : Program) (d e : ℕ), approximationByTUBlocks_aux_ready v S node d e →
    ∀ F : Env CasesB, F.N = approximationByTUBlocks_aux_sizeB → F.pre = (fun _ _ ↦ True) →
      Act F (fun i ↦ start (comparisonInput i.1.Φ i.1.T)) → Act F (fun i ↦ (S i).output) →
      ProgramBounds.ComputesProgram F (fun i ↦
        approximationByTUBlocks_aux_step c₀ i.1.L (row₂ i.1.T))

theorem approximationByTUBlocks_aux_route {c₀ : ℕ}
    (graphic : approximationByTUBlocks_aux_graphProgram c₀) :
    approximationByTUBlocks_aux_continue c₀ := by
  intro v S node d e ready E hE pre input tree
  let V := fun i : CasesB ↦ row₂ i.1.T
  let L := fun i : CasesB ↦ i.1.L
  let C := fun i ↦ ∃ a b, approximationByTUBlocks_aux_double (S i) (L i) (V i) a b
  have scan := approximationByTUBlocks_aux_tests (S := S) (L := L)
    (Φ := fun i ↦ i.1.Φ) (T := fun i ↦ i.1.T) input tree (fun i ↦ i.1.basis) (fun i ↦ i.1.tu)
  refine ProgramBounds.recover (input.pair tree) scan fun z ok F hF hp src y ↦ ?_
  have flags := actCongr y ok
  have test : Act F (fun i ↦ .bit (decide (C i))) := by
    refine mapAct src.fst.fst (src.snd.pair flags) fun _ x ↦ ?_
    unfold C
    refine x.fst.fst.len.any fun _ f a ↦ ?_
    exact approximationByTUBlocks_aux_partner (S := fun i : Steps v ↦ S i.1)
      (L := fun i ↦ L i.1) (V := fun i ↦ V i.1) (u := fun i ↦ i.2)
      (x.fst.pull f) (x.snd.pull f) a
  have bound : Time F.N (fun i : CasesB ↦ i.1.n + i.1.r + i.1.s) := by
    rw [hF,hE]
    exact Small.base.mono fun _ ↦ Nat.le_add_right ..
  have length : Time F.N v := by rw [hF,hE]; exact ready.1
  have free (A : CasesB → Prop) : (F.on A).pre = fun _ _ ↦ True := by
    change (fun i : {i // A i} ↦ F.pre i.1) = _
    rw [hp,pre]
  apply ProgramBounds.branch (C := C) test
  · obtain ⟨X,a,b,mask,left,right,choice⟩ := approximationByTUBlocks_aux_splitInfo
      (E := F.on C) (S := fun i ↦ S i.val) (L := fun i ↦ L i.val) (V := fun i ↦ V i.val)
      (actOn src.fst.fst C) (actOn src.snd C) (actOn flags C)
      (fun i ↦ i.property) (fun i ↦ ready.2.1 i.val)
    have tag : Act (F.on C) (fun _ ↦ .bit false) :=
      mapAct (actOn src.fst.fst C) mask fun G _ ↦ Run.no G
    obtain ⟨q,t,y,exec,silent,time,bits,eq⟩ :=
      approximationByTUBlocks_aux_value (tag.pair (mask.pair (left.pair right)))
    exact ⟨q,t,y,exec,silent,time,bits,fun i ↦ .inr ⟨X i,a i,b i,eq i,
      i.val.2.2,i.val.2.1,choice i⟩⟩
  · let A := fun i ↦ ¬ C i
    have ex := fun i : {i // A i} ↦
      approximationByTUBlocks_aux_findSink (S i.val) (L i.val) (V i.val) i.property
    have selected : Act (F.on A) (fun i ↦ .idx (pick (ex i)).val) := by
      refine mapAct (actOn src.fst.fst A) (actOn (src.snd.pair flags) A) fun _ x ↦ ?_
      exact approximationByTUBlocks_aux_selectSink (S := fun i : {i // A i} ↦ S i.val)
        (L := fun i ↦ L i.val) (V := fun i ↦ V i.val) x.fst x.snd ex
    apply approximationByTUBlocks_aux_done (actOn src.fst.fst A)
    exact approximationByTUBlocks_aux_center graphic (E := F.on A) (node := node) (d := d)
      (e := e) (S := fun i ↦ S i.val) (c := fun i ↦ pick (ex i)) (L := fun i ↦ L i.val)
      (Φ := fun i ↦ i.val.1.Φ) (T := fun i ↦ i.val.1.T) (free A)
      (bound.pull Subtype.val) (length.pull Subtype.val)
      (fun i ↦ i.val.1.basis) (fun i ↦ i.val.1.tu) (fun i ↦ i.val.2.1)
      (fun i ↦ ready.2.1 i.val) (fun i ↦ pick_spec (ex i))
      (actOn src.fst A) (actOn src.snd A) selected (fun i ↦ ready.2.2 i.val _)

/-- The initial tree of Lemma 10.5 is computed from the TU comparison alone.
Its separate node program remains available for the selected center. -/
theorem approximationByTUBlocks_aux_enter {c₀ : ℕ}
    (body : approximationByTUBlocks_aux_continue c₀) : approximationByTUBlocks_aux_nontrivial c₀ := by
  let N := approximationByTUBlocks_aux_sizeB
  let src := fun i : CasesB ↦ start (comparisonInput i.1.Φ i.1.T)
  let size := fun i : CasesB ↦ i.1.n + i.1.r + i.1.s
  have dim : Time N size := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have width : Time N (fun i ↦ (src i).width) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have words : Time N (fun i ↦ (src i).words) := by
    obtain ⟨a,ha⟩ := (approximationByTUBlocks_aux_words (P := fun _ ↦ True)).bound
    exact ((dim.add (.const 2)).pow a).mono fun i ↦ ha i.val
  let E : Env CasesB := ⟨fun _ ↦ silent,N,src,fun _ _ ↦ True,words,width⟩
  have input : Act E src := Act.arg _ rfl
  obtain ⟨C,tree,node,d,e,run⟩ := treeWithTUBranches
  let reply := fun (i : CasesB) (z : Value) ↦
    ∃ (v : ℕ) (S : ComparisonTree i.1.n v), z = S.output ∧ v ≤ C * i.1.n ∧
      (∀ u w, S.graph.Adj u w → conn (row₂ i.1.T) (S.side u w) ≤ 2) ∧
      ∀ c : Fin v, BitRun node d e (i.1.r + i.1.n + v)
        (.pair (approximationByTUBlocks_aux_request i) (.pair z (.idx c.val)))
        (S.NodeOutput (row₂ i.1.T) c)
  have call : ProgramBounds.ComputesProgram E reply := by
    refine approximationByTUBlocks_aux_bitCall (q := tree) (d := d) (e := e)
      (x := approximationByTUBlocks_aux_request) (s := fun i ↦ i.1.r + i.1.n)
      rfl (input.fst.pair (input.snd.fst.len.pair input.snd.snd))
      (dim.mono fun i ↦ by unfold size; omega) fun i ↦ run i.1.T ?_ i.1.tu
    by_contra! hn
    apply i.property.2
    apply eq_bot_iff.mpr
    intro x _
    exact funext fun j ↦ False.elim (by have := j.isLt; omega)
  have proc : ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_step c₀ i.1.L (row₂ i.1.T)) := by
    refine ProgramBounds.recover input call fun z ok F hF hp data ans ↦ ?_
    choose v S eq le order nodes using ok
    have length : Time N v := ((Small.const C).mul dim).mono fun i ↦
      (le i).trans (Nat.mul_le_mul_left _ (by unfold size; omega))
    refine body v S node d e ⟨length,order,?_⟩ F hF hp data (actCongr ans eq)
    intro i c
    have t := nodes i c
    rwa [eq i] at t
  obtain ⟨q,t,y,exec,silent,time,bits,ok⟩ := proc
  obtain ⟨a,ha⟩ := time.bound
  obtain ⟨b,hb⟩ := Time.bound (N := N) (x := fun i ↦ (t i).bits) bits
  refine ⟨q,a,b,?_⟩
  intro n r s L Φ T basis tu bad nz
  let i : CasesB := ⟨⟨n,r,s,L,Φ,T,basis,tu,trivial⟩,bad,nz⟩
  exact ⟨t i,y i,exec i,silent i,ha i,hb i,ok i⟩

end

/-! ## Evaluating the recursion on a list of pending minors -/

section

local notation "InputB" => approximationByTUBlocks_aux_instance (fun _ ↦ True)
local notation "NodeB" => approximationByTUBlocks_aux_node
local notation "readB" => approximationByTUBlocks_aux_read

private def approximationByTUBlocks_aux_root (n : ℕ) : NodeB n :=
  ⟨n,Function.Embedding.refl _, Set.univ⟩

private theorem approximationByTUBlocks_aux_atRoot {n : ℕ} (L : RationalSpace (Fin n)) :
    readB (approximationByTUBlocks_aux_root n) L = L := by
  have eq : approximationByTUBlocks_aux_pin L Set.univ = L := by
    ext x
    simp [approximationByTUBlocks_aux_memPin]
  change Replication.copies (approximationByTUBlocks_aux_pin L Set.univ) id = _
  rw [eq,Replication.copies_id]

private abbrev approximationByTUBlocks_aux_task (i : InputB) :=
  {A : NodeB i.n // μ (readB A (row i.T)) = 1}

local notation "TaskB" => approximationByTUBlocks_aux_task

private def approximationByTUBlocks_aux_rootTask (i : InputB) : TaskB i :=
  ⟨approximationByTUBlocks_aux_root i.n,by
    rw [approximationByTUBlocks_aux_atRoot]
    exact le_antisymm (μ_le_iff.mpr (Binary.tu_lift i.tu).1) (Cap.rho_pos _)⟩

private def approximationByTUBlocks_aux_solution (c₀ : ℕ) {i : InputB} (A : TaskB i) :=
  approximationByTUBlocks_aux_report c₀ (readB A.val i.L) (bin (readB A.val (row i.T)))
    A.val.label

private def approximationByTUBlocks_aux_child {i : InputB} (A : TaskB i)
    (X : Set (Fin A.val.size)) (a : Bool) : TaskB i :=
  let e := approximationByTUBlocks_aux_labelsOf X
  ⟨approximationByTUBlocks_aux_next A.val e a,
    (approximationByTUBlocks_aux_nextTU A.val e a _ A.property).1⟩

private abbrev approximationByTUBlocks_aux_state (i : InputB) := List (TaskB i) × List Value

local notation "StateB" => approximationByTUBlocks_aux_state
local notation "solB" => approximationByTUBlocks_aux_solution
local notation "firstB" => approximationByTUBlocks_aux_rootTask
local notation "childB" => approximationByTUBlocks_aux_child

private def approximationByTUBlocks_aux_record {i : InputB} (A : TaskB i) :=
  approximationByTUBlocks_aux_nodeInput A.val

private def approximationByTUBlocks_aux_store {i : InputB} (S : StateB i) :=
  Value.pair (.list approximationByTUBlocks_aux_record S.1) (.list id S.2)

/-- Each pending node of positive size d can account for at most 2d − 1 visits. -/
private def approximationByTUBlocks_aux_weight {i : InputB} (A : TaskB i) :=
  max 1 (2 * A.val.size - 1)

private def approximationByTUBlocks_aux_load {i : InputB} (xs : List (TaskB i)) :=
  (xs.map approximationByTUBlocks_aux_weight).sum

private def approximationByTUBlocks_aux_complete (c₀ : ℕ) (i : InputB) :
    List (TaskB i) → List Value → Prop
  | [], ys => solB c₀ (firstB i) ys
  | a :: as, ys => ∀ zs, solB c₀ a zs → approximationByTUBlocks_aux_complete c₀ i as (ys ++ zs)

local notation "loadB" => approximationByTUBlocks_aux_load
local notation "completeB" => approximationByTUBlocks_aux_complete

private def approximationByTUBlocks_aux_valid (c₀ : ℕ) {i : InputB} (A : TaskB i) (S : StateB i) :=
  loadB S.1 < approximationByTUBlocks_aux_weight A ∧
    ∀ as ys, completeB c₀ i (A :: as) ys → completeB c₀ i (S.1 ++ as) (ys ++ S.2)

local notation "validB" => approximationByTUBlocks_aux_valid

variable {i : InputB} {c₀ : ℕ}

private theorem approximationByTUBlocks_aux_leaf {A : TaskB i} {ys : List Value}
    (ok : solB c₀ A ys) : validB c₀ A ([],ys) :=
  ⟨by simp [approximationByTUBlocks_aux_load,approximationByTUBlocks_aux_weight],
    fun _ _ h ↦ h _ ok⟩

private theorem approximationByTUBlocks_aux_expand (c₀ : ℕ) (A : TaskB i)
    (X : Set (Fin A.val.size)) (a b : Bool)
    (nz : readB A.val i.L ≠ ⊥)
    (bad : ¬ Exact (readB A.val i.L) (bin (readB A.val (row i.T))))
    (order : conn (bin (readB A.val (row i.T))) X ≤ 2)
    (choice : SplitChoice (readB A.val i.L) (bin (readB A.val (row i.T))) X a b) :
    validB c₀ A ([childB A X a,childB A Xᶜ b],[]) := by
  let e := approximationByTUBlocks_aux_labelsOf X
  let f := approximationByTUBlocks_aux_labelsOf Xᶜ
  have reg : Regular (bin (readB A.val (row i.T))) :=
    Saturation.regular_modTwo_of_atMost_one (μ_le_iff.mp A.property.le)
  constructor
  · obtain ⟨eq,lt,rt⟩ := approximationByTUBlocks_aux_children e f choice
    simp only [approximationByTUBlocks_aux_load,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,approximationByTUBlocks_aux_weight,approximationByTUBlocks_aux_child,
      approximationByTUBlocks_aux_next]
    omega
  intro as ys h
  change completeB c₀ i (childB A X a :: childB A Xᶜ b :: as) (ys ++ [])
  rw [List.append_nil,approximationByTUBlocks_aux_complete]
  intro u hu
  rw [approximationByTUBlocks_aux_complete]
  intro v hv
  rw [List.append_assoc]
  apply h
  change approximationByTUBlocks_aux_report _ (readB (approximationByTUBlocks_aux_next A.val e a) i.L)
    (bin (readB (approximationByTUBlocks_aux_next A.val e a) (row i.T)))
    (fun j ↦ A.val.label (e j)) u at hu
  change approximationByTUBlocks_aux_report _ (readB (approximationByTUBlocks_aux_next A.val f b) i.L)
    (bin (readB (approximationByTUBlocks_aux_next A.val f b) (row i.T)))
    (fun j ↦ A.val.label (f j)) v at hv
  rw [approximationByTUBlocks_aux_descend,
    (approximationByTUBlocks_aux_nextTU A.val e a _ A.property).2] at hu
  rw [approximationByTUBlocks_aux_descend,
    (approximationByTUBlocks_aux_nextTU A.val f b _ A.property).2] at hv
  obtain ⟨U,F,r,m,tu,fp,fr,rfl⟩ := hu
  obtain ⟨W,G,s,t,tw,gp,gs,rfl⟩ := hv
  rw [← List.ofFn_fin_append]
  exact approximationByTUBlocks_aux_join A.val.label reg nz bad order choice e f F G r s tu tw fp gp fr gs

end

section

local notation "InputB" => approximationByTUBlocks_aux_instance (fun _ ↦ True)
local notation "TaskB" => approximationByTUBlocks_aux_task
local notation "StateB" => approximationByTUBlocks_aux_state
local notation "solB" => approximationByTUBlocks_aux_solution
local notation "firstB" => approximationByTUBlocks_aux_rootTask
local notation "childB" => approximationByTUBlocks_aux_child
local notation "recordB" => approximationByTUBlocks_aux_record
local notation "storeB" => approximationByTUBlocks_aux_store
local notation "loadB" => approximationByTUBlocks_aux_load
local notation "completeB" => approximationByTUBlocks_aux_complete
local notation "validB" => approximationByTUBlocks_aux_valid

variable {i : InputB} {c₀ : ℕ}

private def approximationByTUBlocks_aux_advance (P : TaskB i → StateB i) :
    StateB i → StateB i
  | ([],ys) => ([],ys)
  | (a :: as,ys) => ((P a).1 ++ as, ys ++ (P a).2)

private def approximationByTUBlocks_aux_walk (P : TaskB i → StateB i) : ℕ → StateB i
  | 0 => ([firstB i],[])
  | t + 1 => approximationByTUBlocks_aux_advance P (approximationByTUBlocks_aux_walk P t)

local notation "walkB" => approximationByTUBlocks_aux_walk

private theorem approximationByTUBlocks_aux_invariant (P : TaskB i → StateB i)
    (ok : ∀ a, validB c₀ a (P a)) (t : ℕ) :
    loadB (walkB P t).1 ≤ (2*i.n+1) - t ∧
    completeB c₀ i (walkB P t).1 (walkB P t).2 := by
  induction t with
  | zero =>
    constructor
    · simp [approximationByTUBlocks_aux_walk,approximationByTUBlocks_aux_load,
        approximationByTUBlocks_aux_weight,approximationByTUBlocks_aux_rootTask,
        approximationByTUBlocks_aux_root]
      omega
    · exact fun ys h ↦ h
  | succ t ih =>
    rw [approximationByTUBlocks_aux_walk]
    generalize walkB P t = S at ih ⊢
    rcases S with ⟨_|⟨a,as⟩,ys⟩
    · exact ⟨Nat.zero_le _,ih.2⟩
    refine ⟨?_,(ok a).2 as ys ih.2⟩
    have bound := ih.1
    have dec := (ok a).1
    simp only [approximationByTUBlocks_aux_advance,approximationByTUBlocks_aux_load,
      List.map_append,List.sum_append,List.map_cons,List.sum_cons] at bound dec ⊢
    omega

private theorem approximationByTUBlocks_aux_finished (P : TaskB i → StateB i)
    (ok : ∀ a, validB c₀ a (P a)) :
    approximationByTUBlocks_aux_output c₀ i.L (row₂ i.T)
      (.list id (walkB P (2*i.n+1)).2) := by
  obtain ⟨le,h⟩ := approximationByTUBlocks_aux_invariant P ok (2*i.n+1)
  generalize walkB P (2*i.n+1) = S at le h ⊢
  rcases S with ⟨_|⟨a,as⟩,ys⟩
  · change approximationByTUBlocks_aux_report c₀ (approximationByTUBlocks_aux_read (approximationByTUBlocks_aux_root i.n) i.L)
      (bin (approximationByTUBlocks_aux_read (approximationByTUBlocks_aux_root i.n) (row i.T))) id ys at h
    rw [approximationByTUBlocks_aux_atRoot,approximationByTUBlocks_aux_atRoot] at h
    change approximationByTUBlocks_aux_report c₀ i.L (bin (row i.T)) id ys at h
    rw [show bin (row i.T) = row₂ i.T from (Binary.tu_lift i.tu).2] at h
    exact approximationByTUBlocks_aux_reportId h
  · simp [approximationByTUBlocks_aux_load,approximationByTUBlocks_aux_weight] at le

private theorem approximationByTUBlocks_aux_storage (P : TaskB i → StateB i)
    (ok : ∀ a, validB c₀ a (P a)) {w : ℕ}
    (out : ∀ a, (storeB (P a)).words ≤ w ∧ (storeB (P a)).width ≤ w)
    (t : ℕ) (ht : t ≤ 2*i.n+1) :
    let m := 2*i.n + 1
    (storeB (walkB P t)).words ≤
      m * (i.n*i.n + 3*i.n + 3) + m + 1 + (m*w*w + m*w + 1) + 1 ∧
    (storeB (walkB P t)).width ≤ w := by
  have counts (s) : (walkB P s).2.length ≤ s*w ∧
      ∀ y ∈ (walkB P s).2, y.words ≤ w ∧ y.width ≤ w := by
    induction s with
    | zero => simp [approximationByTUBlocks_aux_walk]
    | succ s ih =>
      rw [approximationByTUBlocks_aux_walk]
      generalize walkB P s = S at ih ⊢
      rcases S with ⟨_|⟨a,as⟩,ys⟩
      · exact ⟨ih.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),ih.2⟩
      obtain ⟨words,bits⟩ := out a
      have bound : (Value.list id (P a).2).words ≤ w :=
        (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans words)
      have len : (P a).2.length ≤ w := by
        simp only [Value.list,Value.words] at bound
        omega
      simp only [approximationByTUBlocks_aux_advance,List.length_append,add_mul,one_mul]
      refine ⟨Nat.add_le_add ih.1 len,fun y hy ↦ ?_⟩
      rcases List.mem_append.mp hy with h | h
      · exact ih.2 _ h
      have hh := Value.list_mem (enc := id) h
      exact ⟨hh.1.trans bound,hh.2.trans ((le_max_right ..).trans bits)⟩
  have count : ∀ as : List (TaskB i), as.length ≤ loadB as := by
    intro as
    induction as with
    | nil => exact le_rfl
    | cons a as ih =>
      simp only [List.length_cons,approximationByTUBlocks_aux_load,List.map_cons,List.sum_cons,
        approximationByTUBlocks_aux_weight] at ih ⊢
      omega
  have c := (count _).trans ((approximationByTUBlocks_aux_invariant P ok t).1.trans (Nat.sub_le ..))
  have d := (counts t).1.trans (Nat.mul_le_mul_right _ ht)
  have stack := Value.list_words (xs := (walkB P t).1) (enc := @approximationByTUBlocks_aux_record i)
    (fun a _ ↦ (approximationByTUBlocks_aux_nodeCost a.val).2.1)
  have answers := Value.list_words (xs := (walkB P t).2) (enc := id)
    (fun y hy ↦ ((counts t).2 y hy).1)
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (stack.trans ?_) (answers.trans ?_)) _,
    max_le (Value.list_width fun a _ ↦ ?_) (Value.list_width fun y hy ↦ ((counts t).2 y hy).2)⟩
  · gcongr
  · gcongr
  · exact (approximationByTUBlocks_aux_nodeCost a.val).2.2.le.trans (Nat.zero_le _)

end

section

local notation "InputB" => approximationByTUBlocks_aux_instance (fun _ ↦ True)
local notation "TaskB" => approximationByTUBlocks_aux_task
local notation "StateB" => approximationByTUBlocks_aux_state
local notation "solB" => approximationByTUBlocks_aux_solution
local notation "firstB" => approximationByTUBlocks_aux_rootTask
local notation "childB" => approximationByTUBlocks_aux_child
local notation "recordB" => approximationByTUBlocks_aux_record
local notation "storeB" => approximationByTUBlocks_aux_store
local notation "loadB" => approximationByTUBlocks_aux_load
local notation "completeB" => approximationByTUBlocks_aux_complete
local notation "validB" => approximationByTUBlocks_aux_valid
local notation "walkB" => approximationByTUBlocks_aux_walk
local notation "readB" => approximationByTUBlocks_aux_read
local notation "compB" => ProgramBounds.ComputesProgram

variable {Ω : Type} {E : Env Ω} {c₀ : ℕ} {i : Ω → InputB} {A : ∀ u, TaskB (i u)}

private theorem approximationByTUBlocks_aux_runNode
    (step : approximationByTUBlocks_aux_stepProgram c₀)
    (pre : E.pre = fun _ _ ↦ True)
    (data : Act E (fun u ↦ start (comparisonInput (i u).Φ (i u).T)))
    (node : Act E (fun u ↦ recordB (A u))) :
    compB E (fun u ↦ approximationByTUBlocks_aux_step c₀ (readB (A u).val (i u).L)
      (bin (readB (A u).val (row (i u).T)))) := by
  obtain ⟨q,d,e,run⟩ := step
  have orig := approximationByTUBlocks_aux_transpose (Φ := fun u ↦ (i u).Φ)
    (T := fun u ↦ (i u).T) (L := fun u ↦ (i u).L) data (fun u ↦ (i u).basis)
  obtain ⟨s,B,b,repr⟩ := approximationByTUBlocks_aux_recompute
    (A := fun u ↦ (A u).val) (H := fun u ↦ (i u).Φᵀ) (L := fun u ↦ (i u).L)
    orig.fst orig.snd (fun u ↦ (i u).basis.2) node
  obtain ⟨r,M,m,pres⟩ := approximationByTUBlocks_aux_recompute
    (A := fun u ↦ (A u).val) (H := fun u ↦ (i u).T) (L := fun u ↦ row (i u).T)
    data.fst (data.snd.fst.len.pair data.snd.snd) (fun _ ↦ rfl) node
  refine approximationByTUBlocks_aux_chartInput (B := B) (A := M) orig.fst b m pres
    (fun u ↦ (A u).property) fun T tu red F hp input dim size ↦ ?_
  refine approximationByTUBlocks_aux_bitCall (q := q) (d := d) (e := e)
    (x := fun u ↦ comparisonInput (B u)ᵀ (T u)) (hp.trans pre) input
    ((dim.add size).mono (x := fun u ↦ (A u).val.size + r u + s u) fun u ↦ by omega)
    fun u ↦ ?_
  rw [← red u]
  exact run _ _ _ (repr u) (tu u)

private def approximationByTUBlocks_aux_outcome (c₀ : ℕ) {i : InputB} (a : TaskB i) (y : Value) :=
  ∃ S : StateB i, validB c₀ a S ∧ y = storeB S

private theorem approximationByTUBlocks_aux_emit {z : Ω → Value}
    (seed : Act E (fun _ ↦ Seed.seed true))
    (node : Act E (fun u ↦ recordB (A u))) (ans : Act E z)
    (ok : ∀ u, approximationByTUBlocks_aux_output c₀ (readB (A u).val (i u).L)
      (bin (readB (A u).val (row (i u).T))) (z u)) :
    compB E (fun u ↦ approximationByTUBlocks_aux_outcome c₀ (A u)) := by
  choose R F b m t presents pack eq using ok
  let ys := fun u ↦ List.ofFn (approximationByTUBlocks_aux_entries (F u) (A u).val.label)
  have code : Act E (fun u ↦ approximationByTUBlocks_aux_store (i := i u) ([],ys u)) := by
    refine mapAct seed (node.fst.pair (actCongr ans eq)) fun G d ↦ ?_
    refine (Run.nil G (A := fun u ↦ TaskB (i u)) (fun _ ↦ recordB)).both
      (Q := fun _ _ ↦ True) ?_
    refine (approximationByTUBlocks_aux_entryCode (F := F) (g := fun u ↦ (A u).val.label)
      d.fst d.snd).congr fun u ↦ ?_
    exact (approximationByTUBlocks_aux_vecList _).symm
  obtain ⟨p,h,y,exec,silent,time,bits,out⟩ := approximationByTUBlocks_aux_value code
  refine ⟨p,h,y,exec,silent,time,bits,fun u ↦ ⟨([],ys u),?_,out u⟩⟩
  exact approximationByTUBlocks_aux_leaf ⟨R u,F u,b u,m u,t u,presents u,pack u,rfl⟩

end

section

local notation "InputB" => approximationByTUBlocks_aux_instance (fun _ ↦ True)
local notation "TaskB" => approximationByTUBlocks_aux_task
local notation "StateB" => approximationByTUBlocks_aux_state
local notation "solB" => approximationByTUBlocks_aux_solution
local notation "firstB" => approximationByTUBlocks_aux_rootTask
local notation "childB" => approximationByTUBlocks_aux_child
local notation "recordB" => approximationByTUBlocks_aux_record
local notation "storeB" => approximationByTUBlocks_aux_store
local notation "loadB" => approximationByTUBlocks_aux_load
local notation "completeB" => approximationByTUBlocks_aux_complete
local notation "validB" => approximationByTUBlocks_aux_valid
local notation "walkB" => approximationByTUBlocks_aux_walk
local notation "readB" => approximationByTUBlocks_aux_read
local notation "compB" => ProgramBounds.ComputesProgram
local notation "outcomeB" => approximationByTUBlocks_aux_outcome

variable {Ω : Type} {E : Env Ω} {c₀ : ℕ} {i : Ω → InputB} {A : ∀ u, TaskB (i u)}

private theorem approximationByTUBlocks_aux_issue
    (step : approximationByTUBlocks_aux_stepProgram c₀)
    (pre : E.pre = fun _ _ ↦ True)
    (data : Act E (fun u ↦ start (comparisonInput (i u).Φ (i u).T)))
    (node : Act E (fun u ↦ recordB (A u))) :
    compB E (fun u ↦ outcomeB c₀ (A u)) := by
  have call := approximationByTUBlocks_aux_runNode (A := A) step pre data node
  refine ProgramBounds.recover (data.fst.pair node) call
    fun z ok F _ _ src ans ↦ ?_
  let L := fun u ↦ readB (A u).val (i u).L
  let V := fun u ↦ bin (readB (A u).val (row (i u).T))
  let terminal := fun u y ↦ approximationByTUBlocks_aux_output c₀ (L u) (V u) y
  let split := fun u y ↦ ∃ (X : Set (Fin (A u).val.size)) (a b : Bool),
    y = Value.pair (.vec (A u).val.size fun j ↦ .bit (decide (j ∈ X))) (.pair (.bit a) (.bit b)) ∧
    L u ≠ ⊥ ∧ ¬ Exact (L u) (V u) ∧ conn (V u) X ≤ 2 ∧ SplitChoice (L u) (V u) X a b
  have tag (u) : ∃ (b : Bool) (y : Value), z u = .pair (.bit b) y ∧
      (b = true → terminal u y) ∧ (b ≠ true → split u y) := by
    rcases ok u with ⟨y,eq,h⟩ | ⟨X,a,b,eq,h⟩
    · exact ⟨true,y,eq,fun _ ↦ h,fun ne ↦ (ne rfl).elim⟩
    · exact ⟨false,_,eq,by simp,fun _ ↦ ⟨X,a,b,rfl,h⟩⟩
  choose flag y eq stop more using tag
  let C := fun u ↦ flag u = true
  let D := fun u ↦ ¬ C u
  have reply := actCongr ans eq
  have test : Act F (fun u ↦ .bit (decide (C u))) := actCongr reply.fst fun u ↦ by simp [C]
  apply ProgramBounds.branch (C := C) test
  · exact approximationByTUBlocks_aux_emit (A := fun u : {u // C u} ↦ A u.val)
      (actOn src.fst C) (actOn src.snd C) (actOn reply.snd C) (fun u ↦ stop u.val u.property)
  choose X a b code nz bad order choice using fun u : {u // D u} ↦ more u.val u.property
  let left := fun u : {u // D u} ↦ childB (A u.val) (X u) (a u)
  let right := fun u : {u // D u} ↦ childB (A u.val) (X u)ᶜ (b u)
  have result : Act (F.on D) (fun u ↦ approximationByTUBlocks_aux_store (i := i u.val) ([left u,right u],[])) := by
    refine mapAct (actOn src.fst D)
      ((actOn src.snd D).pair (actCongr (actOn reply.snd D) code)) fun G input ↦ ?_
    have mask := input.snd.fst
    let Y := fun u ↦ (X u)ᶜ
    have comp : SP G (fun u ↦ .vec (A u.val).val.size fun j ↦ .bit (@decide (j ∈ Y u) (Classical.propDecidable _))) := by
      refine mask.len.vec fun _ f j ↦ ?_
      refine ((mask.pull f).get (i := fun u ↦ u.2) j).neg.congr fun u ↦ congrArg Value.bit ?_
      exact decide_eq_decide.mpr Iff.rfl
    have l : SP G (fun u ↦ recordB (left u)) :=
      approximationByTUBlocks_aux_nextCode (E := G) (n := fun u ↦ (i u.val).n)
        (A := fun u ↦ (A u.val).val) (X := X)
        input.fst mask input.snd.snd.fst
    have r : SP G (fun u ↦ recordB (right u)) :=
      approximationByTUBlocks_aux_nextCode (E := G) (n := fun u ↦ (i u.val).n)
        (A := fun u ↦ (A u.val).val) (X := Y)
        input.fst comp input.snd.snd.snd
    exact ((l.singleton (e := fun _ ↦ recordB) (a := left)).append
      (r.singleton (e := fun _ ↦ recordB) (a := right))).both
        (Run.nil G (A := fun _ ↦ Value) (fun _ ↦ id))
  obtain ⟨p,h,w,exec,silent,time,bits,hw⟩ := approximationByTUBlocks_aux_value result
  exact ⟨p,h,w,exec,silent,time,bits,fun u ↦ ⟨([left u,right u],[]),
    approximationByTUBlocks_aux_expand c₀ _ _ _ _ (nz u) (bad u) (order u) (choice u),hw u⟩⟩

end

section

local notation "InputB" => approximationByTUBlocks_aux_instance (fun _ ↦ True)
local notation "TaskB" => approximationByTUBlocks_aux_task
local notation "StateB" => approximationByTUBlocks_aux_state
local notation "solB" => approximationByTUBlocks_aux_solution
local notation "firstB" => approximationByTUBlocks_aux_rootTask
local notation "childB" => approximationByTUBlocks_aux_child
local notation "recordB" => approximationByTUBlocks_aux_record
local notation "storeB" => approximationByTUBlocks_aux_store
local notation "loadB" => approximationByTUBlocks_aux_load
local notation "completeB" => approximationByTUBlocks_aux_complete
local notation "validB" => approximationByTUBlocks_aux_valid
local notation "walkB" => approximationByTUBlocks_aux_walk
local notation "compB" => ProgramBounds.ComputesProgram

private def approximationByTUBlocks_aux_source (i : InputB) :=
  start (comparisonInput i.Φ i.T)

private def approximationByTUBlocks_aux_scale (i : InputB) :=
  i.n + i.r + i.s + (approximationByTUBlocks_aux_source i).width

local notation "sourceB" => approximationByTUBlocks_aux_source
local notation "scaleB" => approximationByTUBlocks_aux_scale

private theorem approximationByTUBlocks_aux_inputBounds :
    Time scaleB (fun i ↦ i.n) ∧ Time scaleB (fun i ↦ (sourceB i).words) ∧
    Time scaleB (fun i ↦ (sourceB i).width) := by
  have d : Time scaleB (fun i ↦ i.n + i.r + i.s) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  obtain ⟨a,h⟩ := (approximationByTUBlocks_aux_words (P := fun _ ↦ True)).bound
  exact ⟨d.mono fun i ↦ by omega,((d.add (.const 2)).pow a).mono h,
    Small.base.mono fun _ ↦ Nat.le_add_left ..⟩

private def approximationByTUBlocks_aux_data {i : InputB} (A : TaskB i) :=
  Value.pair (comparisonInput i.Φ i.T) (recordB A)

private def approximationByTUBlocks_aux_available (P : ∀ i : InputB, TaskB i → StateB i) :=
  ∃ (q : Program) (d e : ℕ), ∀ (i : InputB) (A : TaskB i),
    StrongRun q d e (scaleB i) (approximationByTUBlocks_aux_data A) (fun z ↦ z = storeB (P i A))

private theorem approximationByTUBlocks_aux_plan {c₀ : ℕ}
    (step : approximationByTUBlocks_aux_stepProgram c₀) :
    ∃ (P : ∀ i : InputB, TaskB i → StateB i) (w : InputB → ℕ),
      (∀ i a, validB c₀ a (P i a)) ∧ Time scaleB w ∧
      (∀ i a, (storeB (P i a)).words ≤ w i ∧ (storeB (P i a)).width ≤ w i) ∧
      approximationByTUBlocks_aux_available P := by
  let Ω := Σ i : InputB, TaskB i
  let N := fun u : Ω ↦ scaleB u.1
  let src := fun u : Ω ↦ start (approximationByTUBlocks_aux_data u.2)
  obtain ⟨n,x,y⟩ := approximationByTUBlocks_aux_inputBounds
  have len := (n.pull (fun u : Ω ↦ u.1))
  have sizes : Time N (fun u ↦ (recordB u.2).words) :=
    (((len.mul len).add ((Small.const 3).mul len)).add (.const 3)).mono
      fun u ↦ (approximationByTUBlocks_aux_nodeCost u.2.val).2.1
  have words : Time N (fun u ↦ (src u).words) := by
    refine (((x.pull Sigma.fst).add sizes).add (.const 1)).mono fun u ↦ ?_
    simp only [src,approximationByTUBlocks_aux_source,approximationByTUBlocks_aux_data,
      start,Value.words]
    omega
  have width : Time N (fun u ↦ (src u).width) := by
    refine (y.pull Sigma.fst).mono fun u ↦ ?_
    simp [src,approximationByTUBlocks_aux_source,approximationByTUBlocks_aux_data,start,
      Value.width,approximationByTUBlocks_aux_record,(approximationByTUBlocks_aux_nodeCost u.2.val).2.2]
  let E : Env Ω := ⟨fun _ ↦ silent,N,src,fun _ _ ↦ True,words,width⟩
  have input : Act E src := Act.arg _ rfl
  obtain ⟨q,t,z,exec,silent,time,bits,ok⟩ := approximationByTUBlocks_aux_issue
    (i := fun u : Ω ↦ u.1) (A := fun u ↦ u.2) step (E := E) rfl
    (input.fst.pair input.snd.fst) input.snd.snd
  choose S valid eq using ok
  obtain ⟨d,hd⟩ := Time.bound (N := N) time
  obtain ⟨e,he⟩ := Time.bound (N := N) (x := fun u ↦ (t u).bits) bits
  have h : Time scaleB (fun i ↦ scaleB i + 2) := Small.base.add (.const 2)
  refine ⟨fun i a ↦ S ⟨i,a⟩,_,fun i a ↦ valid ⟨i,a⟩,(h.pow d).max (h.pow e),?_,q,d,e,?_⟩
  · intro i a
    let u : Ω := ⟨i,a⟩
    have bounds := (ProgramBounds.execSize (exec u)).2.2
    rw [eq u] at bounds
    exact ⟨bounds.1.trans ((hd u).trans (le_max_left ..)),
      bounds.2.trans ((he u).trans (le_max_right ..))⟩
  · intro i a
    let u : Ω := ⟨i,a⟩
    exact ⟨t u,z u,exec u,silent u,hd u,(he u).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) _) _),eq u⟩

end

section

local notation "InputB" => approximationByTUBlocks_aux_instance (fun _ ↦ True)
local notation "TaskB" => approximationByTUBlocks_aux_task
local notation "StateB" => approximationByTUBlocks_aux_state
local notation "solB" => approximationByTUBlocks_aux_solution
local notation "firstB" => approximationByTUBlocks_aux_rootTask
local notation "childB" => approximationByTUBlocks_aux_child
local notation "recordB" => approximationByTUBlocks_aux_record
local notation "storeB" => approximationByTUBlocks_aux_store
local notation "loadB" => approximationByTUBlocks_aux_load
local notation "completeB" => approximationByTUBlocks_aux_complete
local notation "validB" => approximationByTUBlocks_aux_valid
local notation "walkB" => approximationByTUBlocks_aux_walk
local notation "compB" => ProgramBounds.ComputesProgram
local notation "sourceB" => approximationByTUBlocks_aux_source
local notation "scaleB" => approximationByTUBlocks_aux_scale
local notation "advanceB" => approximationByTUBlocks_aux_advance

variable {Ω : Type} {E : Env Ω} {i : Ω → InputB}
  {P : ∀ i : InputB, TaskB i → StateB i}

private theorem approximationByTUBlocks_aux_tail {τ : Ω → Type} {enc : ∀ u, τ u → Value}
    {head : ∀ u, τ u} {tail : ∀ u, List (τ u)}
    (stack : SP E (fun u ↦ .list (enc u) (head u :: tail u))) :
    SP E (fun u ↦ .list (enc u) (tail u)) := by
  have length : SP E (fun u ↦ .idx (tail u).length) :=
    (stack.len.sub (Run.one E)).congr fun u ↦ by simp
  refine length.vec fun G f j ↦ ?_
  exact (stack.pull f).listGet (i := fun u ↦ u.2.succ) (j.add (Run.one G))

private theorem approximationByTUBlocks_aux_process
    {a : ∀ u, TaskB (i u)} {as : ∀ u, List (TaskB (i u))} {ys : Ω → List Value}
    (plan : approximationByTUBlocks_aux_available P)
    (dim : Time E.N (fun u ↦ scaleB (i u)))
    (src : Act E (fun u ↦ sourceB (i u)))
    (state : Act E (fun u ↦ approximationByTUBlocks_aux_store (i := i u) (a u :: as u,ys u))) :
    compB E (fun u y ↦ y = storeB (advanceB (P (i u)) (a u :: as u,ys u))) := by
  obtain ⟨q,d,e,run⟩ := plan
  have head : Act E (fun u ↦ recordB (a u)) := by
    refine mapAct src.fst state.fst fun G stack ↦ ?_
    exact stack.listGet (i := fun _ ↦ ⟨0, by simp⟩) (Run.zero G)
  have call := ProgramBounds.call (q := q) (d := d) (e := e)
    (x := fun u ↦ approximationByTUBlocks_aux_data (a u))
    (src.fst.pair (src.snd.pair head)) dim (fun u ↦ run (i u) (a u))
  refine ProgramBounds.recover (src.fst.pair state) call
    fun z ok F _ _ old out ↦ approximationByTUBlocks_aux_value ?_
  refine mapAct old.fst (old.snd.pair (actCongr out ok)) fun G v ↦ ?_
  have tail := approximationByTUBlocks_aux_tail (τ := fun u ↦ TaskB (i u))
    (enc := fun _ ↦ recordB) (head := a) (tail := as) v.fst.fst
  exact (v.snd.fst.append tail).both (v.fst.snd.append v.snd.snd)

private theorem approximationByTUBlocks_aux_iteration {S : ∀ u, StateB (i u)}
    (plan : approximationByTUBlocks_aux_available P)
    (dim : Time E.N (fun u ↦ scaleB (i u)))
    (src : Act E (fun u ↦ sourceB (i u))) (state : Act E (fun u ↦ storeB (S u))) :
    compB E (fun u y ↦ y = storeB (advanceB (P (i u)) (S u))) := by
  let C := fun u ↦ (S u).1 = []
  have test : Act E (fun u ↦ .bit (decide (C u))) := by
    refine mapAct src.fst state.fst fun _ stack ↦ ?_
    exact (stack.len.eq (Run.zero _)).iff fun _ ↦ List.length_eq_zero_iff
  apply ProgramBounds.branch (C := C) test
  · apply approximationByTUBlocks_aux_value
    refine actCongr (actOn state C) fun u ↦ ?_
    have eq : S u.val = ([], (S u.val).2) := Prod.ext u.property rfl
    rw [eq]
    rfl
  · let D := fun u ↦ ¬ C u
    choose a as eq using fun u : {u // D u} ↦ List.exists_cons_of_ne_nil u.property
    have hs (u : {u // D u}) : S u.val = (a u :: as u, (S u.val).2) := Prod.ext (eq u) rfl
    have call := approximationByTUBlocks_aux_process (i := fun u : {u // D u} ↦ i u.val)
      (a := a) (as := as) (ys := fun u ↦ (S u.val).2) plan (E := E.on D)
      (dim.pull Subtype.val) (actOn src D) (actCongr (actOn state D) fun u ↦ congrArg
        approximationByTUBlocks_aux_store (hs u))
    obtain ⟨q,t,y,exec,silent,time,bits,h⟩ := call
    refine ⟨q,t,y,exec,silent,time,bits,fun u ↦ ?_⟩
    change y u = storeB (advanceB (P (i u.val)) (S u.val))
    rw [hs u]
    exact h u

end

private def approximationByTUBlocks_aux_recursion (c₀ : ℕ) : Prop :=
  approximationByTUBlocks_aux_stepProgram c₀ →
  ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ),
    IntegralBasis Φ L → TU T → BitRun q d e (n + r + s) (comparisonInput Φ T)
      (approximationByTUBlocks_aux_output c₀ L (row₂ T))

section

local notation "InputB" => approximationByTUBlocks_aux_instance (fun _ ↦ True)
local notation "TaskB" => approximationByTUBlocks_aux_task
local notation "StateB" => approximationByTUBlocks_aux_state
local notation "solB" => approximationByTUBlocks_aux_solution
local notation "firstB" => approximationByTUBlocks_aux_rootTask
local notation "childB" => approximationByTUBlocks_aux_child
local notation "recordB" => approximationByTUBlocks_aux_record
local notation "storeB" => approximationByTUBlocks_aux_store
local notation "loadB" => approximationByTUBlocks_aux_load
local notation "completeB" => approximationByTUBlocks_aux_complete
local notation "validB" => approximationByTUBlocks_aux_valid
local notation "walkB" => approximationByTUBlocks_aux_walk
local notation "compB" => ProgramBounds.ComputesProgram
local notation "sourceB" => approximationByTUBlocks_aux_source
local notation "scaleB" => approximationByTUBlocks_aux_scale

private def approximationByTUBlocks_aux_env : Env InputB :=
  ⟨fun _ ↦ silent,scaleB,sourceB,fun _ _ ↦ True,
    approximationByTUBlocks_aux_inputBounds.2.1,approximationByTUBlocks_aux_inputBounds.2.2⟩

local notation "envB" => approximationByTUBlocks_aux_env

private theorem approximationByTUBlocks_aux_initial (P : ∀ i : InputB, TaskB i → StateB i) :
    Act envB (fun i ↦ .idx (2*i.n+1)) ∧
    Act envB (fun i ↦ storeB (walkB (P i) 0)) := by
  have data : Act envB sourceB := Act.arg _ rfl
  have n : Act envB (fun i ↦ .idx i.n) := data.snd.fst.len
  constructor
  · refine mapAct data.fst n fun F d ↦ ?_
    exact ((d.add d).add (Run.one F)).congr fun i ↦ by rw [two_mul]
  · refine mapAct data.fst n fun F d ↦ ?_
    have labels : SP F (fun i ↦ .vec i.n fun j ↦ .idx j.val) := d.vec fun _ _ j ↦ j
    have masks : SP F (fun i ↦ .vec i.n fun j ↦
        .bit (decide (j ∈ (firstB i).val.free))) := by
      refine d.vec fun G _ _ ↦ (Run.yes G).congr fun u ↦ ?_
      refine congrArg Value.bit (Eq.symm (decide_eq_true ?_))
      exact Set.mem_univ _
    have root : SP F (fun i ↦ recordB (firstB i)) := labels.both masks
    exact (root.singleton (a := fun i ↦ firstB i) (e := fun _ ↦ recordB)).both
      (Run.nil F (A := fun _ ↦ Value) (fun _ ↦ id))

private theorem approximationByTUBlocks_aux_loop {c₀ : ℕ}
    (P : ∀ i : InputB, TaskB i → StateB i) (w : InputB → ℕ)
    (ok : ∀ i a, validB c₀ a (P i a)) (hw : Time scaleB w)
    (out : ∀ i a, (storeB (P i a)).words ≤ w i ∧ (storeB (P i a)).width ≤ w i)
    (plan : approximationByTUBlocks_aux_available P) :
    compB envB (fun i y ↦ y = storeB (walkB (P i) (2*i.n+1))) := by
  let m := fun i : InputB ↦ 2*i.n+1
  let f := fun (i : InputB) t ↦ storeB (walkB (P i) t)
  obtain ⟨n,x,y⟩ := approximationByTUBlocks_aux_inputBounds
  have len : Time scaleB m := ((Small.const 2).mul n).add (.const 1)
  let N := fun u : Steps m ↦ scaleB u.1
  let src := fun u : Steps m ↦ (sourceB u.1).pair (.pair (.idx u.2.val) (f u.1 u.2.val))
  have state (u : Steps m) :=
    approximationByTUBlocks_aux_storage (P u.1) (ok u.1) (out u.1) u.2.val u.2.isLt.le
  have words : Time N (fun u ↦ (f u.1 u.2.val).words) := by
    have slots := ((len.mul (((n.mul n).add ((Small.const 3).mul n)).add (.const 3))).add
      len).add (.const 1)
    have acc := ((((len.mul hw).mul hw).add (len.mul hw)).add (.const 1))
    exact (((slots.add acc).add (.const 1)).pull Sigma.fst).mono fun u ↦ (state u).1
  have width : Time N (fun u ↦ (f u.1 u.2.val).width) :=
    (hw.pull Sigma.fst).mono fun u ↦ (state u).2
  have idx : Time N (fun u ↦ (Value.idx u.2.val).words) :=
    (len.pull Sigma.fst).mono fun u ↦ u.2.isLt
  let E : Env (Steps m) := ⟨fun _ ↦ silent,N,src,fun _ _ ↦ True,
    ((x.pull Sigma.fst).add ((idx.add words).add (.const 1))).add (.const 1),
    (y.pull Sigma.fst).max ((Small.const 0).max width)⟩
  have data : Act E src := Act.arg _ rfl
  obtain ⟨r,c,z,exec,nc,tc,bc,eq⟩ := approximationByTUBlocks_aux_iteration (E := E)
    (i := fun u ↦ u.1) (S := fun u ↦ walkB (P u.1) u.2.val)
    plan Small.base data.fst data.snd.snd
  obtain ⟨⟨p,a,ha,ta,ba⟩,⟨q,b,hb,tb,bb⟩⟩ := approximationByTUBlocks_aux_initial P
  have time := (Small.sum (f := fun i j ↦ (c ⟨i,j⟩).time) tc len).add ((len.add (.const 1)).pow 2)
  have bits := Small.sup (P := approximationByTUBlocks_aux_env.pre) (N := scaleB) (f := fun i j ↦ (c ⟨i,j⟩).bits) bc
  refine ⟨.loop (.code p) (.code q) r, fun i ↦ (a i).join ((b i).join (.many fun j ↦ c ⟨i,j⟩)),
    fun i ↦ f i (m i),fun i ↦ .loop (y := f i) (.code (ha i)) (.code (hb i)) (fun j ↦ ?_),?_,
    (ta.add ((tb.add time).add (.const 1))).add (.const 1),ba.max (bb.max bits),fun _ ↦ rfl⟩
  · have h := exec ⟨i,j⟩
    rw [eq] at h
    exact h
  · intro i
    simp [Cost.join,Cost.many,(Seed.Integral.noCalls (ha i)).1,
      (Seed.Integral.noCalls (hb i)).1,nc]

theorem approximationByTUBlocks_aux_recurse (c₀ : ℕ) :
    approximationByTUBlocks_aux_recursion c₀ := by
  intro step
  obtain ⟨P,w,valid,bound,out,plan⟩ := approximationByTUBlocks_aux_plan step
  have loop := approximationByTUBlocks_aux_loop P w valid bound out plan
  have data : Act envB sourceB := Act.arg _ rfl
  have proc : compB envB (fun i ↦ approximationByTUBlocks_aux_output c₀ i.L (row₂ i.T)) := by
    refine ProgramBounds.recover data loop fun z ok F _ _ _ ans ↦ ?_
    obtain ⟨q,t,y,exec,h,time,bits,eq⟩ := approximationByTUBlocks_aux_value (actCongr ans ok).snd
    refine ⟨q,t,y,exec,h,time,bits,fun i ↦ ?_⟩
    rw [eq i]
    exact approximationByTUBlocks_aux_finished (P i) (valid i)
  obtain ⟨q,t,y,exec,h,time,bits,ok⟩ := proc
  obtain ⟨d,hd⟩ := time.bound
  obtain ⟨e,he⟩ := Time.bound (N := scaleB) (x := fun i ↦ (t i).bits) bits
  refine ⟨q,d,e,?_⟩
  intro n r s L Φ T basis tu
  let i : InputB := ⟨n,r,s,L,Φ,T,basis,tu,trivial⟩
  exact ⟨t i,y i,exec i,h i,hd i,he i,ok i⟩

end

/-! ## Absorbing ports at a graphic center -/

section

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
    {D : ∀ i, Ports (n i) (k i)} {H : ∀ i, Graph (D i).Center}
    {j : ∀ i, Fin (k i)} {u v : ∀ i, Fin (H i).vertices}

def approximationByTUBlocks_aux_ends {Y : Type} (G : Graph Y) (e : Y) :=
  Value.pair (.idx (G.left e).val) (.idx (G.right e).val)

private theorem approximationByTUBlocks_aux_pairTest {m : Ω → ℕ}
    {x y a b : ∀ i, Fin (m i)}
    (pair : SP E (fun i ↦ .pair (.idx (x i).val) (.idx (y i).val)))
    (left : SP E (fun i ↦ .idx (a i).val)) (right : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .bit (decide ((x i = a i ∧ y i = b i) ∨ (x i = b i ∧ y i = a i)))) :=
  ((pair.fst.eqFin left).conj (pair.snd.eqFin right)).disj
    ((pair.fst.eqFin right).conj (pair.snd.eqFin left))

private theorem approximationByTUBlocks_aux_arcTest
    (mask : SP E (fun i ↦ .vec (n i) fun x ↦ .bit (decide (x ∈ (D i).E₀))))
    (data : SP E (fun i ↦ (D i).centerData (approximationByTUBlocks_aux_ends (H i))))
    (branch : SP E (fun i ↦ .idx (j i).val))
    (src : SP E (fun i ↦ .idx (u i).val)) (dst : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide ((u i,v i) ∈
      approximationByTUBlocks_aux_edges (D i) (H i) (j i)))) := by
  let p := fun i ↦ (D i).E₀.toFinset.card
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (D i).E₀
  have set : SP E (fun i ↦ .mask (D i).E₀.toFinset) := mask.congr fun _ ↦ by simp [Value.mask]
  have entry : SP E (fun i ↦ .bit (decide (∃ x : Fin (p i),
      approximationByTUBlocks_aux_joins (D i) (H i) (.inl (e i x)) (u i) (v i)))) := by
    have ids := set.orderedIndices (r := p) fun _ ↦ rfl
    refine ids.len.any fun F l a ↦ ?_
    have key := (ids.pull l).get (i := fun i ↦ i.2) a
    have ends : SP F (fun i ↦ approximationByTUBlocks_aux_ends (H i.1) (.inl (e i.1 i.2))) := by
      refine ((data.fst.pull l).get (i := fun i ↦ (e i.1 i.2).val) key).congr fun i ↦ ?_
      rw [dite_eq_left (e i.1 i.2).property]
    exact (approximationByTUBlocks_aux_pairTest (x := fun i : Steps p ↦
      (H i.1).left (.inl (e i.1 i.2))) (y := fun i ↦ (H i.1).right (.inl (e i.1 i.2)))
        ends (src.pull l) (dst.pull l)).iff fun _ ↦ Iff.rfl
  have port : SP E (fun i ↦ .bit (decide (∃ l, l ≠ j i ∧ ∃ a,
      approximationByTUBlocks_aux_joins (D i) (H i) ((D i).port l a) (u i) (v i)))) := by
    refine data.snd.len.any fun F l b ↦ ?_
    have ports := (data.snd.pull l).get (i := fun i ↦ i.2) b
    refine ((b.eqFin (branch.pull l)).neg).conj (Q := fun _ _ ↦ True)
      (ports.len.any (R := fun i a ↦ approximationByTUBlocks_aux_joins (D i.1) (H i.1)
        ((D i.1).port i.2 a) (u i.1) (v i.1)) ?_)
    intro G f a
    have ends := (ports.pull f).get (i := fun i ↦ i.2) a
    exact (approximationByTUBlocks_aux_pairTest ends (src.pull (f.trans l))
      (dst.pull (f.trans l))).iff fun _ ↦ Iff.rfl
  refine (entry.disj port).iff fun i ↦ ?_
  rw [approximationByTUBlocks_aux_edges,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro (⟨x,hx⟩ | ⟨b,hb,a,ha⟩)
    · exact ⟨_,by simp [Ports.port],hx⟩
    · exact ⟨_,by rintro ⟨_,eq⟩; exact hb (congrArg Sigma.fst (Sum.inr.inj eq)).symm,ha⟩
  · rintro ⟨x|⟨b,a⟩,h,w⟩
    · exact .inl ⟨(e i).symm x,by rwa [Equiv.apply_symm_apply]⟩
    · exact .inr ⟨b,by rintro rfl; exact h ⟨a,rfl⟩,a,w⟩

private theorem approximationByTUBlocks_aux_keepCode
    (size : SP E (fun i ↦ .idx (H i).vertices))
    (mask : SP E (fun i ↦ .vec (n i) fun x ↦ .bit (decide (x ∈ (D i).E₀))))
    (data : SP E (fun i ↦ (D i).centerData (approximationByTUBlocks_aux_ends (H i))))
    (branch : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (approximationByTUBlocks_aux_kept (D i) (H i) (j i))) := by
  let edges := fun i ↦ approximationByTUBlocks_aux_edges (D i) (H i) (j i)
  let m := fun i ↦ (H i).vertices
  have arcs : SP E (fun i ↦ (Stable.Numbering.fin (m i)).edges (edges i)) := by
    refine size.vec fun _ f a ↦ (size.pull f).vec fun _ g b ↦ ?_
    refine (approximationByTUBlocks_aux_arcTest
      (D := fun i : Steps (fun u : Steps m ↦ m u.1) ↦ D i.1.1)
      (H := fun i ↦ H i.1.1) (u := fun i ↦ i.1.2) (v := fun i ↦ i.2) (j := fun i ↦ j i.1.1)
      (mask.pull (g.trans f)) (data.pull (g.trans f)) (branch.pull (g.trans f)) (a.pull g) b).congr fun i ↦ congrArg Value.bit ?_
    exact decide_eq_decide.mpr Iff.rfl
  have ends := data.snd.get (i := j) branch
  let p := fun i ↦ (D i).p (j i)
  refine ends.len.vec fun _ f a ↦ ?_
  have pair := (ends.pull f).get (i := fun i ↦ i.2) a
  have reach := Stable.Numbering.canReachCode
    (L := fun i : Steps p ↦ Stable.Numbering.fin (m i.1)) (D := fun i ↦ edges i.1)
    (s := fun i ↦ (H i.1).left ((D i.1).port (j i.1) i.2))
    (t := fun i ↦ (H i.1).right ((D i.1).port (j i.1) i.2))
    (arcs.pull f) pair.fst pair.snd
  refine reach.iff fun i ↦ ?_
  rw [approximationByTUBlocks_aux_kept,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact approximationByTUBlocks_aux_canKeep (D i.1) (H i.1) (j i.1) i.2

private theorem approximationByTUBlocks_aux_numberPorts
    (size : SP E (fun i ↦ .idx (H i).vertices))
    (mask : SP E (fun i ↦ .vec (n i) fun x ↦ .bit (decide (x ∈ (D i).E₀))))
    (data : SP E (fun i ↦ (D i).centerData (approximationByTUBlocks_aux_ends (H i)))) :
    SP E (fun i ↦ .vec (k i) fun j ↦ .indices fun a ↦
      ((approximationByTUBlocks_aux_retained (D i) (H i)).keep j a).val) := by
  refine data.snd.len.vec fun _ f j ↦ ?_
  have bits := approximationByTUBlocks_aux_keepCode
    (D := fun i : Steps k ↦ D i.1) (H := fun i ↦ H i.1) (j := fun i ↦ i.2)
    (size.pull f) (mask.pull f) (data.pull f) j
  exact bits.orderedIndices (r := fun i ↦
    (approximationByTUBlocks_aux_kept (D i.1) (H i.1) i.2).card) fun _ ↦ rfl

end

section

theorem approximationByTUBlocks_aux_even (x : Fin 3 → ZMod 2) :
    x ∈ allowed 3 ↔ ∑ i, x i = 0 := by
  simp [allowed,LinearMap.mem_ker,LinearMap.sum_apply]

private theorem approximationByTUBlocks_aux_portSizes {p r : ℕ}
    (hp : p = 0 ∨ p = 1 ∨ p = 3)
    (e : Fin r ↪ Fin p) (C : Set (Fin p → ZMod 2)) (sub : C ⊆ allowed p)
    (eq : Set.range e = {a | ∀ z ∈ C, z a = 0}) :
    (r = 0 ∨ r = 1 ∨ r = 3) ∧ (allowed p).map (read _ e) = allowed r := by
  have le : r ≤ p := by simpa using Fintype.card_le_of_embedding e
  have ne : r ≠ 2 := by
    rintro rfl
    have p3 : p = 3 := by omega
    subst p
    have vanish (a) (x) (hx : x ∈ C) : x (e a) = 0 := by
      have h : e a ∈ Set.range e := ⟨_,rfl⟩
      rw [eq] at h
      exact h x hx
    have surj : Function.Surjective e := by
      intro i
      change i ∈ Set.range e
      rw [eq]
      intro x hx
      by_cases h : i ∈ Set.range e
      · obtain ⟨a,rfl⟩ := h
        exact vanish a x hx
      have single := (approximationByTUBlocks_aux_even x).mp (sub hx)
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ n ↦ ?_)] at single
      · exact single
      have cover : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ c → d = a ∨ d = b :=
        by decide
      rcases cover (e 0) (e 1) i j (e.injective.ne (by decide))
        (fun z ↦ h ⟨0,z.symm⟩) (fun z ↦ h ⟨1,z.symm⟩) n with rfl | rfl
      · exact vanish 0 x hx
      · exact vanish 1 x hx
    have := Fintype.card_le_of_surjective e surj
    simp at this
  have choices : r = 0 ∨ r = 1 ∨ r = 3 := by omega
  refine ⟨choices,?_⟩
  rcases choices with rfl | rfl | rfl
  · exact Subsingleton.elim _ _
  · refine le_antisymm (by simp [allowed]) fun y _ ↦ ?_
    rcases hp with h | rfl | rfl
    · omega
    · exact ⟨fun _ ↦ y 0,by simp [allowed],funext fun i ↦ by rw [Fin.eq_zero i]; rfl⟩
    · obtain ⟨j,hj⟩ := exists_ne (e 0)
      let x := fun i ↦ (if i = e 0 then y 0 else 0) - if i = j then y 0 else 0
      refine ⟨x,(approximationByTUBlocks_aux_even _).mpr ?_,?_⟩
      · simp [x,Finset.sum_sub_distrib]
      · funext i
        rw [Fin.eq_zero i]
        change x (e 0) = y 0
        simp [x,hj.symm]
  · have p3 : p = 3 := by omega
    subst p
    let f := Equiv.ofBijective e
      ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,rfl⟩)
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (approximationByTUBlocks_aux_even _).mpr ((f.sum_comp z).trans
        ((approximationByTUBlocks_aux_even _).mp hz))
    · intro hx
      refine ⟨x ∘ f.symm,(approximationByTUBlocks_aux_even _).mpr
        ((f.symm.sum_comp x).trans ((approximationByTUBlocks_aux_even _).mp hx)),?_⟩
      exact funext fun i ↦ congrArg x (f.symm_apply_apply i)

end

section

variable {n k : ℕ} {D : Ports n k} (H : Graph D.Center) (P : D.Retained H.cut)

private def approximationByTUBlocks_aux_shrink : Graph P.reduced.Center :=
  let e : P.reduced.Center → D.Center := Sum.map id (fun a ↦ ⟨a.1,P.keep a.1 a.2⟩)
  ⟨H.vertices,H.left ∘ e,H.right ∘ e⟩

private theorem approximationByTUBlocks_aux_shrinkCut :
    (approximationByTUBlocks_aux_shrink H P).cut = P.center := by
  let B : Matrix (Fin H.vertices) D.Center ℤ := Matrix.of fun u f ↦
    (if H.left f = u then 1 else 0) + if H.right f = u then 1 else 0
  let e : P.reduced.Center → D.Center := Sum.map id (fun a ↦ ⟨a.1,P.keep a.1 a.2⟩)
  exact Replication.span_read (K := ZMod 2) B e

private theorem approximationByTUBlocks_aux_shrinkEdges
    (h : D.PortEdges H) (bound : ∀ j, D.p j = 0 ∨ D.p j = 1 ∨ D.p j = 3) :
    P.reduced.PortEdges (approximationByTUBlocks_aux_shrink H P) := by
  intro j
  refine ⟨fun a ↦ (h j).1 (P.keep j a),fun eq ↦ ?_⟩
  change P.p j = 3 at eq
  have le : P.p j ≤ D.p j := by simpa using Fintype.card_le_of_embedding (P.keep j)
  have all : D.p j = 3 := by have := bound j; omega
  have bij : Function.Bijective (P.keep j) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(P.keep j).injective,by rw [Fintype.card_fin,Fintype.card_fin,eq,all]⟩
  obtain ⟨u,v,w,uv,vw,wu,range⟩ := (h j).2 all
  refine ⟨u,v,w,uv,vw,wu,?_⟩
  let f := fun a ↦ s(H.left (D.port j a), H.right (D.port j a))
  change Set.range (f ∘ P.keep j) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr bij.2,Set.image_univ]
  exact range

private theorem approximationByTUBlocks_aux_shrinkReadings {W : ∀ j, BinarySpace (D.Side j)}
    (h : D.Readings H.cut W) (j : Fin k) :
    (P.p j = 0 ∨ P.p j = 1 ∨ P.p j = 3) ∧ P.readings j = allowed (P.p j) := by
  refine approximationByTUBlocks_aux_portSizes (h j).1 (P.keep j)
    (D.absorbed H.cut j) ?_ (P.range j)
  rintro _ ⟨z,hz,_,rfl⟩
  rw [← (h j).2.2.2]
  exact ⟨z,hz,rfl⟩

private theorem approximationByTUBlocks_aux_shrunk {L : RationalSpace (Fin n)}
    {V : BinarySpace (Fin n)} {W : ∀ j, BinarySpace (D.Side j)}
    (h : D.GraphicCenter L V H W) :
    let R := approximationByTUBlocks_aux_retained D H
    let G := approximationByTUBlocks_aux_shrink H R
    R.reduced.GraphicCenter L V G (R.branch W) ∧
      R.reduced.PhysicalParts V (R.branch W) ∧ R.reduced.Extends G.cut (R.branch W) := by
  let R := approximationByTUBlocks_aux_retained D H
  obtain ⟨join,ports,parts,extend⟩ := approximationByTUBlocks_aux_reduce D h
  obtain ⟨bad,reg,part,order,exactB,edges,branches,readings,_⟩ := h
  have reduced : R.reduced.Readings R.center (R.branch W) := by
    intro j
    obtain ⟨size,allowed⟩ := approximationByTUBlocks_aux_shrinkReadings H R readings j
    exact ⟨size,(ports j).2.1.trans allowed,(ports j).2.2,(ports j).1.trans allowed⟩
  have eq := approximationByTUBlocks_aux_shrinkCut H R
  rw [← eq] at reduced
  refine ⟨⟨bad,reg,part,order,exactB,
    approximationByTUBlocks_aux_shrinkEdges H R edges (fun j ↦ (readings j).1),
    fun j ↦ Replication.regular (Sum.map id (R.keep j)) (branches j),reduced,?_⟩,parts,?_⟩
  · rw [approximationByTUBlocks_aux_shrinkCut]
    exact join
  · rw [approximationByTUBlocks_aux_shrinkCut]
    exact extend

end

section

variable {n k : ℕ} {D : Ports n k} {H : Graph D.Center}

private def approximationByTUBlocks_aux_sliceRows (P : D.Retained H.cut)
    (j : Fin k) {r : ℕ} (B : Matrix (Fin r) (D.Side j) ℤ) :
    Matrix (Fin r) (P.reduced.Side j) ℤ :=
  B.submatrix id (Sum.map id (P.keep j))

private theorem approximationByTUBlocks_aux_branchRows (P : D.Retained H.cut)
    {r : Fin k → ℕ} (B : ∀ j, Matrix (Fin (r j)) (D.Side j) ℤ) :
    (fun j ↦ row₂ (approximationByTUBlocks_aux_sliceRows P j (B j))) =
      P.branch (fun j ↦ row₂ (B j)) :=
  funext fun j ↦ Replication.span_read (K := ZMod 2) (B j) (Sum.map id (P.keep j))

private def approximationByTUBlocks_aux_keptInput (P : D.Retained H.cut) :=
  Value.vec k fun j ↦ .indices fun a ↦ (P.keep j a).val

end

section

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
    {D : ∀ i, Ports (n i) (k i)} {H : ∀ i, Graph (D i).Center}
    {P : ∀ i, (D i).Retained (H i).cut}

private theorem approximationByTUBlocks_aux_shrinkGraphCode
    (data : SP E (fun i ↦ (D i).centerData (approximationByTUBlocks_aux_ends (H i))))
    (ids : SP E (fun i ↦ approximationByTUBlocks_aux_keptInput (P i))) :
    SP E (fun i ↦ (P i).reduced.centerData (approximationByTUBlocks_aux_ends
      (approximationByTUBlocks_aux_shrink (H i) (P i)))) := by
  refine data.fst.both (Q := fun _ _ ↦ True) ?_
  refine ids.len.vec fun _ f j ↦ ?_
  have keep := (ids.pull f).get (i := fun i ↦ i.2) j
  have ends := (data.snd.pull f).get (i := fun i ↦ i.2) j
  exact keep.len.vec fun _ g a ↦ (ends.pull g).get
    (i := fun i ↦ (P i.1.1).keep i.1.2 i.2) ((keep.pull g).get (i := fun i ↦ i.2) a)

private theorem approximationByTUBlocks_aux_shrinkBranchCode
    {u r : ∀ i, Fin (k i) → ℕ}
    {B : ∀ i j, Matrix (Fin (r i j)) ((D i).Side j) ℤ}
    (data : SP E (fun i ↦ .vec (k i) fun j ↦ (D i).branchData j (u i j) (B i j)))
    (ids : SP E (fun i ↦ approximationByTUBlocks_aux_keptInput (P i))) :
    SP E (fun i ↦ .vec (k i) fun j ↦ (P i).reduced.branchData j (u i j)
      (approximationByTUBlocks_aux_sliceRows (P i) j (B i j))) := by
  refine ids.len.vec fun _ f j ↦ ?_
  have keep := (ids.pull f).get (i := fun i ↦ i.2) j
  have part := (data.pull f).get (i := fun i ↦ i.2) j
  refine part.fst.both (keep.len.both (Q := fun _ _ ↦ True) ?_)
  refine part.snd.snd.len.vec fun _ g t ↦ ?_
  have row := (part.snd.snd.pull g).get (i := fun i ↦ i.2) t
  refine row.fst.both (Q := fun _ _ ↦ True) ?_
  exact (keep.len.pull g).vec fun _ h a ↦ (row.snd.pull h).get
    (i := fun i ↦ (P i.1.1.1).keep i.1.1.2 i.2)
    ((keep.pull (h.trans g)).get (i := fun i ↦ i.2) a)

end

def approximationByTUBlocks_aux_target {n : ℕ} (c₀ : ℕ) (L : RationalSpace (Fin n))
    (V : BinarySpace (Fin n)) (z : Value) : Prop :=
  ∃ (S : TUBlocks n) (k : ℕ), S.EdgeForm ∧ S.linkGraph.PackingAtMost k ∧
    k ≤ 4 * c₀ * defect L V ∧ dist L (S.space false) ≤ k ∧ μ (S.space false) ≤ 2^k ∧
    ThreeRead.dyadic (S.space false) ∧ z = S.input

private def approximationByTUBlocks_aux_single (n : ℕ) (u : Bool) (z : Value) : Value :=
  .vec 1 fun _ ↦ .pair (.vec n fun j ↦ .idx j.val) (.pair (.bit u) z)

private theorem approximationByTUBlocks_aux_system {n c₀ : ℕ} {L : RationalSpace (Fin n)}
    {V : BinarySpace (Fin n)} {z : Value} (u : Bool)
    (bad : ¬ Exact (if u then dual L else L) (if u then dual V else V))
    (result : approximationByTUBlocks_aux_target c₀
      (if u then dual L else L) (if u then dual V else V) z) :
    approximationByTUBlocks_aux_output c₀ L V (approximationByTUBlocks_aux_single n u z) := by
  obtain ⟨S,k,form,pack,cost,close,cap,powers,rfl⟩ := result
  have pos : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    apply bad
    rw [approximationByTUBlocks_aux_exactIff]
    exact ⟨approximationByTUBlocks_aux_unit (V := V) (.inr (Subsingleton.elim _ _)),
      Subsingleton.elim _ _⟩
  let e : (Σ _ : Fin 1, Fin n) ≃ Fin n :=
    ⟨fun x ↦ x.2,fun j ↦ ⟨0,j⟩,by rintro ⟨i,j⟩; fin_cases i; rfl,fun _ ↦ rfl⟩
  let F : EdgeSum n := ⟨1,fun _ ↦ n,fun _ ↦ pos,e,fun _ ↦ S,fun _ ↦ u⟩
  refine ⟨S.space u,F,fun _ ↦ k,0,?_,⟨fun _ ↦ form,?_⟩,fun _ ↦ pack,rfl⟩
  · rw [show ∑ _ : Fin F.count, k = k by simp [F]]
    cases u
    · exact .graphic cost close cap powers
    · have eq : S.space true = dual (S.space false) := by
        let A := S.M.fromRows S.P
        change kernel A = Binary.dual (row A)
        ext x
        rw [kernel,Binary.mem_dual,LinearMap.mem_ker,mulVecLin_apply]
        constructor
        · intro h y hy
          induction hy using Submodule.span_induction with
          | mem y hy => obtain ⟨i,rfl⟩ := hy; exact congrFun h i
          | zero => exact zero_dotProduct _
          | add _ _ _ _ p q => rw [add_dotProduct,p,q,add_zero]
          | smul _ _ _ p => rw [smul_dotProduct,p,smul_zero]
        · exact fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
      rw [eq]
      exact approximationByTUBlocks_aux_returnDual cost close cap powers
  · intro x
    change x ∈ S.space u ↔ ∀ _ : Fin 1, x ∈ S.space u
    simp

private theorem approximationByTUBlocks_aux_wrap {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {L : ∀ i, RationalSpace (Fin (n i))} {V : ∀ i, BinarySpace (Fin (n i))} {c₀ : ℕ}
    {u : Ω → Bool}
    (seed : Act E (fun _ ↦ Seed.seed true))
    (size : Act E (fun i ↦ .idx (n i))) (use : Act E (fun i ↦ .bit (u i)))
    (bad : ∀ i, ¬ Exact (if u i then dual (L i) else L i) (if u i then dual (V i) else V i))
    (run : ProgramBounds.ComputesProgram E (fun i ↦ approximationByTUBlocks_aux_target c₀
      (if u i then dual (L i) else L i) (if u i then dual (V i) else V i))) :
    ProgramBounds.ComputesProgram E (fun i ↦ approximationByTUBlocks_aux_output c₀
      (L i) (V i)) := by
  refine ProgramBounds.recover (seed.pair (size.pair use)) run
    fun z ok F _ _ src ans ↦ ?_
  have output : Act F (fun i ↦ approximationByTUBlocks_aux_single (n i) (u i) (z i)) := by
    refine mapAct src.fst (src.snd.fst.pair (src.snd.snd.pair ans)) fun G data ↦ ?_
    have ids : SP G (fun i ↦ .vec (n i) fun j ↦ .idx j.val) := data.fst.vec fun _ _ j ↦ j
    exact (Run.one G).vec fun _ f _ ↦ (ids.both data.snd).pull f
  obtain ⟨p,t,y,exec,silent,time,bits,eq⟩ := approximationByTUBlocks_aux_value output
  refine ⟨p,t,y,exec,silent,time,bits,fun i ↦ ?_⟩
  rw [eq i]
  exact approximationByTUBlocks_aux_system (u i) (bad i) (ok i)

section

open private dualInput from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

private theorem approximationByTUBlocks_aux_orient {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {b : Ω → Bool}
    (seed : Act E (fun _ ↦ Seed.seed true)) (data : Act E (fun i ↦ OddPivot.input (A i)))
    (bit : Act E (fun i ↦ .bit (b i))) :
    ∃ (s : Ω → ℕ) (M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
      Act E (fun i ↦ OddPivot.input (M i)) ∧
      ∀ i, row (M i) = if b i then dual (row (A i)) else row (A i) := by
  obtain ⟨_,src⟩ := data.pair bit
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,fun i ↦ (OddPivot.input (A i)).pair (.bit (b i)),
    E.pre,src.out.1,src.out.2⟩
  obtain ⟨K,k,h⟩ := dualInput (H := A) (Run.arg F).fst
  let M := fun i ↦ if b i then (⟨n i,K i⟩ : Σ t, Matrix (Fin t) (Fin (n i)) ℤ)
    else ⟨r i,A i⟩
  have mat : SP F (fun i ↦ OddPivot.input (M i).2) := by
    refine ((Run.arg F).snd.holds.ite k (Run.arg F).fst).congr fun i ↦ ?_
    by_cases hb : b i = true
    · rw [show M i = ⟨n i,K i⟩ by simp [M,hb],ite_eq_left hb]
    · rw [show M i = ⟨r i,A i⟩ by simp [M,hb],ite_eq_right hb]
  obtain ⟨_,u⟩ := seed
  obtain ⟨_,prog⟩ := Seed.Integral.simulated (mat.integer (fun _ ↦ rfl))
  refine ⟨fun i ↦ (M i).1,fun i ↦ (M i).2,⟨_,(u.pair src).comp prog⟩,fun i ↦ ?_⟩
  change row (M i).2 = _
  by_cases hb : b i = true
  · rw [show M i = ⟨n i,K i⟩ by simp [M,hb],ite_eq_left hb]
    exact h i
  · rw [show M i = ⟨r i,A i⟩ by simp [M,hb],ite_eq_right hb]

end

def approximationByTUBlocks_aux_reducedProgram (c₀ : ℕ) : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} (D : ∀ i, Ports (n i) (k i))
    (L : ∀ i, RationalSpace (Fin (n i))) (V : ∀ i, BinarySpace (Fin (n i)))
    (H : ∀ i, Graph (D i).Center) (A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ)
    (m : ∀ i, Fin (k i) → ℕ) (B : ∀ i j, Matrix (Fin (m i j)) ((D i).Side j) ℤ)
    (u : ∀ i, Fin (k i) → ℕ),
    E.pre = (fun _ _ ↦ True) → (∀ i, row (A i) = L i) → (∀ i j, TU (B i j)) →
    (∀ i, let W := fun j ↦ row₂ (B i j)
          (D i).GraphicCenter (L i) (V i) (H i) W ∧ (D i).PhysicalParts (V i) W ∧
            (D i).Extends (H i).cut W) →
    Act E (fun _ ↦ Seed.seed true) → Act E (fun i ↦ OddPivot.input (A i)) →
    Act E (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i)) →
    Act E (fun i ↦ .idx (H i).vertices) →
    Act E (fun i ↦ (D i).centerData (approximationByTUBlocks_aux_ends (H i))) →
    Act E (fun i ↦ .vec (k i) fun j ↦ (D i).branchData j (u i j) (B i j)) →
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_target c₀ (L i) (V i))

theorem approximationByTUBlocks_aux_prepare {c₀ : ℕ}
    (body : approximationByTUBlocks_aux_reducedProgram c₀) :
    approximationByTUBlocks_aux_graphProgram c₀ := by
  intro Ω E n k r s D L Φ T m B u data pre _ basis tu ok input masks graph branches
  choose H b center eq using ok
  have info := actCongr graph eq
  have original := approximationByTUBlocks_aux_transpose (Φ := Φ) (T := T) input basis
  obtain ⟨t,A,code,repr⟩ := approximationByTUBlocks_aux_orient
    (A := fun i ↦ (Φ i)ᵀ) input.fst original.snd info.fst
  let P := fun i ↦ approximationByTUBlocks_aux_retained (D i) (H i)
  let G := fun i ↦ approximationByTUBlocks_aux_shrink (H i) (P i)
  let C := fun i j ↦ approximationByTUBlocks_aux_sliceRows (P i) j (B i j)
  have ids : Act E (fun i ↦ approximationByTUBlocks_aux_keptInput (P i)) :=
    mapAct input.fst (masks.fst.pair info.snd) fun _ x ↦
      approximationByTUBlocks_aux_numberPorts (D := D) (H := H) x.snd.fst x.fst x.snd.snd
  have centerData : Act E (fun i ↦ (P i).reduced.centerData
      (approximationByTUBlocks_aux_ends (G i))) :=
    mapAct input.fst (info.snd.snd.pair ids) fun _ x ↦
      approximationByTUBlocks_aux_shrinkGraphCode (D := D) (H := H) (P := P) x.fst x.snd
  have branchData : Act E (fun i ↦ .vec (k i) fun j ↦ (P i).reduced.branchData j (u i j)
      (C i j)) :=
    mapAct input.fst (branches.pair ids) fun _ x ↦
      approximationByTUBlocks_aux_shrinkBranchCode (D := D) (H := H) (P := P)
        (u := u) (B := B) x.fst x.snd
  apply approximationByTUBlocks_aux_wrap (L := L) (V := fun i ↦ row₂ (T i))
    (u := b) input.fst input.snd.fst.len info.fst (fun i ↦ (center i).1)
  refine body (fun i ↦ (P i).reduced) _ _ G A m C u pre ?_
    (fun i j ↦ (tu i j).submatrix _ _) ?_ input.fst code masks info.snd.fst centerData branchData
  · intro i
    have h : row (Φ i)ᵀ = L i := (basis i).2
    rw [repr i,h]
  · intro i
    have h := approximationByTUBlocks_aux_shrunk (H i) (center i)
    dsimp only
    rw [show (fun j ↦ row₂ (C i j)) = (P i).branch (fun j ↦ row₂ (B i j)) from
      approximationByTUBlocks_aux_branchRows (P i) (B i)]
    exact h

/-! ## Choosing branch charts with prescribed pivots -/

section

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

variable {n r s : ℕ}

/-- Prescribe a set of independent port coordinates when selecting pivots.
Surjectivity of the binary readings implies surjectivity over the rationals
because the restricted matrix is TU. -/
theorem approximationByTUBlocks_aux_pivots {B : Matrix (Fin r) (Fin n) ℤ}
    (tu : TU B) (g : Fin s → Fin n) (full : (row₂ B).map (read _ g) = ⊤)
    (hr : (overQ B)ᵀ.rank = r) :
    Set.range g ⊆ Set.range (IP.Greedy.order (overQ B)ᵀ (Finset.univ.image g) hr) := by
  let M := (overQ B)ᵀ
  let S := Finset.univ.image g
  let U := row (B.submatrix id g)
  have red : bin U = ⊤ :=
    (Binary.tu_lift (tu.submatrix id g)).2.trans
      ((Replication.span_read (K := ZMod 2) B g).trans full)
  have onto : U = ⊤ := by
    have h : finrank (ZMod 2) (bin U) = finrank (ZMod 2) (⊤ : BinarySpace (Fin s)) := by rw [red]
    rw [bin_eq,Saturation.finrank_modTwo,finrank_top,finrank_pi,Fintype.card_fin] at h
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_pi,Fintype.card_fin]; exact h)
  rw [(IP.Greedy.order_spec _ _ hr).1]
  rintro _ ⟨j,rfl⟩
  apply (IP.Greedy.extend_spec M S).1
  by_contra miss
  let y : Fin s → ℚ := Pi.single j 1
  have hy : y ∈ U := by rw [onto]; trivial
  change y ∈ Cap.rowSpace (B.submatrix id g) at hy
  rw [Cap.rowSpace_eq_range] at hy
  obtain ⟨v,hv⟩ := hy
  have heq (a : Fin s) : M (g a) ⬝ᵥ v = y a := congrFun hv a
  have mem : M (g j) ∈ IP.Greedy.span M (IP.Greedy.basis M S) := by
    rw [(IP.Greedy.basis_spec M S).2.2]
    exact IP.Greedy.subset_span M (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have vanish : M (g j) ⬝ᵥ v = 0 := by
    generalize M (g j) = w at mem ⊢
    induction mem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,hi,rfl⟩ := hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ((IP.Greedy.basis_spec M S).1 hi)
      rw [heq,show y = Pi.single j 1 from rfl,Pi.single_eq_of_ne (show a ≠ j by rintro rfl; exact miss hi)]
    | zero => exact zero_dotProduct _
    | add _ _ _ _ u w => rw [add_dotProduct,u,w,add_zero]
    | smul _ _ _ u => rw [smul_dotProduct,u,smul_zero]
  rw [heq,show y = Pi.single j 1 from rfl,Pi.single_eq_same] at vanish
  exact one_ne_zero vanish

theorem approximationByTUBlocks_aux_normal {B : Matrix (Fin r) (Fin n) ℤ}
    (tu : TU B) (hr : (overQ B)ᵀ.rank = r) (S : Finset (Fin n)) :
    let I := IP.Greedy.order (overQ B)ᵀ S hr
    OddPivot.valid B I ∧ ∃ C : Matrix (Fin r) (Fin n) ℤ,
      TUChart C I ∧ row₂ C = row₂ B ∧ OddPivot.chart B I = overQ C := by
  let I := IP.Greedy.order (overQ B)ᵀ S hr
  let M := OddPivot.chart B I
  have valid : OddPivot.valid B I := by
    rw [OddPivot.valid,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_col_iff_isUnit]
    exact (IP.Greedy.order_spec _ S hr).2
  have eq : M.submatrix id I = 1 := by
    unfold M
    rw [OddPivot.chart,submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr valid)
  have ind : LinearIndependent ℚ M.row := by
    apply LinearIndependent.of_comp (read ℚ I)
    change LinearIndependent ℚ (M.submatrix id I).row
    rw [eq,Matrix.linearIndependent_row_iff_isUnit]
    exact isUnit_one
  have span : Submodule.span ℚ (Set.range M.row) = row B := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change M.row i ∈ Cap.rowSpace B
      rw [Cap.rowSpace_eq_range]
      exact ⟨((overQ B).submatrix id I)⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
    · rw [finrank_span_eq_card ind,Fintype.card_fin]
      rw [rank_transpose,rank_eq_finrank_span_row] at hr
      exact hr.le
  have chart : Chart (row B) I Mᵀ := ⟨⟨ind,span⟩,by rw [← transpose_submatrix,eq,transpose_one]⟩
  have unit : μ (row B) = 1 :=
    le_antisymm (μ_le_iff.mpr (Binary.tu_lift tu).1) (Cap.rho_pos _)
  obtain ⟨C,hC,h⟩ := Saturation.integral_of_rational_tu
    ((spacesWithMuOne.1 (row B)).2.1.mp unit _ _ chart)
  have same : row C = row B := by
    change Submodule.span ℚ (Set.range ((C.map (Int.castRingHom ℚ)).row)) = _
    rwa [h]
  refine ⟨valid,C,⟨hC,?_⟩,?_,h.symm⟩
  · ext i j
    apply Int.cast_injective (α := ℚ)
    have val := congrFun (congrFun eq i) j
    rw [← h] at val
    simpa [Matrix.one_apply] using val
  · rw [← (show bin (row C) = row₂ C from (Binary.tu_lift hC).2),same]
    exact (Binary.tu_lift tu).2

end
end GroupOptimization.DeltaModularIP
end
