import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ExchangeProperty
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.BoxOptimizationOnWholeSpace.Domain

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

namespace boxOptimizationOnWholeSpace_aux_tables

open boxOptimizationOnWholeSpace_aux_program
open private GroupConstrainedIP.rankOrderMinorsRestriction_aux_tables
  from GroupOptimization.GroupConstrainedIP.RankOrderMinorsRestriction

variable {Ω : Type 1} {E : Env Ω}

/-- A single program reads the numbered addition table. The uniform
coefficient is obtained by taking the maximum over all tables of order
at most g, including relabellings. -/
private theorem invoke {g : ℕ} {n : Ω → ℕ} {s : Ω → ℕ}
    (L : ∀ i, GroupSFM.Labelling.{0} (n i)) {x : Ω → Value}
    {P : ∀ i, IP.Answer (n i) → Prop} {p : ICode} {d e : ℕ → ℕ}
    (run : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ, ∀ i,
      ((L i).G ≃+ G) → GroupConstrainedIP.Solves p (d (L i).m) (e (L i).m)
        (s i) (x i) (P i) C)
    (order : ∀ i, (L i).m ≤ g) (size : Time E.N s) (input : Fast E x) :
    Solves E (fun i ↦ Returns (P i)) := by
  let R := fun C (_ : ℕ) i ↦ GroupConstrainedIP.Solves p (d (L i).m) (e (L i).m)
    (s i) (x i) (P i) C
  have tables := GroupConstrainedIP.rankOrderMinorsRestriction_aux_tables L (R := R)
    (by
      rintro a b c h i le _ ⟨t,y,exec,calls,work,bits,ok⟩
      exact ⟨t,y,exec,calls,work.trans (Nat.mul_le_mul_right _ le),
        bits.trans (Nat.mul_le_mul_right _ le),ok⟩)
    (by
      intro G _ _
      obtain ⟨C,h⟩ := run G
      exact ⟨C,0,h⟩)
  choose C _ h using tables
  let k := (Finset.range (g+1)).sup fun j ↦ C j + d j + e j
  have cap i : C (L i).m ≤ k ∧ d (L i).m ≤ k ∧ e (L i).m ≤ k := by
    have hb : C (L i).m + d (L i).m + e (L i).m ≤ k :=
      Finset.le_sup (f := fun j ↦ C j + d j + e j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (order i)))
    omega
  choose t y exec calls time bits valid using fun i ↦ h (L i).m i rfl
  refine ⟨y,input.comp (p := .code p) (a := t) (fun i ↦ .code (exec i)) calls ?_ ?_,valid⟩
  · exact ((Small.const k).mul ((size.add (.const 2)).pow k)).mono fun i ↦
      (time i).trans (Nat.mul_le_mul (cap i).1 (Nat.pow_le_pow_right (by omega) (cap i).2.1))
  exact ((Small.const k).mul (((size.of_time.add input.fit.2).add (.const 2)).pow k)).mono
    fun i ↦ (bits i).trans (Nat.mul_le_mul (cap i).1
      (Nat.pow_le_pow_right (by omega) (cap i).2.2))

/-- Compute a fixed-trace entry with coordinate bounds using Corollary 5.4
of the group-constrained IP theorem, whose equality solver is Theorem 1.1. -/
private theorem fixed {I : Ω → InequalityIP.Trial}
    (tu : ∀ i, TU (I i).problem.A) (order : ∀ i, (I i).base.L.m ≤ g)
    (input : Fast E (fun i ↦ (I i).input)) :
    Solves E (fun i ↦ Returns (I i).problem.Correct) := by
  obtain ⟨p,d,e,_,_,solve⟩ := GroupConstrainedIP.inequalitiesAndCoordinateBounds
  refine invoke (s := fun i ↦ (I i).size) (p := p) (d := d) (e := e) (fun i ↦ (I i).base.L)
    ?_ order ?_ input
  · intro G _ _
    obtain ⟨C,run⟩ := solve G
    exact ⟨C,fun i iso ↦ run (I i) iso (tu i)⟩
  refine input.fit.1.mono fun i ↦ ?_
  simp only [InequalityIP.Trial.input,InequalityIP.Trial.size,Center.Data.input,Center.Data.size,
    GroupSFM.Labelling.input,Value.fixedTable,Value.fractions,Value.integerVector,Value.rats,Value.words]
  omega

open boxOptimizationOnWholeSpace_aux_range SignedCycles Finset

/-- The local variables include pinned coordinates for the constant terms
in the objective and in the label after translation. -/
private structure Local where
  s : ℕ
  p : ℕ
  A : Matrix (Fin p) (Fin s) ℤ
  B : Matrix (Fin p) (Fin 3) ℤ
  l : Fin s → ℤ
  u : Fin s → ℤ
  c : Fin s → ℤ
  L : GroupSFM.Labelling.{0} s
  radius : ℕ
  tu : TU (A.fromCols B)
  sum : ∀ z q, A *ᵥ z + B *ᵥ q = 0 → q ∈ W

namespace Local

variable (J : Local)

private def keys := (2 * J.radius + 1)^3

private def count := J.keys * J.L.m

private def traceAt (j : Fin J.count) : Triple :=
  level (0 : Triple) J.radius (finProdFinEquiv.symm j).1

private def labelAt (j : Fin J.count) := J.L.e (finProdFinEquiv.symm j).2

private theorem pair_inj : Function.Injective (fun j ↦ (J.traceAt j,J.labelAt j)) := by
  intro j k h
  apply (finProdFinEquiv (m := J.keys) (n := J.L.m)).symm.injective
  exact Prod.ext (unique _ _ (Prod.mk.inj h).1) (J.L.e.injective (Prod.mk.inj h).2)

private theorem covers (q : Triple) (h : J.L.G) (small : ∀ i, |q i| ≤ (J.radius : ℤ)) :
    ∃ j, J.traceAt j = q ∧ J.labelAt j = h := by
  let a := fun i ↦ (⟨(q i + J.radius).toNat, by
    have := abs_le.mp (small i)
    omega⟩ : Fin (2 * J.radius + 1))
  refine ⟨finProdFinEquiv (finFunctionFinEquiv a,J.L.e.symm h),?_⟩
  simp only [traceAt,labelAt,Equiv.symm_apply_apply,Equiv.apply_symm_apply,and_true]
  funext i
  rw [level,Equiv.symm_apply_apply]
  simp only [Pi.zero_apply,a]
  have := abs_le.mp (small i)
  omega

private def valid (q : Triple) (h : J.L.G) (z : Fin J.s → ℤ) : Prop :=
  J.A *ᵥ z + J.B *ᵥ q = 0 ∧ z ∈ Set.Icc J.l J.u ∧ IP.evaluate J.L.γ z = h

private def price (z : Fin J.s → ℤ) := ((J.c ⬝ᵥ z : ℤ) : ℚ)

private def costs : IP.Fractions J.s := ⟨J.c, fun _ ↦ 1, fun _ ↦ by decide⟩

private theorem evaluate (z : Fin J.s → ℤ) : IP.evaluate J.costs.val z = J.price z := by
  simp [IP.evaluate,price,dotProduct,costs,IP.Fractions.val,zsmul_eq_mul,mul_comm]

private def trial (j : Fin J.count) : InequalityIP.Trial :=
  ⟨⟨J.p,J.s,{J.L with r := J.labelAt j},
    ⟨J.A,-(J.B *ᵥ J.traceAt j),some ∘ J.l,some ∘ J.u⟩,J.costs⟩,fun _ ↦ true⟩

private theorem trial_feasible (j : Fin J.count) (z : Fin J.s → ℤ) :
    (J.trial j).problem.Feasible z ↔ J.valid (J.traceAt j) (J.labelAt j) z := by
  constructor
  · rintro ⟨_,eq,⟨lo,hi⟩,label⟩
    exact ⟨eq_neg_iff_add_eq_zero.mp (funext fun i ↦ eq i rfl),
      ⟨fun i ↦ lo i _ rfl, fun i ↦ hi i _ rfl⟩,label⟩
  rintro ⟨eq,⟨lo,hi⟩,label⟩
  have e := eq_neg_iff_add_eq_zero.mpr eq
  exact ⟨e.le,fun i _ ↦ congrFun e i,⟨fun i b hb ↦ (Option.some.inj hb) ▸ lo i,
    fun i b hb ↦ (Option.some.inj hb) ▸ hi i⟩,label⟩

private def Best (j : Fin J.count) (z : Fin J.s → ℤ) :=
  J.valid (J.traceAt j) (J.labelAt j) z ∧
  ∀ y, J.valid (J.traceAt j) (J.labelAt j) y → J.price z ≤ J.price y

private def Reply (j : Fin J.count) (v : Value) : Prop :=
  (v = .pair (.bit false) (.bit false) ∧ ∀ z, ¬ J.valid (J.traceAt j) (J.labelAt j) z) ∨
  ∃ z, v = .pair (.bit true) (.pair (.bit false) (.integerVector z)) ∧ J.Best j z

private theorem reply (j : Fin J.count) (v : Value)
    (ok : Returns (J.trial j).problem.Correct v) : J.Reply j v := by
  obtain ⟨a,rfl,h⟩ := ok
  cases a with
  | infeasible => exact .inl ⟨rfl,fun z hz ↦ h z ((J.trial_feasible j z).mpr hz)⟩
  | optimal z =>
    refine .inr ⟨z,rfl,(J.trial_feasible j z).mp h.1,fun y hy ↦ ?_⟩
    exact (J.evaluate z).symm.trans_le
      ((h.2 y ((J.trial_feasible j y).mpr hy)).trans_eq (J.evaluate y))
  | unbounded x d =>
    have eq : d = 0 := funext fun i ↦
      le_antisymm (h.2.1.2.2.1.2 i (J.u i) rfl) (h.2.1.2.2.1.1 i (J.l i) rfl)
    exact (ne_of_lt h.2.2 (by simp [eq,IP.evaluate])).elim

private structure Menu where
  C : TraceTable J.L.G
  witness : Fin C.size → Fin J.s → ℤ
  works : ∀ i, J.valid (C.entry i).q (C.entry i).h (witness i)
  cost : ∀ i, (C.entry i).c = J.price (witness i)
  bound : ∀ i a, |(C.entry i).q a| ≤ (J.radius : ℤ)
  minimal : ∀ i y, J.valid (C.entry i).q (C.entry i).h y → (C.entry i).c ≤ J.price y
  full : ∀ q h z, J.valid q h z → (∀ a, |q a| ≤ (J.radius : ℤ)) →
    ∃ i, (C.entry i).q = q ∧ (C.entry i).h = h

variable {J} (T : J.Menu)

private theorem Menu.integral : IntegralCosts T.C :=
  fun i ↦ ⟨_,T.cost i⟩

private theorem Menu.realizes (pos : 0 < T.C.size) :
    GroupConstrainedIP.TURealizable
      (G := J.L.G) ⟨T.C.size,T.C.entry,pos,T.C.valid,T.C.distinct⟩ := by
  let l := Sum.elim J.l (fun _ : Fin 3 ↦ -(J.radius : ℤ))
  let u := Sum.elim J.u (fun _ : Fin 3 ↦ (J.radius : ℤ))
  refine ⟨J.s,J.p,J.A.fromCols J.B,l,u,J.costs.val,J.L.γ,J.tu,
    fun z q h ↦ J.sum z q (by rwa [fromCols_mulVec_sumElim] at h),?_⟩
  intro q hq h F a
  have good (z) : F z ↔ J.valid q h z ∧ ∀ i, |q i| ≤ (J.radius : ℤ) := by
    dsimp only [F]
    rw [fromCols_mulVec_sumElim]
    constructor
    · rintro ⟨eq,lo,hi,lab⟩
      exact ⟨⟨eq,⟨fun i ↦ lo (.inl i),fun i ↦ hi (.inl i)⟩,lab⟩,
        fun i ↦ abs_le.mpr ⟨lo (.inr i),hi (.inr i)⟩⟩
    rintro ⟨⟨eq,⟨lo,hi⟩,lab⟩,small⟩
    exact ⟨eq,fun i ↦ by cases i with
      | inl j => exact lo j
      | inr j => exact (abs_le.mp (small j)).1,
      fun i ↦ by cases i with
      | inl j => exact hi j
      | inr j => exact (abs_le.mp (small j)).2,lab⟩
  change T.C.Offers q h a ↔ _
  constructor
  · rintro ⟨i,eq⟩
    have val := T.works i
    have price := T.cost i
    have opt := T.minimal i
    have small := T.bound i
    rw [eq] at val price opt small
    exact ⟨⟨_,(good _).mpr ⟨val,small⟩,(J.evaluate _).trans price.symm⟩,
      fun y hy ↦ (opt y ((good _).mp hy).1).trans_eq (J.evaluate _).symm⟩
  rintro ⟨⟨z,hz,eq⟩,least⟩
  obtain ⟨val,small⟩ := (good z).mp hz
  obtain ⟨i,r,s⟩ := T.full q h z val small
  have c : (T.C.entry i).c = a := by
    refine le_antisymm ((T.minimal i z (by rwa [r,s])).trans_eq ((J.evaluate _).symm.trans eq)) ?_
    rw [T.cost,← J.evaluate]
    exact least _ ((good _).mpr ⟨by rw [← r,← s]; exact T.works i,small⟩)
  refine ⟨i,?_⟩
  rw [← r,← s,← c]

/-- Lemma 12.2 applies to the nonempty table. Exchange for a table with
no rows holds vacuously. -/
private theorem Menu.exchange : T.C.Exchange := by
  by_cases pos : 0 < T.C.size
  · obtain ⟨_,_,_,_,h⟩ := exchangeProperty
    exact (h T.C).1 pos (T.realizes pos)
  intro i
  exact (pos (Nat.zero_lt_of_lt i.isLt)).elim

private def Menu.output :=
  Value.vec T.C.size fun i ↦ .pair (.integerVector (T.C.entry i).q)
    (.pair (.groupIndex J.L.e (T.C.entry i).h)
      (.pair (.rat (T.C.entry i).c) (.integerVector (T.witness i))))

private def hits (J : Local) :=
  univ.filter fun j ↦ ∃ z, J.valid (J.traceAt j) (J.labelAt j) z

private def pick (J : Local) := J.hits.orderEmbOfFin rfl

private theorem find {j : Fin J.count} (z : Fin J.s → ℤ) (h : J.valid (J.traceAt j) (J.labelAt j) z) :
    ∃ i, J.pick i = j := by
  change j ∈ Set.range J.pick
  rw [show Set.range J.pick = (J.hits : Set _) from Finset.range_orderEmbOfFin _ _]
  exact mem_filter.mpr ⟨mem_univ _,z,h⟩

private theorem build (w : Fin J.hits.card → Fin J.s → ℤ)
    (hw : ∀ i, J.Best (J.pick i) (w i)) :
    ∃ T : J.Menu, T.output = .vec J.hits.card fun i ↦
      .pair (.integerVector (J.traceAt (J.pick i)))
        (.pair (.groupIndex J.L.e (J.labelAt (J.pick i)))
          (.pair (.rat (J.price (w i))) (.integerVector (w i)))) := by
  let C : TraceTable J.L.G := {
    size := J.hits.card
    entry := fun i ↦ ⟨J.traceAt (J.pick i), J.labelAt (J.pick i), J.price (w i)⟩
    valid := fun i ↦ J.sum _ _ (hw i).1.1
    distinct := J.pair_inj.comp J.pick.injective }
  refine ⟨⟨C,w,fun i ↦ (hw i).1,fun _ ↦ rfl,?_,fun i ↦ (hw i).2,?_⟩,rfl⟩
  · intro i a
    change |J.traceAt (J.pick i) a| ≤ _
    unfold traceAt level
    rw [Pi.zero_apply, abs_le]
    have small := (finFunctionFinEquiv.symm
      (show Fin ((2*J.radius+1)^3) from (finProdFinEquiv.symm (J.pick i)).1) a).isLt
    omega
  intro q h z val small
  obtain ⟨j,rfl,rfl⟩ := J.covers q h small
  obtain ⟨i,rfl⟩ := find z val
  exact ⟨i,rfl,rfl⟩

private def input (J : Local) :=
  Value.pair (.idx J.radius) (.pair J.L.input (.pair (.integerMatrix J.A)
    (.pair (.integerMatrix J.B) (.pair (.integerVector J.l)
      (.pair (.integerVector J.u) (.integerVector J.c))))))

private def request (J : Local) (j : Fin J.count) :=
  Value.pair (.integerVector (J.traceAt j)) (.groupIndex J.L.e (J.labelAt j))

variable {D : Ω → Local}

private theorem requests (unit : Fast E (fun _ ↦ Seed.seed true))
    (src : Fast E fun i ↦ (D i).input) :
    Fast E (fun i ↦ .vec (D i).count (D i).request) := by
  have zero : Fast E (fun _ ↦ .integerVector (0 : Triple)) :=
    Fast.sp unit unit fun H _ ↦ (Run.const H 3).zeroHeights
  have all := levels (a := fun _ ↦ (0 : Triple)) 3 (fun _ ↦ le_rfl) unit zero src.fst
  refine Fast.sp unit (all.pair src.snd.fst.fst) fun H arg ↦ ?_
  refine (arg.fst.len.mul arg.snd.len).vec fun _ r j ↦ ?_
  have b := arg.snd.len.pull r
  have a := arg.fst.len.pull r
  have v := b.unpackVertex (j := fun i ↦ i.2) a j
  let F := fun (i : Steps (fun i ↦ (D i).count)) (u : Fin (D i.1).keys) ↦
    finProdFinEquiv (u,(finProdFinEquiv.symm i.2).2) = i.2
  have ex (i) : ∃ u, F i u := ⟨_,finProdFinEquiv.apply_symm_apply i.2⟩
  have h := a.selectIndex (R := F) ex fun _ t k ↦
    (((b.pull t).packIndex k (v.pull t)).eqFin (j.pull t)).congr fun _ ↦
      congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  have index := h.congr (y := fun i ↦ .idx (finProdFinEquiv.symm i.2).1.val) (by
    intro i
    have eq := congrArg Prod.fst ((Equiv.eq_symm_apply _).mpr (pick_spec (ex i)))
    exact congrArg (fun u ↦ Value.idx u.val) eq)
  exact ((arg.fst.pull r).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) index).both
    (v.congr fun _ ↦ by simp only [labelAt,Value.groupIndex,Equiv.symm_apply_apply]; rfl)

private theorem trialCode {j : ∀ i, Fin (D i).count}
    (src : SP E fun i ↦ (D i).input)
    (q : SP E fun i ↦ (D i).request (j i)) :
    SP E (fun i ↦ ((D i).trial (j i)).input) := by
  have lab := src.snd.fst
  have mat := src.snd.snd.fst
  have t := src.snd.snd.snd
  have y := t.fst.matrixVecZ (A := fun i ↦ (D i).B) (x := fun i ↦ (D i).traceAt (j i)) q.fst
  have b := (y.len.zeroHeights.subHeights y).congr fun i ↦
    congrArg Value.heights (zero_sub _)
  have ends {x : ∀ i, Fin (D i).s → ℤ} (values : SP E (fun i ↦ .integerVector (x i))) :
      SP E (fun i ↦ .ends (some ∘ x i)) :=
    values.len.vec fun H r k ↦ (Run.yes H).both ((values.pull r).get (i := fun i ↦ i.2) k)
  have c := t.snd.snd.snd
  have f : SP E (fun i ↦ .fractions (D i).costs) :=
    c.both (c.len.vector fun H _ _ ↦ (Run.oneQ H).congr fun _ ↦ by simp [costs])
  exact ((lab.fst.both (lab.snd.fst.both q.snd)).both (mat.both (b.both
    ((ends t.snd.fst).both ((ends t.snd.snd.fst).both f))))).both
      (mat.len.vec fun H _ _ ↦ Run.yes H)

private theorem answers (order : ∀ i, (D i).L.m ≤ g)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (src : Fast E fun i ↦ (D i).input)
    (req : Fast E (fun i ↦ .vec (D i).count (D i).request)) :
    ∃ v : ∀ i, Fin (D i).count → Value, Fast E (fun i ↦ .vec (D i).count (v i)) ∧
      ∀ i j, (D i).Reply j (v i j) := by
  have len := Fast.sp unit req fun _ z ↦ z.len
  refine len.tab (P := fun i j ↦ (D i).Reply j) ?_
  intro H pull k
  let I := fun i : Steps (fun i ↦ (D i).count) ↦ (D i.1).trial i.2
  have data : Fast H (fun i ↦ (I i).input) :=
    Fast.sp (pull unit) ((pull src).pair ((pull req).pair k)) fun G z ↦
      trialCode (E := G) (D := fun i ↦ D i.1) (j := fun i ↦ i.2) z.fst
        (z.snd.fst.get (i := fun i ↦ i.2) z.snd.snd)
  obtain ⟨v,hv,ok⟩ := fixed (I := I)
    (fun i ↦ (D i.1).tu.submatrix id Sum.inl) (fun i ↦ order i.1) data
  exact ⟨_,hv,fun i ↦ (D i.1).reply _ _ (ok i)⟩

/-- Retain exactly the successful calls, in the order of their trace and
label keys, together with optimal witnesses. -/
private theorem tabulate (order : ∀ i, (D i).L.m ≤ g)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (src : Fast E fun i ↦ (D i).input) :
    ∃ T : ∀ i, (D i).Menu, Fast E (fun i ↦ (T i).output) := by
  have req := requests unit src
  obtain ⟨v,hv,spec⟩ := answers order unit src req
  have shape (i j) : ∃ y, v i j = .pair (.bit (decide (j ∈ (D i).hits))) y := by
    rcases spec i j with ⟨e,bad⟩|⟨z,e,ok⟩
    · have h : j ∉ (D i).hits := fun hj ↦
        let ⟨z,hz⟩ := (mem_filter.mp hj).2
        bad z hz
      exact ⟨_,by simpa [h] using e⟩
    have h : j ∈ (D i).hits := mem_filter.mpr ⟨mem_univ _,z,ok.1⟩
    exact ⟨_,by simpa [h] using e⟩
  choose y hy using shape
  have win (i) (a : Fin (D i).hits.card) :
      ∃ z, v i ((D i).pick a) = .pair (.bit true) (.pair (.bit false) (.integerVector z)) ∧
      (D i).Best ((D i).pick a) z := by
    refine (spec i _).resolve_left fun e ↦ ?_
    obtain ⟨z,hz⟩ := (mem_filter.mp ((D i).hits.orderEmbOfFin_mem rfl a)).2
    exact e.2 z hz
  choose w eq good using win
  choose T ht using fun i ↦ build (w i) (good i)
  refine ⟨T,Fast.sp unit ((src.snd.snd.snd.snd.snd.snd).pair (req.pair hv)) ?_⟩
  intro H arg
  have out := arg.snd.snd
  have mask : SP H (fun i ↦ .mask (D i).hits) :=
    out.len.vec fun _ r j ↦
      (((out.pull r).get (i := fun i ↦ i.2) j).congr fun i ↦ hy i.1 i.2).fst
  have keep := mask.orderedIndices (r := fun i ↦ (D i).hits.card) (fun _ ↦ rfl)
  refine Run.congr (he := fun i ↦ (ht i).symm) ?_
  refine keep.len.vec fun _ r j ↦ ?_
  let f := fun i : Steps (fun i ↦ (D i).hits.card) ↦ (D i.1).pick i.2
  have key := (keep.pull r).indexAt j
  have row := (arg.snd.fst.pull r).get (i := f) key
  have z := (((out.pull r).get (i := f) key).congr fun i ↦ eq i.1 i.2).snd.snd
  refine row.fst.both (row.snd.both (Run.both (P := fun _ _ ↦ True) ?_ z))
  exact ((arg.fst.pull r).dot z).congr fun i ↦ by simp [price,dotProduct]

end Local

namespace Gauge

variable (U : Gauge n) (v : Fin n → ℚ) (l u : Fin n → ℤ)

private def shift : Fin U.r → ℚ := fun i ↦ l (U.b i) - v (U.b i)

private def base := v + overQ U.M *ᵥ U.shift v l

private def offset := overQ U.F *ᵥ U.shift v l

private theorem read (y : Fin U.r → ℚ) (i) : (overQ U.M *ᵥ y) (U.b i) = y i := by
  have e j : U.M (U.b i) j = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun A ↦ A i j) U.basic
  simp [overQ, mulVec,dotProduct,e,ite_mul]

private theorem parameters {x : Fin n → ℤ} {q : Fin 3 → ℚ}
    (h : U.carrier (intVec ℚ x - v) q) :
    let y := fun i ↦ x (U.b i) - l (U.b i)
    intVec ℚ x = U.base v l + intVec ℚ (U.M *ᵥ y) ∧
      q = U.offset v l + intVec ℚ (U.F *ᵥ y) := by
  intro y
  obtain ⟨a,e,rfl⟩ := h
  have eq : a = U.shift v l + intVec ℚ y := by
    funext i
    have h := congrFun e (U.b i)
    rw [read] at h
    simp [h, y, shift, intVec]
  rw [eq,mulVec_add,cast] at e
  rw [eq,mulVec_add,cast]
  exact ⟨by rw [base,add_assoc,e,add_sub_cancel],rfl⟩

private theorem integral {x : Fin n → ℤ} {q : Fin 3 → ℚ}
    (h : U.carrier (intVec ℚ x - v) q) : ∃ a, intVec ℚ a = U.base v l := by
  let y := fun i ↦ x (U.b i) - l (U.b i)
  refine ⟨x - U.M *ᵥ y,?_⟩
  have eq : intVec ℚ (x - U.M *ᵥ y) = intVec ℚ x - intVec ℚ (U.M *ᵥ y) := by
    ext i; simp [intVec]
  rw [eq,(U.parameters v l h).1,add_sub_cancel_right]

private theorem back {a : Fin n → ℤ} (ha : intVec ℚ a = U.base v l)
    (y : Fin U.r → ℤ) :
    U.carrier (intVec ℚ (a + U.M *ᵥ y) - v)
      (U.offset v l + intVec ℚ (U.F *ᵥ y)) := by
  have eq : intVec ℚ (a + U.M *ᵥ y) = intVec ℚ a + intVec ℚ (U.M *ᵥ y) := by
    ext i; simp [intVec]
  refine ⟨U.shift v l + intVec ℚ y,?_,by rw [mulVec_add,cast]; rfl⟩
  rw [mulVec_add,cast,eq,ha,base]
  abel

private theorem radius (w : ℕ) {y : Fin U.r → ℤ}
    (hy : ∀ i, |y i| ≤ (w : ℤ)) (j : Fin 3) : |(U.F *ᵥ y) j| ≤ ((U.r*w : ℕ) : ℤ) := by
  rw [mulVec,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin U.r, (w : ℤ) := by
      refine sum_le_sum fun i _ ↦ ?_
      obtain ⟨s,hs⟩ := U.tu.apply (.inr j) i
      have h : |U.F j i| ≤ 1 := by
        change (s.cast : ℤ) = U.F j i at hs
        rw [← hs]
        cases s <;> decide
      rw [abs_mul]
      exact (mul_le_mul h (hy i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

open Shared.Gain

private def H := stack U.M U.F

private theorem leftH (i : Fin n) : U.H (Fin.castAdd 3 i) = U.M i := Fin.append_left U.M U.F i

private theorem rightH (i : Fin 3) : U.H (Fin.natAdd n i) = U.F i := Fin.append_right U.M U.F i

private def privateRows : Matrix (Fin (n+3)) (Fin (U.r+n+n)) ℤ :=
  Matrix.of fun i ↦ Fin.append (Fin.append (U.H i) (0 : Fin n → ℤ))
    (fun j ↦ (1 : Matrix (Fin (n+3)) (Fin (n+3)) ℤ) i (Fin.castAdd 3 j))

private def ports (n : ℕ) : Matrix (Fin (n+3)) (Fin 3) ℤ :=
  (1 : Matrix (Fin (n+3)) (Fin (n+3)) ℤ).submatrix id (Fin.natAdd n)

private theorem augmented : TU (U.privateRows.fromCols (ports n)) := by
  have h : TU U.H := by
    have e : U.H = (U.M.fromRows U.F).submatrix finSumFinEquiv.symm id := by
      ext i j
      induction i using Fin.addCases <;> simp [leftH,rightH]
    rw [e]
    exact U.tu.submatrix _ _
  have hz : TU (U.H.fromCols (0 : Matrix (Fin (n+3)) (Fin n) ℤ)) :=
    (fromCols_replicateCol0_isTotallyUnimodular_iff U.H).mpr h
  let f : Fin (U.r+n+n) ⊕ Fin 3 → (Fin U.r ⊕ Fin n) ⊕ Fin (n+3) :=
    Sum.elim (Fin.append (Sum.inl ∘ finSumFinEquiv.symm) (Sum.inr ∘ Fin.castAdd 3))
      (Sum.inr ∘ Fin.natAdd n)
  convert hz.fromCols_one.submatrix id f using 1
  ext i j
  cases j with
  | inr j => rfl
  | inl j =>
    induction j using Fin.addCases with
    | right => simp [privateRows,f]
    | left j => induction j using Fin.addCases <;> simp [privateRows,f]

private def vec {G : Type} (y : Fin U.r → G) (a d : Fin n → G) :=
  Fin.append (Fin.append y a) d

private theorem unpack (z : Fin (U.r+n+n) → ℤ) :
    ∃ y a d, z = U.vec y a d := by
  refine ⟨fun i ↦ z (Fin.castAdd n (Fin.castAdd n i)),
    fun i ↦ z (Fin.castAdd n (Fin.natAdd U.r i)), fun i ↦ z (Fin.natAdd (U.r+n) i),?_⟩
  funext j
  induction j using Fin.addCases with
  | right => simp [vec]
  | left j => induction j using Fin.addCases <;> simp [vec]

private theorem equations (y : Fin U.r → ℤ) (a d : Fin n → ℤ) (q : Triple) :
    U.privateRows *ᵥ U.vec y a d + ports n *ᵥ q = 0 ↔
      d = U.M *ᵥ (-y) ∧ q = U.F *ᵥ (-y) := by
  have eq : U.privateRows *ᵥ U.vec y a d + ports n *ᵥ q =
      U.H *ᵥ y + Fin.append d q := by
    have ident := one_mulVec (Fin.append d q)
    funext i
    have e := congrFun ident i
    simp only [mulVec,dotProduct,Fin.sum_univ_add,Fin.append_left,Fin.append_right] at e
    simp only [privateRows,ports,vec,Pi.add_apply,mulVec,dotProduct,Fin.sum_univ_add,
      of_apply,submatrix_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,
      zero_mul,sum_const_zero,add_zero,add_assoc]
    exact congrArg (_ + ·) e
  rw [eq,add_eq_zero_iff_eq_neg',← mulVec_neg]
  constructor
  · intro e
    exact ⟨funext fun i ↦ by simpa [leftH,rightH,mulVec] using congrFun e (Fin.castAdd 3 i),
      funext fun i ↦ by simpa [leftH,rightH,mulVec] using congrFun e (Fin.natAdd n i)⟩
  rintro ⟨rfl,rfl⟩
  funext i
  induction i using Fin.addCases <;> simp [leftH,rightH,mulVec]

private def task (a p : Fin n → ℤ) (L : GroupSFM.Labelling.{0} n) (w : ℕ) : Local where
  s := U.r+n+n
  p := n+3
  A := U.privateRows
  B := ports n
  l := U.vec (fun _ ↦ -(w : ℤ)) a (l - a)
  u := U.vec 0 a (u - a)
  c := U.vec 0 (-p) (-p)
  L := ⟨L.m,L.G,L.add,L.e,U.vec 0 L.γ L.γ,L.r⟩
  radius := U.r*w
  tu := U.augmented
  sum z q h := by
    obtain ⟨y,b,d,rfl⟩ := U.unpack z
    rw [((U.equations _ _ _ _).mp h).2]
    exact U.plane _

variable (a p : Fin n → ℤ) (L : GroupSFM.Labelling.{0} n) (w : ℕ)

private theorem money (y : Fin U.r → ℤ) (d : Fin n → ℤ) :
    (U.task l u a p L w).price (U.vec y a d) = -((p ⬝ᵥ (a + d) : ℤ) : ℚ) := by
  change ((U.vec 0 (-p) (-p) ⬝ᵥ U.vec y a d : ℤ) : ℚ) = _
  rw [dotProduct_add]
  simp [dotProduct,vec,Fin.sum_univ_add,neg_mul,sum_neg_distrib]
  exact add_comm _ _

private theorem labels (y : Fin U.r → ℤ) (d : Fin n → ℤ) :
    IP.evaluate (U.vec 0 L.γ L.γ) (U.vec y a d) = label L (a + d) := by
  simp [label,IP.evaluate,vec,Fin.sum_univ_add,add_smul,sum_add_distrib]

private theorem valid (y : Fin U.r → ℤ) (b d : Fin n → ℤ) (q : Triple) (h : L.G) :
    (U.task l u a p L w).valid q h (U.vec y b d) ↔
      b = a ∧ d = U.M *ᵥ (-y) ∧ q = U.F *ᵥ (-y) ∧
      (∀ i, -(w : ℤ) ≤ y i ∧ y i ≤ 0) ∧ a+d ∈ Set.Icc l u ∧ label L (a+d) = h := by
  change U.privateRows *ᵥ _ + ports n *ᵥ q = 0 ∧
    (U.vec (fun _ ↦ -(w : ℤ)) a (l-a) ≤ U.vec y b d ∧ U.vec y b d ≤ U.vec 0 a (u-a)) ∧
    IP.evaluate (U.vec 0 L.γ L.γ) (U.vec y b d) = h ↔ _
  rw [equations]
  constructor
  · rintro ⟨⟨hd,hq⟩,⟨lo,hi⟩,lab⟩
    have both (j) := And.intro (lo j) (hi j)
    have e : b = a := by
      funext i
      have e := both (Fin.castAdd n (Fin.natAdd U.r i))
      simp [vec] at e
      omega
    subst b
    refine ⟨rfl,hd,hq,fun i ↦ ?_,⟨fun i ↦ ?_,fun i ↦ ?_⟩, (U.labels a L y d).symm.trans lab⟩
    · simpa [vec] using both (Fin.castAdd n (Fin.castAdd n i))
    · have e := both (Fin.natAdd (U.r+n) i)
      simp [vec] at e
      simpa only [Pi.add_apply,add_comm] using e.1
    have e := both (Fin.natAdd (U.r+n) i)
    simp [vec] at e
    simpa only [Pi.add_apply,add_comm,le_sub_iff_add_le] using e.2
  rintro ⟨rfl,hd,hq,hy,⟨lo,hi⟩,lab⟩
  refine ⟨⟨hd,hq⟩,?_,(U.labels _ L y d).trans lab⟩
  constructor <;> intro j <;> induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left i => have := hy i; simp [vec]; omega
    | right => simp [vec]
  | right i =>
    have e := And.intro (lo i) (hi i)
    simp [vec] at e ⊢
    omega

private def recover (z : Fin (U.r+n+n) → ℤ) : Fin n → ℤ :=
  fun i ↦ a i + z (Fin.natAdd (U.r+n) i)

private theorem realize (ha : intVec ℚ a = U.base v l)
    (T : (U.task l u a p L w).Menu) (i : Fin T.C.size) :
    let x := U.recover a (T.witness i)
    let e := T.C.entry i
    x ∈ Set.Icc l u ∧ label L x = e.h ∧ e.c = -((p ⬝ᵥ x : ℤ) : ℚ) ∧
      U.carrier (intVec ℚ x - v) (U.offset v l + intVec ℚ e.q) := by
  intro x e
  have val := T.works i
  have cost := T.cost i
  obtain ⟨y,b,d,eq⟩ := U.unpack (T.witness i)
  rw [eq] at val cost
  obtain ⟨rfl,hd,hq,_,box,lab⟩ := (U.valid l u a p L w y b d e.q e.h).mp val
  have hx : x = b + d := by
    funext j
    simp [x,recover,eq,vec]
  rw [hx]
  refine ⟨box,lab,cost.trans (U.money l u _ p L w y d),?_⟩
  rw [hd,hq]
  exact U.back v l ha _

private theorem dominate (ha : intVec ℚ a = U.base v l)
    (width : ∀ j, u j - l j ≤ (w : ℤ))
    (T : (U.task l u a p L w).Menu) (x : Fin n → ℤ) (q : Fin 3 → ℚ)
    (box : x ∈ Set.Icc l u) (pair : U.carrier (intVec ℚ x - v) q) :
    ∃ i, let e := T.C.entry i
         q = U.offset v l + intVec ℚ e.q ∧ label L x = e.h ∧ e.c ≤ -((p ⬝ᵥ x : ℤ) : ℚ) := by
  let y := fun i ↦ x (U.b i) - l (U.b i)
  have yr (i) : 0 ≤ y i ∧ y i ≤ (w : ℤ) :=
    ⟨sub_nonneg.mpr (box.1 _),(sub_le_sub (box.2 (U.b i)) le_rfl).trans (width _)⟩
  have ht := U.parameters v l pair
  have ex : x = a + U.M *ᵥ y := by
    have h := ht.1
    rw [← ha] at h
    funext i
    apply Int.cast_injective (α := ℚ)
    simpa [intVec,y] using congrFun h i
  let z := U.vec (-y) a (U.M *ᵥ y)
  have good : (U.task l u a p L w).valid (U.F *ᵥ y) (label L x) z := by
    refine (U.valid l u a p L w _ _ _ _ _).mpr ?_
    rw [neg_neg,← ex]
    exact ⟨rfl,rfl,rfl,fun i ↦ ⟨neg_le_neg (yr i).2,neg_nonpos.mpr (yr i).1⟩,box,rfl⟩
  have small : ∀ i, |(U.F *ᵥ y) i| ≤ ((U.r*w : ℕ) : ℤ) :=
    U.radius w fun i ↦ by rw [abs_of_nonneg (yr i).1]; exact (yr i).2
  obtain ⟨i,eq,lab⟩ := T.full _ _ _ good small
  refine ⟨i,by rw [eq]; exact ht.2,lab.symm,?_⟩
  refine (T.minimal i z (by rwa [eq,lab])).trans_eq ?_
  exact (U.money l u a p L w (-y) (U.M *ᵥ y)).trans (by rw [← ex])

section Programs

open GroupConstrainedIP.Certificates

variable {n : Ω → ℕ} {U : ∀ i, Gauge (n i)}
  {l u a p : ∀ i, Fin (n i) → ℤ} {L : ∀ i, GroupSFM.Labelling.{0} (n i)}
  {w : Ω → ℕ}

private def code {n : ℕ} (U : Gauge n) :=
  Value.pair (.integerMatrix U.M) (.pair (.integerMatrix U.F) (.indices fun i ↦ (U.b i).val))

private theorem privateCode (h : SP E (fun i ↦ (U i).code)) :
    SP E (fun i ↦ .integerMatrix (U i).privateRows) ∧
    SP E (fun i ↦ .integerMatrix (ports (n i))) := by
  have H : SP E (fun i ↦ .integerMatrix (U i).H) := stackProgram h.fst h.snd.fst
  have eye : SP E (fun i ↦ .integerMatrix (1 : Matrix (Fin (n i+3)) (Fin (n i+3)) ℤ)) :=
    H.len.identityMatrix.congr fun i ↦ congrArg Value.mat (show _ = overQ
      (1 : Matrix (Fin (n i+3)) (Fin (n i+3)) ℤ) by ext; simp [overQ,Matrix.one_apply])
  constructor
  · refine H.len.vec fun _ r j ↦ ?_
    have row := (H.pull r).get (i := fun i ↦ i.2) j
    have unit := (eye.pull r).get (i := fun i ↦ i.2) j
    have len := h.fst.len.pull r
    refine appendProgram (d := fun i j ↦ (1 : Matrix (Fin (n i.1+3)) (Fin (n i.1+3)) ℤ)
      i.2 (Fin.castAdd 3 j)) (appendProgram row len.zeroHeights) ?_
    exact len.vector fun F t k ↦ (unit.pull t).entry (E := F) (j := fun i ↦ Fin.castAdd 3 i.2) k
  refine H.len.vec fun _ r j ↦ ?_
  have unit := (eye.pull r).get (i := fun i ↦ i.2) j
  refine ((Run.const E 3).pull r).vector fun F t k ↦ ?_
  exact (unit.pull t).entry (E := F) (j := fun i ↦ Fin.natAdd (n i.1.1) i.2)
    ((h.fst.len.pull (t.trans r)).add k)

private theorem taskCode (h : SP E (fun i ↦ (U i).code))
    (t : SP E (fun i ↦ .idx (w i))) (lo : SP E (fun i ↦ .integerVector (l i)))
    (hi : SP E (fun i ↦ .integerVector (u i))) (origin : SP E (fun i ↦ .integerVector (a i)))
    (profit : SP E (fun i ↦ .integerVector (p i))) (labels : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ ((U i).task (l i) (u i) (a i) (p i) (L i) (w i)).input) := by
  have r := h.snd.snd.len
  have γ : SP E (fun i ↦ .labels (L i).e ((U i).vec 0 (L i).γ (L i).γ)) := by
    have first : SP E (fun i ↦ .labels (L i).e (0 : Fin (U i).r → (L i).G)) :=
      r.vec fun _ f _ ↦ labels.labellingGroup.fst.pull f
    have base := labels.snd.fst
    have ap := Run.concat (U := fun i ↦ (L i).G) (encode := fun i ↦ Value.groupIndex (L i).e)
      (x := fun i ↦ (0 : Fin (U i).r → (L i).G)) (y := fun i ↦ (L i).γ) first base
    exact Run.concat (U := fun i ↦ (L i).G) (encode := fun i ↦ Value.groupIndex (L i).e)
      (x := fun i ↦ Fin.append (0 : Fin (U i).r → (L i).G) (L i).γ)
      (y := fun i ↦ (L i).γ) ap base
  have low : SP E (fun i ↦ .integerVector (fun _ : Fin (U i).r ↦ -(w i : ℤ))) :=
    r.vector fun _ f _ ↦ (t.castQ.negQ.pull f).congr fun _ ↦ by simp
  have neg := negProgram profit
  obtain ⟨A,B⟩ := privateCode h
  exact (r.mul t).both ((labels.fst.both (γ.both labels.snd.snd)).both
    (A.both (B.both ((appendProgram (appendProgram low origin) (lo.subHeights origin)).both
      ((appendProgram (appendProgram r.zeroHeights origin) (hi.subHeights origin)).both
        (appendProgram (appendProgram r.zeroHeights neg) neg))))))

private theorem recovery {z : ∀ i, Fin ((U i).r+n i+n i) → ℤ}
    (h : SP E (fun i ↦ (U i).code)) (origin : SP E (fun i ↦ .integerVector (a i)))
    (point : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector ((U i).recover (a i) (z i))) := by
  refine origin.len.vector fun _ r j ↦ ?_
  have k := ((h.snd.snd.len.add origin.len).pull r).add j
  exact (((origin.pull r).entry j).addQ ((point.pull r).entry
    (j := fun i ↦ Fin.natAdd ((U i.1).r+n i.1) i.2) k)).congr fun _ ↦ by simp [recover]

end Programs
end Gauge

namespace Form

open GroupConstrainedIP findingSeparation_aux_search

variable (V : Form n)

private theorem represents (x : Fin n → ℚ) (q : Fin 3 → ℚ) :
    V.gauge.carrier x q ↔ Fin.append x q ∈ row V.A := by
  rw [← V.rows,row,← range_vecMulLinear,← mulVecLin_transpose]
  constructor
  · rintro ⟨y,rfl,rfl⟩
    refine ⟨y,?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => rw [Fin.append_right]; rfl
  rintro ⟨y,e⟩
  exact ⟨y,funext fun i ↦ (congrFun e (Fin.castAdd 3 i)).trans (Fin.append_left _ _ _),
    funext fun i ↦ (congrFun e (Fin.natAdd n i)).trans (Fin.append_right _ _ _)⟩

private theorem compute {n : Ω → ℕ} {V : ∀ i, Form (n i)}
    (len : SP E (fun i ↦ .idx (n i))) (h : SP E (fun i ↦ .integerMatrix (V i).A)) :
    SP E (fun i ↦ (V i).gauge.code) := by
  have mat : SP E (fun i ↦ .mat (overQ (V i).A)) := h
  have tr : SP E (fun i ↦ .mat (overQ (V i).physical)ᵀ) :=
    len.vec fun G r j ↦ (mat.pull r).matrixColumn (E := G) (t := fun i : Steps n ↦ Fin.castAdd 3 i.2) j
  have piv : SP E (fun i ↦ .indices fun j ↦ ((V i).pivot j).val) :=
    tr.greedyOrder len.empty (fun i ↦ rank_transpose _)
  have R := Resign.chartProgram (A := fun i ↦ (V i).A)
    (K := fun i ↦ (V i).chart.I) h (len.add (Run.const E 3)) piv
    (fun i ↦ (V i).tu) (fun i ↦ (V i).chart.basis)
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ (Run.both (P := fun _ _ ↦ True) ?_ piv)
  · exact len.vec fun G r j ↦ (R.pull r).matrixColumn (E := G) (t := fun i : Steps n ↦ Fin.castAdd 3 i.2) j
  exact (Run.const E 3).vec fun G r j ↦ (R.pull r).matrixColumn (E := G)
    (t := fun i ↦ Fin.natAdd (n i.1) i.2) ((len.pull r).add j)

end Form

namespace Padding

variable {E : Type} (e : Fin n ≃ E) (B : PairBasis E k)

private theorem extendCode {D : Env Ω} {k : Ω → ℕ} {x : ∀ i, Fin (k i) → ℤ}
    (z : SP D (fun i ↦ .integerVector (x i))) :
    SP D (fun i ↦ .integerVector (triple (x i))) := by
  refine (Run.const D 3).vector fun H r j ↦ ?_
  have len := z.len.pull r
  refine (j.lt len).branchOn ?_ ?_
  · intro G t
    exact ((z.pull (t.trans r)).entry (E := G) (j := fun i ↦ ⟨i.1.2.val,i.2⟩)
      (j.pull t)).congr fun i ↦ by simp only [triple,dite_eq_left i.2]
  intro G t
  refine (((len.pull t).eq (Run.one G)).conj ((j.pull t).eq (Run.one G))).branchOn ?_ ?_
  · intro Q m
    have a := z.pull (m.trans (t.trans r))
    exact (a.entry (E := Q) (j := fun i ↦ ⟨0,by rw [i.2.1]; decide⟩)
      (Run.const Q 0)).negQ.congr fun i ↦ by simp only [triple,dite_eq_right i.1.2,dite_eq_left i.2,Int.cast_neg]
  intro Q m
  exact (Run.zeroQ Q).congr fun i ↦ by simp only [triple,dite_eq_right i.1.2,dite_eq_right i.2,Int.cast_zero]

private theorem compute {D : Env Ω} {n k : Ω → ℕ} {F : ∀ i, Finset (Fin (n i))}
    {B : ∀ i, PairBasis ↥(F i) (k i)} (h : SP D (fun i ↦ (B i).output)) :
    SP D (fun i ↦ .integerMatrix (mat ((F i).orderIsoOfFin rfl).toEquiv (B i))) := by
  refine h.len.vec fun G r j ↦ ?_
  have row := (h.pull r).get (i := fun i ↦ i.2) j
  have t := extendCode (D := G)
    (x := fun i a ↦ (B i.1).matrix i.2 (.inr a)) row.snd
  exact GroupConstrainedIP.Certificates.appendProgram
    (b := fun i j ↦ (B i.1).matrix i.2 (.inl ((F i.1).orderIsoOfFin rfl j))) row.fst t

variable {S : TUBlocks n} {j : Fin S.t} {D : Description S j}

private theorem readPairs {P : (E → ℚ) → (Fin k → ℚ) → Prop} (h : B.Describes P)
    (x : E → ℚ) (q : Fin 3 → ℚ) :
    Fin.append (x ∘ e) q ∈ row (mat e B) ↔ ∃ t, P x t ∧ q = triple t := by
  rw [pairs e B h]
  constructor
  · rintro ⟨z,t,hz,eq⟩
    have e1 : x = z := by
      funext i
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa only [Fin.append_left,Function.comp_apply] using congrFun eq (Fin.castAdd 3 i)
    subst z
    exact ⟨t,hz,funext fun i ↦ by simpa only [Fin.append_right] using congrFun eq (Fin.natAdd n i)⟩
  rintro ⟨t,hz,rfl⟩
  exact ⟨x,t,hz,rfl⟩

private theorem kernelSpec (hd : D.Valid) (x : ↥(S.part j) → ℚ) (q : Fin 3 → ℚ) :
    (block hd true).gauge.carrier (x ∘ numbering S j) q ↔
      x ∈ kernel D.B.T ∧ q = triple (D.B.kernelTrace x) := by
  rw [Form.represents]
  change Fin.append _ q ∈ row (mat (numbering S j) D.K) ↔ _
  rw [readPairs _ _ hd.2.2.1]
  simp

private theorem rowSpec (hd : D.Valid) (x : ↥(S.part j) → ℚ) (q : Fin 3 → ℚ) :
    (block hd false).gauge.carrier (x ∘ numbering S j) q ↔
      ∃ z, D.B.RowAt x z ∧ q = triple (D.B.rowTrace z) := by
  rw [Form.represents]
  change Fin.append _ q ∈ row (mat (numbering S j) D.R) ↔ _
  rw [readPairs _ _ hd.2.2.2]
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,⟨z,hz,rfl⟩,rfl⟩

private theorem blockCode {G : Env Ω} {n : Ω → ℕ} {S : ∀ i, TUBlocks (n i)}
    {j : ∀ i, Fin (S i).t} {D : ∀ i, Description (S i) (j i)} (hd : ∀ i, (D i).Valid)
    {b : Ω → Bool} (flag : SP G (fun i ↦ .bit (b i)))
    (len : SP G (fun i ↦ .idx ((S i).part (j i)).card))
    (h : SP G (fun i ↦ (D i).output)) :
    SP G (fun i ↦ (block (hd i) (b i)).gauge.code) := by
  refine Form.compute (V := fun i ↦ block (hd i) (b i)) len ?_
  have K := compute (B := fun i ↦ (D i).K) h.snd.snd.snd.fst
  have R := compute (B := fun i ↦ (D i).R) h.snd.snd.snd.snd
  refine (flag.holds.ite K R).congr fun i ↦ ?_
  cases eq : b i <;> simp [block,form,numbering]

end Padding

namespace Scaled

variable {d : ℕ} {x y : Fin n → ℚ}

private theorem int (z : Fin n → ℤ) : Scaled d (intVec ℚ z) := by
  refine ⟨(d : ℤ) • z,?_⟩
  ext i; simp [intVec]

theorem add (hx : Scaled d x) (hy : Scaled d y) : Scaled d (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩
  rw [smul_add,← ha,← hb]
  ext i; simp [intVec]

theorem sub (hx : Scaled d x) (hy : Scaled d y) : Scaled d (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a-b,?_⟩
  rw [smul_sub,← ha,← hb]
  ext i; simp [intVec]

private theorem pull (hx : Scaled d x) (f : Fin m → Fin n) : Scaled d (x ∘ f) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a ∘ f,funext fun i ↦ congrFun ha (f i)⟩

private theorem mat (hx : Scaled d x) (A : Matrix (Fin m) (Fin n) ℤ) :
    Scaled d (overQ A *ᵥ x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨A *ᵥ a,by rw [← Gauge.cast,ha,mulVec_smul]⟩

private theorem anchors (hx : Scaled d x) (V : Gauge n) (l : Fin n → ℤ) :
    Scaled d (V.base x l) ∧ Scaled d (V.offset x l) := by
  have h : Scaled d (V.shift x l) := ((int l).sub hx).pull V.b
  exact ⟨hx.add (h.mat V.M),h.mat V.F⟩

theorem integer {n : Ω → ℕ} {d : Ω → ℕ} {x : ∀ i, Fin (n i) → ℚ}
    (pos : ∀ i, 0 < d i) (scaled : ∀ i, Scaled (d i) (x i))
    (unit : Fast E (fun _ ↦ Seed.seed true)) (size : Fast E (fun i ↦ .rat (d i)))
    (v : Fast E (fun i ↦ .rats (x i))) :
    ∃ a : ∀ i, Fin (n i) → ℤ, Fast E (fun i ↦ .integerVector (a i)) ∧
      Fast E (fun i ↦ .bit (decide (intVec ℚ (a i) = x i))) ∧
      ∀ i, (∃ b, intVec ℚ b = x i) → intVec ℚ (a i) = x i := by
  choose b hb using scaled
  let a := fun i j ↦ b i j / (d i : ℤ)
  have out : Fast E (fun i ↦ .integerVector (a i)) := by
    refine Fast.isp unit (size.pair v) fun D hs arg ↦ ?_
    have num : SP D (fun i ↦ .integerVector (b i)) := by
      refine arg.snd.len.vector fun _ r j ↦ ?_
      exact ((arg.fst.pull r).mulQ ((arg.snd.pull r).entry j)).congr fun i ↦
        congrArg Value.rat (congrFun (hb i.1) i.2).symm
    have den : SP D (fun i ↦ .rat ((d i : ℤ) : ℚ)) := arg.fst.congr fun _ ↦ by simp
    refine (arg.snd.len.integer hs).vec fun _ r j ↦ ?_
    exact ISP.quotientZ (r.silent hs) ((num.pull r).entry j) (den.pull r)
  refine ⟨a,out,Fast.sp unit (out.pair v) (fun _ z ↦
    (z.fst.vectorEq z.snd).iff (B := fun i ↦ intVec ℚ (a i) = x i) fun _ ↦ Iff.rfl),?_⟩
  rintro i ⟨z,hz⟩
  have eq := hb i
  rw [← hz] at eq
  rw [← hz]
  funext j
  have e : b i j = (d i : ℤ) * z j := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_natCast]
    exact congrFun eq j
  simp only [a,intVec,e,Int.mul_ediv_cancel_left _ (show (d i : ℤ) ≠ 0 by exact_mod_cast (pos i).ne')]

end Scaled

namespace Offers

variable {L : GroupSFM.Labelling.{0} n} (O : Offers L)

def code := Value.pair (.rats O.α) (.pair (.idx O.radius)
  (.vec O.C.size fun j ↦ .pair (.integerVector (O.C.entry j).q)
    (.pair (.groupIndex L.e (O.C.entry j).h) (.pair (.rat (O.C.entry j).c)
      (.integerVector (O.x j))))))

private def Reply (L : GroupSFM.Labelling.{0} n) (U : Gauge n) (d : ℕ)
    (v : Fin n → ℚ) (l u p : Fin n → ℤ) (out : Value) :=
  (out = .pair (.bit false) (.bit false) ∧ ∀ x q, ¬U.carrier (intVec ℚ x - v) q) ∨
    ∃ O : Offers L, out = .pair (.bit true) O.code ∧ O.matchesBlock U d v l u p

variable {n : Ω → ℕ} {U : ∀ i, Gauge (n i)}
  {L : ∀ i, GroupSFM.Labelling.{0} (n i)}
  {l u a p : ∀ i, Fin (n i) → ℤ} {v : ∀ i, Fin (n i) → ℚ} {w d : Ω → ℕ}

private theorem shifts (h : SP E (fun i ↦ (U i).code))
    (origin : SP E (fun i ↦ .rats (v i))) (lo : SP E (fun i ↦ .integerVector (l i))) :
    SP E (fun i ↦ .pair (.rats ((U i).base (v i) (l i))) (.rats ((U i).offset (v i) (l i)))) := by
  have shift : SP E (fun i ↦ .rats ((U i).shift (v i) (l i))) := by
    refine h.snd.snd.len.vector fun D r j ↦ ?_
    have k := (h.snd.snd.pull r).indexAt j
    exact ((lo.pull r).entry (E := D) (j := fun i ↦ (U i.1).b i.2) k).subQ
      ((origin.pull r).entry (E := D) (j := fun i ↦ (U i.1).b i.2) k)
  have M : SP E (fun i ↦ .mat (overQ (U i).M)) := h.fst
  have F : SP E (fun i ↦ .mat (overQ (U i).F)) := h.snd.fst
  have delta := M.mulVec shift
  have base : SP E (fun i ↦ .rats ((U i).base (v i) (l i))) := by
    refine lo.len.vector fun _ r j ↦ ?_
    exact ((origin.pull r).entry j).addQ ((delta.pull r).entry j)
  exact base.both (F.mulVec shift)

private theorem encode
    (T : ∀ i, ((U i).task (l i) (u i) (a i) (p i) (L i) (w i)).Menu)
    (h : SP E (fun i ↦ (U i).code)) (α : SP E (fun i ↦ .rats ((U i).offset (v i) (l i))))
    (hw : SP E (fun i ↦ .idx (w i))) (ha : SP E (fun i ↦ .integerVector (a i)))
    (ht : SP E (fun i ↦ (T i).output)) :
    SP E (fun i ↦ code (L := L i) ⟨(U i).offset (v i) (l i), (U i).r * w i, (T i).C,
      fun j ↦ (U i).recover (a i) ((T i).witness j)⟩) := by
  refine α.both (Q := fun _ _ ↦ True) ((h.snd.snd.len.mul hw).both (Q := fun _ _ ↦ True) ?_)
  refine ht.len.vec fun D r j ↦ ?_
  have entry := (ht.pull r).get (i := fun i ↦ i.2) j
  have x := Gauge.recovery (E := D) (U := fun i ↦ U i.1) (z := fun i ↦ (T i.1).witness i.2)
    (h.pull r) (ha.pull r) entry.snd.snd.snd
  exact entry.fst.both (entry.snd.fst.both (entry.snd.snd.fst.both x))

private theorem run (order : ∀ i, (L i).m ≤ g) (pos : ∀ i, 0 < d i)
    (scaled : ∀ i, Scaled (d i) (v i)) (width : ∀ i j, u i j - l i j ≤ (w i : ℤ))
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (U i).code))
    (t : Fast E (fun i ↦ .idx (w i))) (den : Fast E (fun i ↦ .rat (d i)))
    (origin : Fast E (fun i ↦ .rats (v i))) (lo : Fast E (fun i ↦ .integerVector (l i)))
    (hi : Fast E (fun i ↦ .integerVector (u i))) (profit : Fast E (fun i ↦ .integerVector (p i)))
    (labels : Fast E (fun i ↦ (L i).input)) :
    Solves E (fun i ↦ Reply (L i) (U i) (d i) (v i) (l i) (u i) (p i)) := by
  have offset := Fast.sp unit (h.pair (origin.pair lo)) fun _ z ↦
    shifts (U := U) (v := v) (l := l) z.fst z.snd.fst z.snd.snd
  have scale i := (scaled i).anchors (U i) (l i)
  obtain ⟨a,ha,test,good⟩ := Scaled.integer pos (fun i ↦ (scale i).1) unit den offset.fst
  let J := fun i ↦ (U i).task (l i) (u i) (a i) (p i) (L i) (w i)
  have inputs : Fast E (fun i ↦ (J i).input) :=
    Fast.sp unit (h.pair (t.pair (lo.pair (hi.pair (ha.pair (profit.pair labels)))))) fun _ z ↦
      Gauge.taskCode (U := U) (w := w) (l := l) (u := u) (a := a) (p := p) (L := L) z.fst
        z.snd.fst z.snd.snd.fst z.snd.snd.snd.fst z.snd.snd.snd.snd.fst
        z.snd.snd.snd.snd.snd.fst z.snd.snd.snd.snd.snd.snd
  let C := fun i ↦ intVec ℚ (a i) = (U i).base (v i) (l i)
  refine Solves.branch (C := C) test ?_ ?_
  · obtain ⟨T,ht⟩ := Local.tabulate (E := E.on C) (D := fun i ↦ J i.1) (g := g)
      (fun i ↦ order i.1) (unit.on C) (inputs.on C)
    have data := Fast.sp (unit.on C) (((h.pair (offset.snd.pair (t.pair ha))).on C).pair ht)
      fun D z ↦ encode (E := D) (U := fun i ↦ U i.1) (l := fun i ↦ l i.1)
        (u := fun i ↦ u i.1) (a := fun i ↦ a i.1) (p := fun i ↦ p i.1)
        (L := fun i ↦ L i.1) (v := fun i ↦ v i.1) (w := fun i ↦ w i.1) T
        z.fst.fst z.fst.snd.fst z.fst.snd.snd.fst z.fst.snd.snd.snd z.snd
    have yes := Fast.sp (unit.on C) (unit.on C) fun D _ ↦ Run.yes D
    refine ⟨_,yes.pair data,fun i ↦ .inr
      ⟨⟨(U i.1).offset (v i.1) (l i.1),(U i.1).r*w i.1,(T i).C,
         fun j ↦ (U i.1).recover (a i.1) ((T i).witness j)⟩,
        rfl,(scale i.1).2,(T i).integral,(T i).exchange,
      (T i).bound,?_,?_⟩⟩
    · exact (U i.1).realize (v i.1) (l i.1) (u i.1) (a i.1) (p i.1) (L i.1) (w i.1) i.2 (T i)
    exact (U i.1).dominate (v i.1) (l i.1) (u i.1) (a i.1) (p i.1) (L i.1) (w i.1)
      i.2 (width i.1) (T i)
  have no := Fast.sp unit unit fun D _ ↦ Run.no D
  exact ⟨_,(no.pair no).on _,fun i ↦ .inl ⟨rfl,fun _ _ hx ↦
    i.2 (good i.1 ((U i.1).integral (v i.1) (l i.1) hx))⟩⟩

end Offers
open boxOptimizationOnWholeSpace_aux_parts boxOptimizationOnWholeSpace_aux_reduction
open GroupConstrainedIP.Certificates

private theorem coordinates {S : TUBlocks n} (sys : System S) :
    Function.Bijective (fun a : Σ j, Fin (S.part j).card ↦ coord S a.1 a.2) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change coord S i a = coord S j b at eq
    have e : i = j := by
      by_contra ne
      exact disjoint_left.mp (sys.1.2.1 ne) (Padding.numbering S i a).property
        (show coord S i a ∈ S.part j by rw [eq]; exact (Padding.numbering S j b).property)
    subst j
    exact congrArg (Sigma.mk i) ((Padding.numbering S i).injective (Subtype.ext eq))
  intro k
  obtain ⟨i,h⟩ := sys.2.1 k
  obtain ⟨j,hj⟩ := (Padding.numbering S i).surjective ⟨k,h⟩
  exact ⟨⟨i,j⟩,congrArg Subtype.val hj⟩

private theorem blocksSum {S : TUBlocks n} (sys : System S) {A : Type} [AddCommMonoid A]
    (f : Fin n → A) : (∑ i, ∑ j, f (coord S i j)) = ∑ k, f k := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (coordinates sys)) f, Fintype.sum_sigma]
  rfl

theorem groundedSystem {S : TUBlocks n} (sys : System S) : (grounded S).System := by
  refine ⟨sys.1,sys.2.1,fun _ ↦ rfl,?_⟩
  intro j z hz
  have sub : (S.Λ j).entries ⊆ ((grounded S).Λ j).entries := by
    rintro a (⟨_,e⟩|h)
    · exact .inl ⟨rfl,e⟩
    exact .inr h
  rcases sys.2.2 j z hz with h|⟨x,hx,y,hy,e⟩
  · exact .inl h
  exact .inr ⟨x,sub hx,y,sub hy,e⟩

namespace Region

variable (R : Region)

def active := Value.vec R.S.t fun j ↦ .bit (decide (R.part.block j))

private def admissible (x : Fin R.n → ℤ) :=
  (finiteBox R.B R.l R.u).Feasible (R.S.space R.b) x

private def localPair (x : Fin R.n → ℤ) (j : R.idx) (t : Fin 3 → ℚ) :=
  (R.U j).carrier (intVec ℚ (R.here j x) - R.here j R.B.y₀.val) t

def linked (t : R.idx → Fin 3 → ℚ) :=
  if R.b then
    (∑ j, ∑ a : Fin ((R.D j).B.r+1), t j ⟨a.val, by have := (R.charts.2.1 j).1.1; omega⟩ •
      intVec ℚ ((R.D j).B.a a)) = (0 : Fin R.S.v → ℚ)
  else
    ∃ φ : Fin R.S.v → ℚ, ∀ j, t j = Padding.triple
      ((R.D j).B.rowTrace ((overQ (differences (R.D j).B.a))ᵀ *ᵥ φ))

private theorem trace_inj {v : ℕ} {A : Type} (B : BlockChart v A)
    (hr : B.r ≤ 2) {x y : Fin B.r → ℚ}
    (h : Padding.triple (B.rowTrace x) = Padding.triple (B.rowTrace y)) : x = y := by
  ext i
  let a : Fin 3 := ⟨i.val,by omega⟩
  have ha : a.val < B.r := i.isLt
  have he : a.val < (if B.r = 2 then 3 else B.r) := by split <;> omega
  simpa only [Padding.triple,dite_eq_left he,BlockChart.rowTrace,dite_eq_left ha] using congrFun h a

private theorem space (x : Fin R.n → ℤ) :
    intVec ℚ x - R.B.y₀.val ∈ R.S.space R.b ↔
      ∃ t, R.linked t ∧ ∀ j, R.localPair x j (t j) := by
  let y := intVec ℚ x - R.B.y₀.val
  let z := fun (j : R.idx) (k : ↥(R.S.part j)) ↦ y k
  have sch := R.charts.2.2 y
  cases h : R.b
  · have spec (j : R.idx) (q) : R.localPair x j q ↔
        ∃ θ, (R.D j).B.RowAt (z j) θ ∧ q = Padding.triple ((R.D j).B.rowTrace θ) := by
      unfold localPair U
      rw [h]
      exact Padding.rowSpec (R.charts.2.1 j) (z j) q
    rw [sch.2]
    constructor
    · rintro ⟨φ,hφ⟩
      refine ⟨fun j ↦ Padding.triple
        ((R.D j).B.rowTrace ((overQ (differences (R.D j).B.a))ᵀ *ᵥ φ)),?_,
        fun j ↦ (spec j _).mpr ⟨_,hφ j,rfl⟩⟩
      rw [linked,h,ite_eq_right (by decide)]
      exact ⟨φ,fun _ ↦ rfl⟩
    rintro ⟨t,ht,hx⟩
    rw [linked,h,ite_eq_right (by decide)] at ht
    obtain ⟨φ,hφ⟩ := ht
    refine ⟨φ,fun j ↦ ?_⟩
    obtain ⟨θ,good,eq⟩ := (spec j _).mp (hx j)
    rwa [← trace_inj _ (R.charts.2.1 j).1.1 (eq.symm.trans (hφ j))]
  have spec (j : R.idx) (q) : R.localPair x j q ↔
      z j ∈ kernel (R.D j).B.T ∧ q = Padding.triple ((R.D j).B.kernelTrace (z j)) := by
    unfold localPair U
    rw [h]
    exact Padding.kernelSpec (R.charts.2.1 j) (z j) q
  let t := fun j : R.idx ↦ Padding.triple ((R.D j).B.kernelTrace (z j))
  have eq : R.linked t ↔ (∑ j, (R.D j).B.contribution (z j)) = 0 := by
    rw [linked,h,ite_eq_left rfl]
    simp only [t,Padding.triple,Fin.isLt,dite_eq_left,BlockChart.contribution]
    rfl
  rw [sch.1]
  constructor
  · exact fun e ↦ ⟨t,eq.mpr e.2,fun j ↦ (spec j _).mpr ⟨e.1 j,rfl⟩⟩
  rintro ⟨s,hs,hz⟩
  have e : s = t := funext fun j ↦ ((spec j _).mp (hz j)).2
  exact ⟨fun j ↦ ((spec j _).mp (hz j)).1,eq.mp (e ▸ hs)⟩

private theorem labels (x : Fin R.n → ℤ) :
    (∑ j, label (R.L j) (R.here j x)) = label R.B.labels x :=
  blocksSum R.sys (fun k ↦ x k • R.B.labels.γ k)

private theorem money (x : Fin R.n → ℤ) :
    (∑ j, -((R.here j R.B.profit ⬝ᵥ R.here j x : ℤ) : ℚ)) = -((R.B.profit ⬝ᵥ x : ℤ) : ℚ) := by
  rw [Finset.sum_neg_distrib,← Int.cast_sum]
  exact congrArg (fun a : ℤ ↦ -(a : ℚ)) (blocksSum R.sys (fun k ↦ R.B.profit k * x k))

private theorem feasible (x : Fin R.n → ℤ) :
    R.admissible x ↔ (∃ t, R.linked t ∧ ∀ j, R.localPair x j (t j)) ∧
      (∀ j, R.here j x ∈ Set.Icc (R.here j R.l) (R.here j R.u)) ∧
      label R.B.labels x = R.B.labels.r := by
  rw [← R.space]
  constructor
  · exact fun h ↦ ⟨h.1,fun j ↦ ⟨fun k ↦ h.2.1.1 _ _ rfl,fun k ↦ h.2.1.2 _ _ rfl⟩,h.2.2⟩
  rintro ⟨h,hx,hl⟩
  refine ⟨h,⟨?_,?_⟩,hl⟩
  · intro i z hz
    obtain ⟨⟨j,k⟩,rfl⟩ := (coordinates R.sys).2 i
    exact Option.some.inj hz ▸ (hx j).1 k
  intro i z hz
  obtain ⟨⟨j,k⟩,rfl⟩ := (coordinates R.sys).2 i
  exact Option.some.inj hz ▸ (hx j).2 k

private def response (j : R.idx) :=
  Offers.Reply (R.L j) (R.U j) (factor R.B.y₀) (R.here j R.B.y₀.val)
    (R.here j R.l) (R.here j R.u) (R.here j R.B.profit)

private theorem rejected {j : R.idx} {out : Value} (ok : R.response j out)
    (bad : ¬ ∃ O : Offers (R.L j), out = .pair (.bit true) O.code ∧ R.good j O) : {x | R.admissible x} = ∅ := by
  obtain ⟨_,no⟩ := ok.resolve_right bad
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨⟨t,_,ht⟩,_⟩ := (R.feasible x).mp hx
  exact no _ _ (ht j)

private def perm : (Σ j : R.idx, Fin (R.len j)) ≃ Fin R.n :=
  Equiv.ofBijective _ (coordinates R.sys)

private def glue (x : ∀ j : R.idx, Fin (R.len j) → ℤ) (k : Fin R.n) :=
  let p := R.perm.symm k
  x p.1 p.2

private theorem glued (x : ∀ j : R.idx, Fin (R.len j) → ℤ) (j : R.idx) :
    R.here j (R.glue x) = x j := by
  funext k
  exact congrArg (fun p : Σ j : R.idx, Fin (R.len j) ↦ x p.1 p.2)
    (R.perm.symm_apply_apply ⟨j,k⟩)

private theorem sumGlue (x : ∀ j : R.idx, Fin (R.len j) → ℤ) (l : Fin R.n) :
    (∑ j, ∑ k, if R.perm ⟨j,k⟩ = l then (x j k : ℚ) else 0) =
      (R.glue x l : ℚ) := by
  let v := fun p : Σ j : R.idx, Fin (R.len j) ↦
    if R.perm p = l then (x p.1 p.2 : ℚ) else 0
  change (∑ j, ∑ k, v ⟨j,k⟩) = _
  rw [← Fintype.sum_sigma, sum_eq_single (R.perm.symm l)]
  · simp [v,glue]
  · intro p _ h
    exact ite_eq_right (mt (R.perm.eq_symm_apply.mpr) h)
  · simp

end Region

namespace Catalog

variable (A : Catalog)

abbrev C (j : A.R.idx) : TraceTable A.R.B.labels.G := (A.O j).C

abbrev Pick := ∀ j, Fin (A.C j).size

private def witnesses (s : A.Pick) (j : A.R.idx) := (A.O j).x (s j)

private def point (s : A.Pick) := A.R.glue (A.witnesses s)

def code := Value.vec A.R.S.t fun j ↦ (A.O j).code

def traces (s : A.Pick) (j : A.R.idx) :=
  (A.O j).α + intVec ℚ ((A.C j).entry (s j)).q

def cost (s : A.Pick) := ∑ j, ((A.C j).entry (s j)).c

def tag (s : A.Pick) := ∑ j, ((A.C j).entry (s j)).h

def validPick (s : A.Pick) :=
  A.R.linked (A.traces s) ∧ A.tag s = A.R.B.labels.r

def Result (out : Value) :=
  (out = .pair (.bit false) (.bit false) ∧ ¬ ∃ s, A.validPick s) ∨
  ∃ s : A.Pick, out = .pair (.bit true) (choices s) ∧ A.validPick s ∧
    ∀ a, A.validPick a → A.cost s ≤ A.cost a

private theorem recover (s : A.Pick) (ok : A.validPick s) :
    A.R.admissible (A.point s) ∧ A.cost s = -((A.R.B.profit ⬝ᵥ A.point s : ℤ) : ℚ) := by
  have pair (j : A.R.idx) := (A.valid j).2.2.2.2.1 (s j)
  have eq (j : A.R.idx) : A.R.here j (A.point s) = (A.O j).x (s j) :=
    A.R.glued _ _
  rw [Region.feasible,← A.R.labels,← A.R.money]
  refine ⟨⟨⟨A.traces s,ok.1,fun j ↦ ?_⟩,fun j ↦ ?_,?_⟩,?_⟩
  · rw [Region.localPair,eq]
    exact (pair j).2.2.2
  · rw [eq]
    exact (pair j).1
  · refine Eq.trans ?_ ok.2
    exact sum_congr rfl fun j _ ↦ by rw [eq]; exact (pair j).2.1
  exact sum_congr rfl fun j _ ↦ by rw [eq]; exact (pair j).2.2.1

private theorem lift (x : Fin A.R.n → ℤ) (hx : A.R.admissible x) :
    ∃ s, A.validPick s ∧ A.cost s ≤ -((A.R.B.profit ⬝ᵥ x : ℤ) : ℚ) := by
  obtain ⟨⟨t,ok,loc⟩,box,lab⟩ := (A.R.feasible x).mp hx
  choose s hs using fun j ↦ (A.valid j).2.2.2.2.2 (A.R.here j x) (t j) (box j) (loc j)
  rw [← A.R.money]
  refine ⟨s,⟨?_,?_⟩,sum_le_sum fun j _ ↦ (hs j).2.2⟩
  · have h : t = A.traces s := funext fun j ↦ (hs j).1
    rwa [← h]
  rw [← lab,← A.R.labels]
  exact sum_congr rfl fun j _ ↦ (hs j).2.1.symm

private theorem best (s : A.Pick) (ok : A.validPick s)
    (opt : ∀ a, A.validPick a → A.cost s ≤ A.cost a) :
    MaxReply {x | A.R.admissible x} A.R.B.profit (.pair (.bit true) (.integerVector (A.point s))) := by
  obtain ⟨hx,eq⟩ := A.recover s ok
  refine .inr ⟨_,hx,rfl,fun y hy ↦ ?_⟩
  obtain ⟨a,ha,le⟩ := A.lift y hy
  have h := (opt a ha).trans le
  rw [eq,neg_le_neg_iff] at h
  exact_mod_cast h

variable {A : Ω → Catalog}

private theorem pointCode {s : ∀ i, (A i).Pick}
    (tab : SP E (fun i ↦ (A i).code)) (choice : SP E (fun i ↦ choices (s i))) :
    SP E (fun i ↦ .vec (A i).R.S.t fun j ↦ .integerVector ((A i).witnesses (s i) j)) := by
  refine tab.len.vec fun _ t j ↦ ?_
  have row := ((tab.pull t).get (i := fun i ↦ i.2) j).snd.snd
  have idx := (choice.pull t).get (i := fun i ↦ i.2) j
  exact (row.get (i := fun i ↦ s i.1 i.2) idx).snd.snd.snd

private theorem scatter {n t : Ω → ℕ} {m : ∀ i, Fin (t i) → ℕ}
    {f : ∀ i, ∀ j, Fin (m i j) → Fin (n i)} {x : ∀ i, ∀ j, Fin (m i j) → ℤ}
    {z : ∀ i, Fin (n i) → ℤ}
    (sum : ∀ i l, (∑ j, ∑ k, if f i j k = l then (x i j k : ℚ) else 0) = (z i l : ℚ))
    (len : SP E (fun i ↦ .idx (n i)))
    (col : SP E (fun i ↦ .vec (t i) fun j ↦ .vec (m i j) fun k ↦ .idx (f i j k).val))
    (val : SP E (fun i ↦ .vec (t i) fun j ↦ .integerVector (x i j))) :
    SP E (fun i ↦ .integerVector (z i)) := by
  refine len.vec fun _ r l ↦ ?_
  refine ((val.len.pull r).sumQ (x := fun i j ↦ ∑ k,
    if f i.1 j k = i.2 then (x i.1 j k : ℚ) else 0) ?_).congr
    fun i ↦ congrArg Value.rat (sum i.1 i.2)
  intro _ s j
  have vals := (val.pull (s.trans r)).get (i := fun i ↦ i.2) j
  have cols := (col.pull (s.trans r)).get (i := fun i ↦ i.2) j
  refine vals.len.sumQ fun D u k ↦ ?_
  have a := (cols.pull u).get (i := fun i ↦ i.2) k
  exact (a.eqFin (l.pull (u.trans s))).iteQ ((vals.pull u).entry k) (Run.zeroQ D)

private theorem joinCode {s : ∀ i, (A i).Pick}
    (input : SP E (fun i ↦ (A i).R.S.input)) (tab : SP E (fun i ↦ (A i).code))
    (choice : SP E (fun i ↦ choices (s i))) :
    SP E (fun i ↦ .integerVector ((A i).point (s i))) := by
  refine scatter (n := fun i ↦ (A i).R.n) (t := fun i ↦ (A i).R.S.t)
    (m := fun i ↦ (A i).R.len) (f := fun i ↦ coord (A i).R.S)
    (x := fun i ↦ (A i).witnesses (s i))
    (fun i ↦ (A i).R.sumGlue ((A i).witnesses (s i))) input.fst ?_
    (pointCode (A := A) (s := s) tab choice)
  have blocks := input.snd.snd.snd
  refine blocks.len.vec fun _ r j ↦ ?_
  have mask := ((blocks.pull r).get (i := fun i ↦ i.2) j).fst
  exact mask.orderedIndices (r := fun i ↦ (A i.1).R.len i.2) (fun _ ↦ rfl)

private theorem finish (unit : Fast E (fun _ ↦ Seed.seed true))
    (input : Fast E (fun i ↦ (A i).R.S.input)) (tab : Fast E (fun i ↦ (A i).code))
    (solve : Solves E (fun i ↦ (A i).Result)) :
    Solves E (fun i ↦ MaxReply {x | (A i).R.admissible x} (A i).R.B.profit) := by
  obtain ⟨v,hv,ok⟩ := solve
  let P := fun i ↦ ∃ s, (A i).validPick s
  have shape i : ∃ w, v i = .pair (.bit (decide (P i))) w := by
    rcases ok i with ⟨e,h⟩|⟨s,e,h,_⟩
    · exact ⟨_,by rwa [decide_eq_false (show ¬P i from h)]⟩
    exact ⟨_,by rwa [decide_eq_true (show P i from ⟨s,h⟩)]⟩
  choose w hw using shape
  refine Solves.branch (C := P) (hv.congr hw).fst ?_ ?_
  · choose s eq good opt using fun i : Subtype P ↦
      (ok i.1).resolve_left (fun e ↦ e.2 i.2)
    have y := Fast.sp (unit.on P) (((input.pair tab).on P).pair ((hv.on P).congr eq).snd)
      fun D x ↦ (Run.yes D).both (joinCode (E := D) (A := fun i ↦ A i.1)
        (s := s) x.fst.fst x.fst.snd x.snd)
    exact ⟨_,y,fun i ↦ (A i.1).best (s i) (good i) (opt i)⟩
  have no := Fast.sp unit unit fun D _ ↦ (Run.no D).both (Run.no D)
  refine ⟨_,no.on _,fun i ↦ .inl ⟨Set.eq_empty_of_forall_notMem fun x hx ↦ ?_,rfl⟩⟩
  obtain ⟨s,hs,_⟩ := (A i.1).lift x hx
  exact i.2 ⟨s,hs⟩

end Catalog

namespace Region

def description (R : Region) := Value.vec R.S.t fun j ↦ (R.D j).output

def data (R : Region) :=
  Value.pair R.S.input (.pair R.description (.pair (.bit R.b) (.pair R.B.input
    (.pair (.idx R.w) (.pair (.integerVector R.l) (.integerVector R.u))))))

variable {R : Ω → Region}

private theorem subvector {n m : Ω → ℕ} {x : ∀ i, Fin (n i) → Value}
    {f : ∀ i, Fin (m i) → Fin (n i)}
    (map : SP E (fun i ↦ .vec (m i) fun l ↦ .idx (f i l).val))
    (vec : SP E (fun i ↦ .vec (n i) (x i))) :
    SP E (fun i ↦ .vec (m i) fun l ↦ x i (f i l)) :=
  map.len.vec fun _ r l ↦ (vec.pull r).get (i := fun i ↦ f i.1 i.2)
    ((map.pull r).get (i := fun i ↦ i.2) l)

set_option maxHeartbeats 800000 in
private theorem buildOne {j : ∀ i, (R i).idx}
    (order : ∀ i, (R i).B.labels.m ≤ g)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (R i).data))
    (index : Fast E (fun i ↦ .idx (j i).val)) :
    Solves E (fun i ↦ (R i).response (j i)) := by
  let f := fun i ↦ coord (R i).S (j i)
  have cols : Fast E (fun i ↦ .vec ((R i).len (j i)) fun l ↦ .idx (f i l).val) := by
    refine Fast.sp unit (h.fst.snd.snd.snd.pair index) fun D z ↦ ?_
    have mask := (z.fst.get (i := j) z.snd).fst
    exact mask.orderedIndices (r := fun i ↦ (R i).len (j i)) (fun _ ↦ rfl)
  have gauge : Fast E (fun i ↦ ((R i).U (j i)).code) := by
    refine Fast.sp unit ((h.snd.snd.fst.pair cols).pair (h.snd.fst.pair index)) fun D z ↦ ?_
    exact Padding.blockCode (S := fun i ↦ (R i).S) (j := j) (D := fun i ↦ (R i).D (j i))
      (b := fun i ↦ (R i).b) (fun i ↦ (R i).charts.2.1 _) z.fst.fst z.fst.snd.len
      (z.snd.fst.get (i := j) z.snd.snd)
  have box := h.snd.snd.snd.fst
  have limits := h.snd.snd.snd.snd
  have sub {x : ∀ i, Fin (R i).n → Value} (v : Fast E (fun i ↦ .vec (R i).n (x i))) :
      Fast E (fun i ↦ .vec ((R i).len (j i)) fun l ↦ x i (f i l)) :=
    Fast.sp unit (cols.pair v) fun _ a ↦ subvector (f := f) a.fst a.snd
  have lab := box.snd.snd.snd.snd
  have factorCode := Fast.sp unit box.fst fun _ a ↦ factors (v := fun i ↦ (R i).B.y₀) a
  have val := Fast.sp unit box.fst fun _ a ↦ a.fractionValues (w := fun i ↦ (R i).B.y₀)
  have scaled i : Scaled (factor (R i).B.y₀) (R i).B.y₀.val := ⟨_,cleared _⟩
  exact Offers.run (g := g) (U := fun i ↦ (R i).U (j i)) (L := fun i ↦ (R i).L (j i))
    (v := fun i ↦ (R i).here (j i) (R i).B.y₀.val) (l := fun i ↦ (R i).here (j i) (R i).l)
    (u := fun i ↦ (R i).here (j i) (R i).u) (p := fun i ↦ (R i).here (j i) (R i).B.profit)
    (d := fun i ↦ factor (R i).B.y₀) (w := fun i ↦ (R i).w)
    order (fun i ↦ positive _) (fun i ↦ (scaled i).pull (f i))
    (fun i k ↦ (R i).small (f i k)) unit gauge limits.fst factorCode (sub val)
    (sub limits.snd.fst) (sub limits.snd.snd) (sub box.snd.snd.snd.fst)
    (lab.fst.pair ((sub lab.snd.fst).pair lab.snd.snd))

def Combine (g q : ℕ) :=
  ∀ {Ω : Type 1} {E : Env Ω} (A : Ω → Catalog),
    (∀ i, (A i).R.B.labels.m ≤ g) → (∀ i, (A i).R.part.piece.linkGraph.PackingAtMost q) →
    Fast E (fun _ ↦ Seed.seed true) → Fast E (fun i ↦ (A i).R.data) →
    Fast E (fun i ↦ (A i).R.active) → Fast E (fun i ↦ (A i).code) →
    Solves E (fun i ↦ (A i).Result)

private theorem prepare {q : ℕ} (combine : Combine g q)
    (order : ∀ i, (R i).B.labels.m ≤ g) (pack : ∀ i, (R i).part.piece.linkGraph.PackingAtMost q)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (R i).data))
    (active : Fast E (fun i ↦ (R i).active)) :
    Solves E (fun i ↦ MaxReply {x | (R i).admissible x} (R i).B.profit) := by
  have count := Fast.sp unit h.snd.fst fun _ a ↦ a.len
  obtain ⟨v,hv,spec⟩ := count.tab (P := fun i ↦ (R i).response) fun D r j ↦
    buildOne (E := D) (R := fun i ↦ R i.1) (j := fun i ↦ i.2) (g := g)
      (fun i ↦ order i.1) (r unit) (r h) j
  let ok := fun i j ↦ ∃ O : Offers ((R i).L j), v i j = .pair (.bit true) O.code ∧ (R i).good j O
  let P := fun i ↦ ∀ j, ok i j
  have shape i j : ∃ w, v i j = .pair (.bit (decide (ok i j))) w := by
    by_cases a : ok i j
    · rw [decide_eq_true a]
      obtain ⟨O,e,_⟩ := a
      exact ⟨_,e⟩
    rw [decide_eq_false a]
    exact ⟨_,((spec i j).resolve_right a).1⟩
  choose w hw using shape
  have test : Fast E (fun i ↦ .bit (decide (P i))) := by
    refine Fast.sp unit hv fun _ z ↦ z.len.all (R := ok) fun _ r j ↦ ?_
    exact (((z.pull r).get (i := fun i ↦ i.2) j).congr fun i ↦ hw i.1 i.2).fst
  refine Solves.branch (C := P) test ?_ ?_
  · choose O eq good using fun i : Subtype P ↦ i.2
    let A := fun i : Subtype P ↦ Catalog.mk (R i.1) (O i) (good i)
    have tab : Fast (E.on P) (fun i ↦ (A i).code) := by
      refine Fast.sp (unit.on P) (hv.on P) fun _ z ↦ z.len.vec fun _ r j ↦ ?_
      exact (((z.pull r).get (i := fun i ↦ i.2) j).congr fun i ↦ eq i.1 i.2).snd
    exact Catalog.finish (A := A) (unit.on P) (h.fst.on P) tab
      (combine A (fun i ↦ order i.1) (fun i ↦ pack i.1) (unit.on P) (h.on P) (active.on P) tab)
  have no := Fast.sp unit unit fun D _ ↦ (Run.no D).both (Run.no D)
  refine ⟨_,no.on _,fun i ↦ .inl ⟨?_,rfl⟩⟩
  obtain ⟨j,hj⟩ := not_forall.mp i.2
  exact (R i.1).rejected (spec i.1 j) hj

end Region

private def originalEdge (S : TUBlocks n) :
    {e : (grounded S).Link // (grounded S).IsLink e} ↪ {e : S.Link // S.IsLink e} where
  toFun e := ⟨⟨e.1.source,e.1.u,e.1.w,e.1.a,e.1.b⟩,by
    obtain ⟨⟨s,u,v,a,b⟩,h⟩ := e
    cases s <;> exact h⟩
  inj' := by
    rintro ⟨⟨s,u,v,b,c⟩,h⟩ ⟨⟨s',u',v',b',c'⟩,h'⟩ eq
    have e := congrArg Subtype.val eq
    change (⟨s,u,v,b,c⟩ : S.Link) = ⟨s',u',v',b',c'⟩ at e
    cases e
    rfl

private theorem groundedPacking {S : TUBlocks n} {q : ℕ} (pack : ComponentPacking S.linkGraph q) :
    ComponentPacking (grounded S).linkGraph q := by
  rintro v ⟨C,h,pw⟩
  refine pack v ⟨fun i ↦ ⟨(C i).length,(C i).positive,(C i).vertex,
    (C i).edge.trans (originalEdge S),(C i).follows⟩,fun i ↦ ⟨(h i).1,fun j ↦ ?_⟩,pw⟩
  refine Relation.ReflTransGen.mono ?_ _ _ ((h i).2 j)
  rintro u w ⟨e,he⟩
  exact ⟨originalEdge S e,he⟩

private structure Plan (g q : ℕ) where
  n : ℕ
  S : TUBlocks n
  D : ∀ j, Description S j
  b : Bool
  B : Box n
  l : Fin n → ℤ
  u : Fin n → ℤ
  sys : System S
  charts : Charts S D
  pack : ComponentPacking S.linkGraph (q+1)
  order : B.labels.m ≤ g
  small : ∀ k, u k - l k ≤ ((2*(n+g-1)*2^q : ℕ) : ℤ)

namespace Plan

variable {q : ℕ} (P : Plan g q)

private def C := finiteBox P.B P.l P.u

private def a (k : Fin (P.S.v+1)) := Part.slot (grounded P.S) k

private def restricted (k : Fin (P.S.v+1)) (r : Fin P.B.labels.m) :=
  (P.a k).domain P.C (P.B.labels.e r)

private def region (k : Fin (P.S.v+1)) (r : Fin P.B.labels.m) : Region where
  n := P.n
  S := P.S
  D := P.D
  sys := P.sys
  charts := P.charts
  slot := k
  b := P.b
  B := P.restricted k r
  l := (P.a k).cut P.l
  u := (P.a k).cut P.u
  w := 2*(P.n+g-1)*2^q
  small j := by
    by_cases h : (P.a k).keep j
    · simpa [Part.cut,h] using P.small j
    simp [Part.cut,h]
  frozen j h := by
    change ¬ (P.a k).keep j at h
    simp [restricted,Part.domain,IP.Fractions.val,Part.cut,h]

private theorem domainEq (k : Fin (P.S.v+1)) (r : Fin P.B.labels.m) :
    finiteBox (P.restricted k r) ((P.a k).cut P.l) ((P.a k).cut P.u) = P.restricted k r := by
  have l : some ∘ (P.a k).cut P.l = (P.restricted k r).lower := by
    funext j
    by_cases h : (P.a k).keep j <;> simp [Part.cut,restricted,Part.domain,C,finiteBox,h]
  have u : some ∘ (P.a k).cut P.u = (P.restricted k r).upper := by
    funext j
    by_cases h : (P.a k).keep j <;> simp [Part.cut,restricted,Part.domain,C,finiteBox,h]
  unfold finiteBox
  rw [l,u]

private theorem condition (k : Fin (P.S.v+1)) (r : Fin P.B.labels.m) (x : Fin P.n → ℤ) :
    (P.region k r).admissible x ↔ (P.restricted k r).Feasible ((P.a k).piece.space P.b) x := by
  change (finiteBox (P.restricted k r) ((P.a k).cut P.l) ((P.a k).cut P.u)).Feasible
    ((grounded P.S).space P.b) x ↔ _
  rw [P.domainEq]
  let B := P.restricted k r
  let y := fun j ↦ (x j : ℚ) - B.y₀.val j
  have fixed (h : IP.Within B.lower B.upper x) : (P.a k).cut y = y := by
    funext j
    by_cases hj : (P.a k).keep j
    · exact ite_eq_left hj
    have e : x j = 0 := le_antisymm (h.2 j 0 (ite_eq_right hj)) (h.1 j 0 (ite_eq_right hj))
    simp [y,B,restricted,Part.domain,Part.cut,hj,IP.Fractions.val,e]
  have pr := (P.a k).project (groundedSystem P.sys) P.b y
  constructor
  · intro h
    have e := pr.1 h.1
    rw [fixed h.2.1] at e
    exact ⟨e,h.2⟩
  intro h
  have e := pr.2 h.1
  rw [fixed h.2.1] at e
  exact ⟨e,h.2⟩

private def input := Value.pair P.S.input (.pair (.vec P.S.t fun j ↦ (P.D j).output)
  (.pair (.bit P.b) (.pair P.B.input (.pair (.integerVector P.l) (.integerVector P.u)))))

variable {P : Ω → Plan g q}

private theorem system (input : SP E (fun i ↦ (P i).input)) :
    SP E (fun i ↦ .pair (grounded (P i).S).terminalMask (grounded (P i).S).input) := by
  have v := input.fst.snd.snd.snd
  have mask : SP E (fun i ↦ (grounded (P i).S).terminalMask) := by
    refine v.len.vec fun _ r j ↦ ?_
    have row := ((v.pull r).get (i := fun i ↦ i.2) j).snd.snd
    exact row.len.vec fun _ t k ↦ ((row.pull t).get (i := fun i ↦ i.2) k).fst
  refine mask.both (Q := fun _ _ ↦ True) (input.fst.fst.both (Q := fun _ _ ↦ True)
    (input.fst.snd.fst.both (Q := fun _ _ ↦ True) (input.fst.snd.snd.fst.both
      (Q := fun _ _ ↦ True) (v.len.vec ?_))))
  intro D r j
  have row := (v.pull r).get (i := fun i ↦ i.2) j
  exact row.fst.both ((Run.yes D).both row.snd.snd)

private theorem box (input : SP E (fun i ↦ (P i).input)) :
    SP E (fun i ↦ .pair (P i).C.boundMask (P i).C.input) := by
  have base := input.snd.snd.snd.fst
  have bounds := input.snd.snd.snd.snd
  have mask : SP E (fun i ↦ (P i).C.boundMask) :=
    bounds.fst.len.vec fun D _ _ ↦ (Run.yes D).both (Run.yes D)
  have ends {v : ∀ i, Fin (P i).n → ℤ} (x : SP E (fun i ↦ .integerVector (v i))) :
      SP E (fun i ↦ .vec (P i).n fun j ↦ Box.endpoint (some (v i j))) :=
    x.len.vec fun D r j ↦ (Run.yes D).both ((x.pull r).entry j)
  exact mask.both (base.fst.both ((ends bounds.fst).both
    ((ends bounds.snd).both base.snd.snd.snd)))

private theorem cutCode {k : ∀ i, Fin ((P i).S.v+1)} {x : ∀ i, Fin (P i).n → ℤ}
    (mask : SP E (fun i ↦ .vec (P i).n fun j ↦ .bit (decide (((P i).a (k i)).keep j))))
    (v : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (((P i).a (k i)).cut (x i))) := by
  refine v.len.vec fun D r j ↦ ?_
  have t := (mask.pull r).get (i := fun i ↦ i.2) j
  refine (t.ite ((v.pull r).get (i := fun i ↦ i.2) j) (Run.zeroQ D)).congr fun i ↦ ?_
  by_cases a : ((P i.1).a (k i.1)).keep i.2 <;> simp [Part.cut,a]

private theorem source {k : ∀ i, Fin ((P i).S.v+1)} {r : ∀ i, Fin (P i).B.labels.m}
    (input : SP E (fun i ↦ (P i).input)) (hk : SP E (fun i ↦ .idx (k i).val))
    (hr : SP E (fun i ↦ .idx (r i).val)) :
    SP E (fun i ↦ .pair ((P i).region (k i) (r i)).active ((P i).region (k i) (r i)).data) := by
  have h := system (P := P) input
  have sys i := groundedSystem (P i).sys
  have flags := Part.flags (S := fun i ↦ grounded (P i).S) (k := k) sys h.snd.snd.snd.fst.len h.fst hk
  have keep := Part.maskCode (S := fun i ↦ grounded (P i).S) (k := k) sys h.fst h.snd hk
  have D := Part.Table.domainCode (S := fun i ↦ grounded (P i).S) (j := k)
    (B := fun i ↦ (P i).C) (r := r) (box (P := P) input) keep hr
  have w := ((Run.const E 2).mul ((input.fst.fst.add (Run.const E g)).sub (Run.one E))).mul
    (Run.const E (2^q))
  have z := input.snd.snd.snd.snd
  exact flags.both (input.fst.both (input.snd.fst.both (input.snd.snd.fst.both
    (D.snd.both (w.both ((cutCode (P := P) (k := k) keep z.fst).both
      (cutCode (P := P) (k := k) keep z.snd)))))))

private theorem single (combine : Region.Combine g (q+1))
    {k : ∀ i, Fin ((P i).S.v+1)} {r : ∀ i, Fin (P i).B.labels.m}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (P i).input))
    (hk : Fast E (fun i ↦ .idx (k i).val)) (hr : Fast E (fun i ↦ .idx (r i).val)) :
    Solves E (fun i ↦ Returns (((P i).restricted (k i) (r i)).Correct
      (((P i).a (k i)).piece.space (P i).b))) := by
  let R := fun i ↦ (P i).region (k i) (r i)
  have data := Fast.sp unit (h.pair (hk.pair hr)) fun D z ↦
    source (P := P) (k := k) (r := r) z.fst z.snd.fst z.snd.snd
  have pack i : (R i).part.piece.linkGraph.PackingAtMost (q+1) :=
    ((Part.components (groundedSystem (P i).sys) (groundedPacking (P i).pack)).1
      (finSuccEquiv _ (k i))).2
  obtain ⟨v,hv,ok⟩ := Region.prepare (R := R) combine (fun i ↦ (P i).order) pack unit data.snd data.fst
  let C := fun i ↦ (P i).restricted (k i) (r i)
  let L := fun i ↦ ((P i).a (k i)).piece.space (P i).b
  refine tagged (A := fun i v ↦ ∃ x, v = .integerVector x ∧ (C i).Correct (L i) (.optimal x))
    (B := fun i _ ↦ (C i).Correct (L i) .infeasible) hv ?_ ?_ ?_
  · intro i
    have e := (P i).condition (k i) (r i)
    rcases ok i with ⟨empty,eq⟩|⟨x,hx,eq,opt⟩
    · exact .inr ⟨_,eq,fun y hy ↦ Set.eq_empty_iff_forall_notMem.mp empty _ ((e y).mpr hy)⟩
    exact .inl ⟨_,eq,x,rfl,(e x).mp hx,fun y hy ↦ opt _ ((e y).mpr hy)⟩
  · intro T w hw good
    choose x eq best using good
    have y := Fast.sp (unit.on T) hw fun D z ↦ (Run.yes D).both ((Run.no D).both z)
    exact ⟨_,y,fun i ↦ ⟨.optimal _,by rw [eq i]; rfl,best i⟩⟩
  intro T w hw bad
  have no := Fast.sp (unit.on T) hw fun D _ ↦ (Run.no D).both (Run.no D)
  exact ⟨_,no,fun i ↦ ⟨.infeasible,rfl,bad i⟩⟩

private theorem solveRow (combine : Region.Combine g (q+1)) {k : ∀ i, Fin ((P i).S.v+1)}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (P i).input))
    (hk : Fast E (fun i ↦ .idx (k i).val)) :
    Solves E (fun i ↦ Part.Table.Row (grounded (P i).S) (P i).b (P i).C (k i)) := by
  have count := Fast.sp unit h.snd.snd.snd.fst.snd.snd.snd.snd.fst fun _ z ↦ z.len
  let entries (i) r := ((P i).restricted (k i) r).Correct (((P i).a (k i)).piece.space (P i).b)
  suffices rows : ∃ v : ∀ i, Fin (P i).B.labels.m → Value,
      Fast E (fun i ↦ .vec (P i).B.labels.m (v i)) ∧
      ∀ i r, ∃ a, v i r = (Part.Table.view a).data ∧ entries i r a by
    obtain ⟨v,hv,ok⟩ := rows
    choose a same good using ok
    exact ⟨_,hv,fun i ↦ ⟨a i,congrArg _ (funext (same i)),good i⟩⟩
  refine Fast.tab (P := fun i r v ↦ ∃ a, v = (Part.Table.view a).data ∧ entries i r a) count ?_
  intro D l j
  obtain ⟨v,hv,good⟩ := single (E := D) (P := fun i ↦ P i.1) (k := fun i ↦ k i.1)
    (r := fun i ↦ i.2) combine (l unit) (l h) (l hk) j
  choose a eq valid using good
  have code := Fast.sp (l unit) ((l h.fst.fst).pair (hv.congr eq)) fun _ z ↦
    Part.Table.encode (A := a) z.fst z.snd
  exact ⟨_,code,fun i ↦ ⟨a i,rfl,valid i⟩⟩

private theorem solve (combine : Region.Combine g (q+1))
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (P i).input)) :
    Solves E (fun i ↦ Returns ((P i).C.Correct ((P i).S.space (P i).b))) := by
  have count := Fast.sp unit h.fst.snd.snd.fst fun D z ↦ z.len.add (Run.const D 1)
  obtain ⟨v,hv,ok⟩ := count.tab (P := fun i ↦ Part.Table.Row (grounded (P i).S) (P i).b (P i).C)
    fun D l k ↦ solveRow (E := D) (P := fun i ↦ P i.1) (k := fun i ↦ i.2)
      combine (l unit) (l h) k
  choose T same valid using ok
  have tail := h.snd.snd.snd.fst.snd.snd.snd
  exact Part.Table.finish (S := fun i ↦ grounded (P i).S) (B := fun i ↦ (P i).C)
    (T := T) (b := fun i ↦ (P i).b) (fun i ↦ groundedSystem (P i).sys) valid unit tail.snd
    tail.fst (hv.congr fun i ↦ congrArg _ (funext (same i)))

theorem reduce (combine : Region.Combine g (q+1)) : Tables g q := by
  intro Ω E n S D b B l u sys charts pack order _ width unit input desc flag box lo hi
  let P := fun i ↦ Plan.mk (g := g) (q := q) (n i) (S i) (D i) (b i) (B i)
    (l i) (u i) (sys i) (charts i) (pack i) (order i) (width i)
  exact finiteAnswer (B := B) (l := l) (u := u) (L := fun i ↦ (S i).space (b i)) unit
    (solve (P := P) combine unit (input.pair (desc.pair (flag.pair (box.pair (lo.pair hi))))))

end Plan

namespace Terminal

private theorem ne (u : Fin n) (ε : ℤˣ) : signedUnit u ε ≠ 0 := by
  intro h
  exact ε.ne_zero (by simpa [signedUnit] using congrFun h u)

theorem injective : Function.Injective (@vec n) := by
  rintro (_|⟨u,a⟩) (_|⟨v,b⟩) h
  · rfl
  · exact (ne v b h.symm).elim
  · exact (ne u a h).elim
  have e : u = v := by
    by_contra huv
    exact a.ne_zero (by simpa [vec,signedUnit,huv] using congrFun h u)
  subst v
  have ab : a = b := Units.ext (by simpa [vec,signedUnit] using congrFun h u)
  rw [ab]

private theorem read_vec (e : End n) : read (vec e) = e := by
  have h : ∃ a : End n, vec a = vec e := ⟨e,rfl⟩
  rw [read,dite_eq_left h]
  exact injective h.choose_spec

theorem zero : read (0 : Fin n → ℤ) = none := read_vec none

variable (R : Region) (j : R.idx)

theorem listed (i : Fin 3) :
    raw R j i = 0 ∨ ∃ u a, (R.S.Λ j).sign u = some a ∧ raw R j i = signedUnit u a := by
  unfold raw
  split
  · have h := (R.charts.2.1 j).1.2.1
    split at h
    · exact .inl (by rw [h.2]; rfl)
    have mem : (R.D j).B.a ⟨i.val,by assumption⟩ ∈ (R.S.Λ j).entries := by
      rw [← h.2]
      exact Set.mem_range_self _
    exact mem.imp_left And.right
  exact .inl rfl

theorem actual (i : Fin 3) : vec (y R j i) = col R j i := by
  unfold y col
  split
  · rcases listed R j i with e|⟨u,a,_,e⟩
    · rw [e,zero]; rfl
    rw [e,show signedUnit u a = vec (some (u,a)) from rfl, read_vec]
  rw [zero]; rfl

theorem sign {i : Fin 3} {u : Fin R.S.v} {a : ℤˣ} (h : y R j i = some (u,a)) :
    R.part.block j ∧ (R.S.Λ j).sign u = some a := by
  have e := actual R j i
  rw [h,col] at e
  split at e
  · refine ⟨by assumption,?_⟩
    rcases listed R j i with v|⟨w,b,hw,v⟩
    · exact (ne u a (e.trans v)).elim
    have eq : (some (u,a) : End R.S.v) = some (w,b) := injective (e.trans v)
    cases eq
    exact hw
  exact (ne u a e).elim

theorem present {i : Fin 3} {u : Fin R.S.v} {a : ℤˣ} (h : y R j i = some (u,a)) :
    (R.part.piece.Λ j).sign u = some a := by
  obtain ⟨on,ha⟩ := sign R j h
  change (if R.part.block j then (grounded R.S).Λ j else _).sign u = _
  rw [ite_eq_left on]
  exact ha

private theorem distinct {i i' : Fin 3} {u : Fin R.S.v} {a b : ℤˣ}
    (h : y R j i = some (u,a)) (h' : y R j i' = some (u,b)) : i = i' := by
  obtain ⟨on,ha⟩ := sign R j h
  have e : a = b := Option.some.inj (ha.symm.trans (sign R j h').2)
  subst b
  have readAt (s : Fin 3) (hs : y R j s = some (u,a)) :
      ∃ v, (R.D j).B.a v = signedUnit u a ∧ v.val = s.val := by
    have eq := (actual R j s).symm
    rw [hs,col,ite_eq_left on,raw] at eq
    split at eq
    · exact ⟨_,eq,rfl⟩
    exact (ne u a eq.symm).elim
  obtain ⟨k,hk,ek⟩ := readAt i h
  obtain ⟨l,hl,el⟩ := readAt i' h'
  have H := (R.charts.2.1 j).1.2.1
  split at H
  · rw [H.2] at hk
    exact (ne u a hk.symm).elim
  exact Fin.ext (ek.symm.trans ((congrArg Fin.val (H.1 (hk.trans hl.symm))).trans el))

theorem inactive (A : Catalog) (s : A.Pick) (j : A.R.idx) (off : ¬A.R.part.block j) :
    A.traces s j = 0 := by
  obtain ⟨box,_,_,z,hx,hz⟩ := (A.valid j).2.2.2.2.1 (s j)
  have e : z = 0 := by
    ext k
    let l := (A.R.U j).b k
    have notin : ¬A.R.part.keep (coord A.R.S j l) :=
      mt (A.R.part.same (groundedSystem A.R.sys) (Padding.numbering A.R.S j l).property).mp off
    obtain ⟨v,lo,hi⟩ := A.R.frozen _ notin
    have h : (A.O j).x (s j) l = 0 :=
      le_antisymm ((box.2 l).trans_eq hi) (lo.symm.trans_le (box.1 l))
    have e := congrFun hx l
    rw [Gauge.read] at e
    simpa [Region.here,l,intVec,h,v] using e
  rw [e,mulVec_zero] at hz
  exact hz.symm

def dummy (i : Fin 3) : End n → Fin (n+3) × ℤˣ
  | some (v,a) => (Fin.castAdd 3 v,a)
  | none => (Fin.natAdd n i,1)

/-- Send an unused position to its own extra balance vertex. -/
def kernel (j : R.idx) : Placement (R.S.v+3) :=
  fun i ↦ some (dummy i (y R j i))

theorem placed (C : TraceTable G) : Placed (kernel R j) C := by
  constructor
  · intro i i' u a b hi hi'
    simp only [kernel,Option.some.injEq] at hi hi'
    have e := congrArg Prod.fst (hi.trans (show (u,a) = (u,a) from rfl))
    have v : (dummy i (y R j i)).1 = (dummy i' (y R j i')).1 :=
      e.trans (congrArg Prod.fst hi').symm
    cases h : y R j i with
    | none =>
      cases h' : y R j i' with
      | none => simpa [h,h',dummy] using v
      | some x =>
        have eq := congrArg Fin.val v
        simp [h,h',dummy] at eq
        omega
    | some x =>
      cases h' : y R j i' with
      | none =>
        have eq := congrArg Fin.val v
        simp [h,h',dummy] at eq
        omega
      | some z =>
        obtain ⟨w,c⟩ := x
        obtain ⟨v',d⟩ := z
        have eq : w = v' := by simpa [h,h',dummy] using v
        subst v'
        exact distinct R j h h'
  intro i h
  simp [kernel] at h

private theorem base (i : Fin 3) (u : Fin R.S.v) :
    vec (kernel R j i) (Fin.castAdd 3 u) = col R j i u := by
  rw [← actual R j i]
  cases h : y R j i with
  | none =>
    have ne : Fin.castAdd 3 u ≠ Fin.natAdd R.S.v i := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    simp [kernel,h,dummy,vec,signedUnit,ne]
  | some z =>
    obtain ⟨v,b⟩ := z
    simp [kernel,h,dummy,vec,signedUnit]

private theorem trim (A : Catalog) (s : A.Pick) (j : A.R.idx) :
    (∑ a : Fin ((A.R.D j).B.r+1), A.traces s j
      ⟨a.val,by have := (A.R.charts.2.1 j).1.1; omega⟩ • intVec ℚ ((A.R.D j).B.a a)) =
    ∑ i, A.traces s j i • intVec ℚ (col A.R j i) := by
  by_cases h : A.R.part.block j
  · let f : Fin ((A.R.D j).B.r+1) → Fin 3 :=
      fun a ↦ ⟨a.val,by have := (A.R.charts.2.1 j).1.1; omega⟩
    refine Fintype.sum_of_injective f (fun _ _ e ↦ Fin.ext (congrArg (@Fin.val 3) e)) _ _ ?_ ?_
    · intro i hi
      have notin : ¬ i.val < (A.R.D j).B.r+1 := fun hi' ↦ hi ⟨⟨i.val,hi'⟩,rfl⟩
      simp [col,h,raw,notin,show intVec ℚ (0 : Fin A.R.S.v → ℤ) = 0 by ext; simp [intVec]]
    intro a
    simp only [col,h,ite_eq_left,raw,f,dite_eq_left a.isLt]
  simp [inactive A s j h]

def target (A : Catalog) : Fin A.R.S.v → ℚ :=
  -(∑ j, ∑ i, (A.O j).α i • intVec ℚ (col A.R j i))

def flow (A : Catalog) (s : A.Pick) :=
  balance (kernel A.R) (fun j ↦ ((A.C j).entry (s j)).q)

theorem expand (A : Catalog) (s : A.Pick) :
    flow A s = ∑ j, ∑ i, ((A.C j).entry (s j)).q i • vec (kernel A.R j i) := by
  unfold flow balance
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  rfl

theorem kernel_eq (A : Catalog) (h : A.R.b = true) (s : A.Pick) :
    A.R.linked (A.traces s) ↔ intVec ℚ (flow A s ∘ Fin.castAdd 3) = target A := by
  have eq : intVec ℚ (flow A s ∘ Fin.castAdd 3) =
      ∑ j, ∑ i, intVec ℚ ((A.C j).entry (s j)).q i • intVec ℚ (col A.R j i) := by
    rw [expand]
    ext u
    simp [intVec,Finset.sum_apply,base]
  rw [Region.linked,h,ite_eq_left rfl,eq,target]
  simp_rw [trim A s]
  simp only [Catalog.traces,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  rw [add_comm,eq_neg_iff_add_eq_zero]

end Terminal
end boxOptimizationOnWholeSpace_aux_tables
end GroupOptimization.DeltaModularIP.StableBox
end
