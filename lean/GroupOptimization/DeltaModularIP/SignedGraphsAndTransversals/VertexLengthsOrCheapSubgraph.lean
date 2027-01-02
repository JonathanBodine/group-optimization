import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.CertifiedCheapSurvivingSubgraphs
import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.MultiplicativeWeightsHelpers
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace vertexLengthsOrCheapSubgraph_aux_lists

open VertexLengths Finset

variable {n m g cdl : ℕ} {G : Type} [AddCommGroup G] {Γ : GainMultidigraph (Fin n) (Fin m) G}
  {w : Fin m → ℚ} {a₀ : ℚ}

private lemma budget_eq (g cdl : ℕ) :
    P g cdl 0 = 4 * P g cdl (cdl+1) := by
  simp only [P, Nat.add_one_ne_zero, ↓reduceIte]

private lemma charges {p : ℕ} {out : Value} {y : Fin n → ℚ}
    (e : out = .pair (.bit true) (.rats y)) (hy : Charges Γ w a₀ p y) :
    TollOutput Γ w a₀ p out := by
  exact Or.inl ⟨y,e,hy⟩

private lemma frequency {α : Type} (L : List α) (p : α → Bool) :
    (univ.filter fun i ↦ p (L.get i)).card = L.countP p := by
  exact (List.countP_ofFn L.get p).symm.trans (by rw [List.ofFn_get])

private lemma cycles {b : ℕ} {out : Value} (hn : 0 < n)
    (h : WeightsReply Γ w a₀ b out) : TollOutput Γ w a₀ (4*b) out := by
  rcases h with ⟨y,ho,hy⟩ | ⟨C,ho,cheap,load⟩
  · exact charges ho hy
  refine Or.inr ⟨List.ofFn C,⟨hn,List.length_ofFn,?_,?_⟩,?_⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact cheap _
  · intro v
    rw [List.countP_ofFn]
    simpa using (load v).le
  · rw [ho]
    refine congrArg (Value.pair (.bit false)) (Value.vec_eq List.length_ofFn.symm ?_)
    intro i j e
    simp [← e]

private lemma union_cost {A B : Type} [DecidableEq B] (s : Finset A) (F : A → Finset B)
    (c : B → ℚ) (hw : 0 ≤ c) :
    ∑ a ∈ s.biUnion F, c a ≤ ∑ i ∈ s, ∑ a ∈ F i, c a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hw i)

private lemma disjoint (hw : 0 ≤ w) (ha : 0 < a₀) (C : Fin (cdl+1) → SimpleCycle Γ)
    (cheap : ∀ i, (C i).gain ≠ 0 ∧ ((C i).arcs.map w).sum < a₀)
    (disj : Pairwise fun i j ↦ Disjoint (C i).verts (C j).verts) :
    SurvivingSubgraph Γ (fun e ↦ (w e : ℝ)) a₀ g cdl := by
  let F (i) := (C i).arcs.toFinset
  refine ⟨univ.biUnion F,?_,?_⟩
  · have ub (i) : ∑ a ∈ F i, w a ≤ a₀ := by
      let A := (C i).arcs
      have p := ((List.dedup_sublist A).map w).sum_le_sum (by
        intro x hx
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        exact hw e)
      rw [← List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_dedup] at p
      exact p.trans (cheap i).2.le
    have le : cdl+1 ≤ VertexLengths.F₀ g cdl := by
      unfold F₀ cTol
      exact (Nat.le_mul_of_pos_left (cdl+1) (by positivity : 0 < 3*(g*cdl+1))).trans
        (Nat.le_add_left _ _)
    suffices (∑ e ∈ univ.biUnion F, w e) ≤ (VertexLengths.F₀ g cdl : ℚ) * a₀ by
      have weight := (Rat.cast_le (K := ℝ)).mpr this
      push_cast at weight
      exact weight
    calc
      _ ≤ ∑ i, ∑ a ∈ F i, w a := union_cost _ _ _ hw
      _ ≤ ∑ _ : Fin (cdl+1), a₀ := sum_le_sum fun i _ ↦ ub i
      _ = ((cdl+1 : ℕ) : ℚ)*a₀ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast le) ha.le
  intro X hx
  have avoid : ∃ i, Disjoint (C i).verts X := by
    by_contra! no
    choose x h using fun i ↦ not_disjoint_iff_nonempty_inter.mp (no i)
    let f : Fin (cdl+1) → X := fun i ↦ ⟨x i,(mem_inter.mp (h i)).2⟩
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact disjoint_left.mp (disj ne) (mem_inter.mp (h i)).1
        ((show x i = x j from congrArg Subtype.val eq).symm ▸ (mem_inter.mp (h j)).1)
    have le := Fintype.card_le_of_injective _ inj
    simp at le
    omega
  obtain ⟨i,hi⟩ := avoid
  exact ⟨C i,(cheap i).1,hi,fun e he ↦
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr he⟩⟩

private lemma certify [Fintype G] (hg : 2 ≤ g) (hG : Fintype.card G ≤ g) (hc : 1 ≤ cdl)
    (hΓ : Γ.Loopless) (hw : 0 ≤ w) (ha : 0 < a₀) (L : List (SimpleCycle Γ))
    (h : LightList Γ w a₀ (VertexLengths.P g cdl 0) L) :
    SurvivingSubgraph Γ (fun e ↦ (w e : ℝ)) a₀ g cdl := by
  rw [budget_eq] at h
  obtain ⟨hn,hl,cheap,load⟩ := h
  let T : CycleList Γ := ⟨L.length,L.get,fun i ↦ (cheap _ (L.get_mem i)).1,
    fun _ ↦ 1/(3*n),fun _ ↦ by positivity⟩
  let w' : Fin m → ℝ := fun e ↦ w e
  have cost (i : Fin T.count) : ((T.C i).arcs.map w').sum < (a₀ : ℝ) := by
    have lt := (Rat.cast_lt (K := ℝ)).mpr (cheap _ (L.get_mem i)).2
    rw [Rat.cast_list_sum, List.map_map] at lt
    exact lt
  have mass : (VertexLengths.P g cdl (cdl+1) : ℝ) ≤ ∑ i, T.mass i := by
    simp only [T,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hl,Nat.cast_mul,
      Nat.cast_ofNat,mul_one_div]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (VertexLengths.P g cdl (cdl+1) : ℝ)*n by positivity]
  have budget (v) : T.load v ≤ 1 := by
    have le := load v
    rw [← frequency] at le
    simp at le
    simp only [CycleList.load,T,sum_const,nsmul_eq_mul,mul_one_div]
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast le
  rcases certifiedCheapSurvivingSubgraphs Γ hΓ g cdl hg hG hc w'
      (fun e ↦ Rat.cast_nonneg.mpr (hw e)) a₀ (cdl+1) (by omega) le_rfl T cost mass budget
    with ⟨j,pair⟩|cert
  · exact disjoint (g := g) hw ha (fun i ↦ T.C (j i))
      (fun i ↦ cheap _ (L.get_mem _)) pair
  · exact cert

end vertexLengthsOrCheapSubgraph_aux_lists

namespace vertexLengthsOrCheapSubgraph_aux_program

open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program
  VertexLengths

private structure Input (g : ℕ) where
  n : ℕ
  m : ℕ
  l : ℕ
  G : Type
  add : AddCommGroup G
  number : Fin l ≃ G
  Γ : GainMultidigraph (Fin n) (Fin m) G
  w : IP.Fractions m
  a : IP.Fractions 1
  bound : l ≤ g
  loopless : Γ.Loopless
  nn : 0 ≤ w.val
  pos : 0 < a.val 0

attribute [local instance] Input.add

variable {g : ℕ}

private def size (i : Input g) := i.n + i.m

private def src (i : Input g) :=
  start (.pair (directedInput i.number i.Γ i.w) (.fractions i.a))

private def args (b : ℕ) (i : Input g) :=
  start (.pair (.idx b) (.pair (.pricedGraph i.number ⟨i.Γ,i.w⟩) (.fractions i.a)))

private def accept (b : ℕ) (i : Input g) :=
  WeightsReply i.Γ i.w.val (i.a.val 0) b

private def reply (b : ℕ) (i : Input g) :=
  TollOutput i.Γ i.w.val (i.a.val 0) (4*b)

private lemma words : Time (size (g := g)) (fun i ↦ (src i).words) := by
  have hn : Time size (Input.n (g := g)) := Small.base.mono fun i ↦ Nat.le_add_right ..
  have hm : Time size (Input.m (g := g)) := Small.base.mono fun i ↦ Nat.le_add_left ..
  have hk : Time size (Input.l (g := g)) := (Small.const g).mono fun i ↦ i.bound
  refine WordCost.pair (.const 4) (WordCost.pair ?_ (WordCost.fractions (.const 1)))
  refine WordCost.pair (hn.add (.const 1)) (WordCost.pair ?_
    (WordCost.pair (WordCost.fractions hm) ?_))
  · exact WordCost.vec hk (WordCost.vec (hk.pull Sigma.fst)
      (WordCost.index ((hk.pull Sigma.fst).pull Sigma.fst)))
  exact WordCost.vec hm (WordCost.pair (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
    (WordCost.index (hn.pull Sigma.fst))) (WordCost.index (hk.pull Sigma.fst)))

private lemma prepare {E : Env (Input g)} (b : ℕ) (h : Act E src) : Act E (args b) := by
  have seed : Act E (fun _ ↦ Seed.seed true) := h.fst
  refine seed.pair (mapAct seed h.snd fun F x ↦ ?_)
  let edge := x.fst.snd.snd.snd
  have tail := edge.len.vec (x := fun i e ↦ .idx (i.Γ.tail e).val)
    fun _ l j ↦ ((edge.pull l).get (i := fun i ↦ i.2) j).fst.fst
  have head := edge.len.vec (x := fun i e ↦ .idx (i.Γ.head e).val)
    fun _ l j ↦ ((edge.pull l).get (i := fun i ↦ i.2) j).fst.snd
  have label := edge.len.vec (x := fun i e ↦ .groupIndex i.number (i.Γ.gain e))
    fun _ l j ↦ ((edge.pull l).get (i := fun i ↦ i.2) j).snd
  exact (Run.const F b).both ((x.fst.fst.both ((tail.both head).both
    (x.fst.snd.snd.fst.both (x.fst.snd.fst.both label)))).both x.snd)

private def Ready (g b : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i : Input g,
    Runs q d e (i.n + i.m + i.l + b) (args b i) (accept b i)

private lemma ready (g b : ℕ) (hb : 1 ≤ b) : Ready g b := by
  obtain ⟨p,d,e,run⟩ := multiplicativeWeights_aux_runs
  exact ⟨p,d,e,fun i ↦ run (multiplicativeWeights_aux_Input.mk
    i.n i.m i.l b i.G i.add i.number ⟨i.Γ,i.w⟩ i.a hb i.nn i.pos)⟩

private lemma compose {b : ℕ} (mw : Ready g b) :
    ∃ (q : Program) (d e : ℕ), ∀ i : Input g,
      StrongRun q d e (size i) (.pair (directedInput i.number i.Γ i.w) (.fractions i.a))
        (reply b i) := by
  let E := make size src (words (g := g))
  have h : Act E src := Act.arg E rfl
  have hn : Act E (fun i ↦ .idx i.n) := h.snd.fst.fst
  obtain ⟨q,d,e,run⟩ := mw
  have hs : Time E.N (fun i ↦ i.n + i.m + i.l + b) :=
    (Small.base.add ((Small.const g).mono (fun i ↦ i.bound))).add (.const b)
  obtain ⟨y,hy,ok⟩ := subroutine (P := accept b) (prepare b h) hs run
  have answer : Computes E (reply b) := by
    refine branchAct (C := fun i ↦ i.n = 0) hn.empty ?_ ?_
    · let F := E.on (fun i ↦ i.n = 0)
      have seed : Act F (fun _ ↦ Seed.seed true) := actOn h.fst _
      have zero : Act F (fun i ↦ .rats (0 : Fin i.val.n → ℚ)) := by
        refine mapAct seed (actOn hn _) fun _ x ↦ ?_
        exact x.vector fun D _ _ ↦ (Run.arg D).congr fun i ↦
          (Nat.not_lt_zero _ (i.snd.isLt.trans_eq i.fst.property)).elim
      refine ⟨_,((actOn hn _).bool true).pair zero,fun i ↦
        vertexLengthsOrCheapSubgraph_aux_lists.charges (y := 0) rfl ⟨⟨fun _ ↦ le_rfl,by simp⟩,?_⟩⟩
      intro C
      exact (Nat.not_lt_zero _ (C.start.isLt.trans_eq i.property)).elim
    exact ⟨_,actOn hy _,fun i ↦ vertexLengthsOrCheapSubgraph_aux_lists.cycles
      (Nat.pos_of_ne_zero i.property) (ok i.val)⟩
  obtain ⟨v,hv,good⟩ := answer
  obtain ⟨p,d',e',runs⟩ := Act.finish (N := size) (src := src) (h := words) hv good
  refine ⟨.code p,d',e',fun i ↦ ?_⟩
  obtain ⟨t,out,exec,calls,time,bits,corr⟩ := runs i
  rw [one_mul] at time bits
  exact ⟨t,out,.code exec,calls,time,bits,corr⟩

private lemma solve (g cdl : ℕ) (hg : 2 ≤ g) (hcdl : 1 ≤ cdl)
    (mw : Ready g (VertexLengths.P g cdl (cdl+1))) :
    let P₀ := VertexLengths.P g cdl 0
    ∃ (program : Program) (d e : ℕ), ∀ {G : Type} [AddCommGroup G] {n m l : ℕ}
      (number : Fin l ≃ G) (Γ : GainMultidigraph (Fin n) (Fin m) G)
      (w : IP.Fractions m) (scale : IP.Fractions 1),
      l ≤ g → Γ.toArcEndpoints.Loopless → (∀ a, 0 ≤ w.val a) → 0 < scale.val 0 →
      StrongRun program d e (n + m)
        (.pair (directedInput number Γ w) (.fractions scale))
        (TollOutput Γ w.val (scale.val 0) P₀) ∧
      ∀ L, LightList Γ w.val (scale.val 0) P₀ L →
        VertexLengths.SurvivingSubgraph Γ (fun e ↦ (w.val e : ℝ)) (scale.val 0) g cdl := by
  obtain ⟨q,d,e,run⟩ := compose mw
  refine ⟨q,d,e,?_⟩
  intro G inst n m l number Γ w scale le loopless nn pos
  refine ⟨?_,?_⟩
  · rw [vertexLengthsOrCheapSubgraph_aux_lists.budget_eq]
    exact run ⟨n,m,l,G,inst,number,Γ,w,scale,le,loopless,nn,pos⟩
  let _ := Fintype.ofEquiv _ number
  have size : Fintype.card G ≤ g := by rw [← Fintype.card_congr number,Fintype.card_fin]; exact le
  exact vertexLengthsOrCheapSubgraph_aux_lists.certify hg size hcdl loopless nn pos

end vertexLengthsOrCheapSubgraph_aux_program

/-- Proposition 13.9 (Vertex lengths or a cheap subgraph that survives deletions).
In strongly polynomial time give short total vertex lengths making every nonzero
cycle long, or P₀n light nonzero cycles with bounded load certifying survival. -/
theorem vertexLengthsOrCheapSubgraph (g cdl : ℕ) (hg : 2 ≤ g) (hcdl : 1 ≤ cdl) :
    let P₀ := VertexLengths.P g cdl 0
    ∃ (program : Program) (d e : ℕ), ∀ {G : Type} [AddCommGroup G] {n m l : ℕ}
      (number : Fin l ≃ G) (Γ : GainMultidigraph (Fin n) (Fin m) G)
      (w : IP.Fractions m) (scale : IP.Fractions 1),
      l ≤ g → Γ.toArcEndpoints.Loopless → (∀ a, 0 ≤ w.val a) → 0 < scale.val 0 →
      StrongRun program d e (n + m)
        (.pair (directedInput number Γ w) (.fractions scale))
        (TollOutput Γ w.val (scale.val 0) P₀) ∧
      -- Only the survival certificate uses Lemma M.7's real weights and bound F₀a₀.
      ∀ L, LightList Γ w.val (scale.val 0) P₀ L →
        VertexLengths.SurvivingSubgraph Γ (fun e ↦ (w.val e : ℝ)) (scale.val 0) g cdl := by
  have bound : 1 ≤ VertexLengths.P g cdl (cdl + 1) := by
    cases cdl with
    | zero => exact le_rfl
    | succ j => exact Nat.le_add_right 1 _
  exact vertexLengthsOrCheapSubgraph_aux_program.solve g cdl hg hcdl
    (vertexLengthsOrCheapSubgraph_aux_program.ready _ _ bound)

end GroupOptimization.DeltaModularIP
end
