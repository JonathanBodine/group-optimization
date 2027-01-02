import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.NumberOfImprovements
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalksHelpers
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.CutwidthAndBalancingHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace binarySignedFlowsWithCutCertificates_aux_steps

open Shared Shared.Flow Shared.Flow.Cone.Tariff Shared.Stable
open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program
open Finset SignedFlows

variable {n m : ℕ}

local notation "DataM" => improvementStep_aux_Input
open private Cone.Moves.toggleCode from GroupOptimization.DeltaModularIP.Shared.Flow.Tariff

private def advance (w y x : Fin m → ℤ) :=
  if w ⬝ᵥ x < 0 then Cone.Moves.toggle y x else y

private def Advances (H : SignedGraph (Fin n) (Fin m)) (b : Fin n → ℤ)
    (c y z : Fin m → ℤ) : Prop :=
  (Optimal H b c y ∧ z = y) ∨ (¬ Optimal H b c y ∧
    ∃ F, Improvement H c y F ∧ z = SignedFlows.flip y (indicator F))

private lemma advance_spec (H : SignedGraph (Fin n) (Fin m)) (b : Fin n → ℤ)
    (c y x : Fin m → ℤ) (hy : Feasible H b y) (hx : Cone.bits x)
    (reply : StepReply H b c y (improvementStep_aux_answer (changedCost c y) x)) :
    Advances H b c y (advance (changedCost c y) y x) := by
  unfold improvementStep_aux_answer at reply
  unfold advance
  split_ifs at reply ⊢
  · rcases reply with ⟨eq,_⟩|⟨no,F,eq,imp⟩
    · cases eq
    have ef := Value.mask_injective (Value.pair.inj eq).2
    subst F
    refine Or.inr ⟨no,_,imp,?_⟩
    funext i
    rcases hy.1 i with h|h <;> rcases hx i with k|k <;>
      simp [indicator,Cone.Moves.toggle,SignedFlows.flip,h,k]
  rcases reply with ⟨_,ok⟩ | ⟨_,_,eq,_⟩
  · exact Or.inl ⟨ok,rfl⟩
  cases eq

private lemma advanceCode {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {w y x : ∀ i, Fin (m i) → ℤ} (hw : SP E (fun i ↦ .integerVector (w i)))
    (hy : SP E (fun i ↦ .integerVector (y i))) (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (advance (w i) (y i) (x i))) := by
  have test : SP E (fun i ↦ .bit (decide (w i ⬝ᵥ x i < 0))) := by
    refine ((hw.dot hx).ltQ (Run.zeroQ E)).congr fun i ↦ ?_
    have eq : (↑(w i ⬝ᵥ x i) : ℚ) = (fun j ↦ (w i j : ℚ)) ⬝ᵥ (fun j ↦ (x i j : ℚ)) := by
      simp [dotProduct]
    simp only [← eq,Int.cast_lt_zero]
  refine (test.ite (Cone.Moves.toggleCode hy hx) hy).congr fun i ↦ ?_
  by_cases h : w i ⬝ᵥ x i < 0 <;> simp [h,advance]

/-- Retain the binary iterate before encoding the two alternatives of Lemma M.3. -/
private lemma update :
    ∃ (next : ∀ i : DataM, Fin (improvementStep_aux_Input.m i) → ℤ) (q : ICode) (d e : ℕ), ∀ i : DataM,
      Advances (improvementStep_aux_Input.H i) (improvementStep_aux_Input.b i) (improvementStep_aux_Input.c i) (improvementStep_aux_Input.y i) (next i) ∧
      Runs q d e ((improvementStep_aux_Input.n i)+(improvementStep_aux_Input.m i)) (stepInput (improvementStep_aux_Input.H i) (improvementStep_aux_Input.b i) (improvementStep_aux_Input.c i) (improvementStep_aux_Input.y i) |> start)
        (fun out ↦ out = .integerVector (next i)) := by
  let E := make improvementStep_aux_size improvementStep_aux_src improvementStep_aux_words
  have arg : Act E improvementStep_aux_src := Act.arg E rfl
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have graph := mapAct seed arg.snd fun _ a ↦ improvementStep_aux_graphCode a
  have w := mapAct seed arg.snd fun _ a ↦ improvementStep_aux_costCode a
  have tilt := mapAct seed w fun _ a ↦ Box.tiltCode a.len a
  let f := improvementStep_aux_graph
  let c := fun i : DataM ↦ Box.tilt (improvementStep_aux_Input.m i) (improvementStep_aux_w i)
  have mat := mapAct seed graph fun _ a ↦ matrixCode true a
  have rhs := mapAct seed tilt fun _ a ↦ rhsCode true f a
  have obj := mapAct seed graph fun _ a ↦ objectiveCode true c a
  obtain ⟨Z,h,z⟩ := improvementStep_aux_number (E := E) (fun i : DataM ↦ rN (improvementStep_aux_Input.m i))
    (fun i ↦ cN (improvementStep_aux_Input.n i) (improvementStep_aux_Input.m i)) (fun i ↦ model (f i) (c i) true)
    (seed.pair (mat.pair (rhs.pair obj))) (fun _ ↦ improvementStep_aux_ternary _ _)
    (fun _ ↦ trial_ok _ _)
  let x := fun i ↦ extract (usage (Z i).y) (rate (Z i).x)
  let next := fun i : DataM ↦ advance (improvementStep_aux_w i) (improvementStep_aux_Input.y i) (x i)
  have decoded : Act E (fun i ↦ .integerVector (next i)) :=
    mapAct seed ((w.pair arg.snd.snd.snd.snd).pair z) fun _ a ↦
      advanceCode a.fst.fst a.fst.snd (extractCode (rateCode a.snd.fst.snd)
        (usageCode a.fst.fst.len a.snd.snd.snd))
  obtain ⟨q,d,e,runs⟩ := Act.finish (N := improvementStep_aux_size)
    (src := improvementStep_aux_src) (h := improvementStep_aux_words)
    (accept := fun i out ↦ out = .integerVector (next i)) decoded (fun _ ↦ rfl)
  refine ⟨next,q,d,e,fun i ↦ ⟨?_,runs i⟩⟩
  have den := optimalDensity _ _ _ (h i)
  exact advance_spec _ _ _ _ _ (improvementStep_aux_Input.valid i) (improving den).1
    (improvementStep_aux_correct (improvementStep_aux_Input.H i) (improvementStep_aux_Input.loopless i) (improvementStep_aux_Input.b i) (improvementStep_aux_Input.c i) (improvementStep_aux_Input.y i) (improvementStep_aux_Input.valid i) den)

private def quota (m : ℕ) := 2*m^4 + 1

private lemma endPoint {H : SignedGraph (Fin n) (Fin m)} (hl : Loopless H)
    {b : Fin n → ℤ} {c : Fin m → ℤ} (y : ℕ → Fin m → ℤ) (hy : Feasible H b (y 0))
    (step : ∀ t, Advances H b c (y t) (y (t+1))) : Optimal H b c (y (quota m)) := by
  obtain ⟨T,ok,_,bd,one⟩ := numberOfImprovements H hl b c y hy fun t no ↦
    ((step t).resolve_left fun h ↦ no t le_rfl h.1).2
  have le : ∃ j ≤ quota m, Optimal H b c (y j) := by
    by_cases zero : m = 0
    · subst m
      exact ⟨0,Nat.zero_le _,hy,fun z _ ↦ by simp [dotProduct]⟩
    exact ⟨T,by unfold quota; omega,ok⟩
  obtain ⟨j,le,opt⟩ := le
  clear bd one ok
  generalize quota m = k at le ⊢
  induction le with
  | refl => exact opt
  | @step t _ ih => rw [((step t).resolve_right fun h ↦ h.1 ih).2]; exact ih

private lemma trajectory (H : SignedGraph (Fin n) (Fin m)) (hl : Loopless H)
    (b : Fin n → ℤ) (c x : Fin m → ℤ) (hx : Feasible H b x)
    (next : ∀ i : DataM, Fin (improvementStep_aux_Input.m i) → ℤ)
    (spec : ∀ i : DataM, Advances (improvementStep_aux_Input.H i) (improvementStep_aux_Input.b i) (improvementStep_aux_Input.c i) (improvementStep_aux_Input.y i) (next i)) :
    ∃ y : ℕ → Fin m → ℤ, y 0 = x ∧ Optimal H b c (y (quota m)) ∧
      ∀ t, ∃ h : Feasible H b (y t), y (t+1) =
        next (improvementStep_aux_Input.mk n m H hl b c (y t) h) := by
  let S := {z // Feasible H b z}
  let f (z : S) : DataM := improvementStep_aux_Input.mk n m H hl b c z.val z.property
  have valid (z : S) : Feasible H b (next (f z)) := by
    have s : Advances H b c z.val (next (f z)) := spec (f z)
    rcases s with ⟨_,eq⟩|⟨_,F,h,eq⟩
    · rw [eq]; exact z.property
    rw [eq]
    exact (numberOfImprovements_aux_step H b c z.val x z.property hx F h).1
  let Y : ℕ → S := Nat.rec ⟨x,hx⟩ (fun _ z ↦ ⟨_,valid z⟩)
  exact ⟨fun t ↦ (Y t).val,rfl,endPoint hl _ hx (fun t ↦ spec (f (Y t))),
    fun t ↦ ⟨(Y t).property,rfl⟩⟩

section Iteration

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
  {H : ∀ u, SignedGraph (Fin (n u)) (Fin (m u))}
  {b : ∀ u, Fin (n u) → ℤ} {c x : ∀ u, Fin (m u) → ℤ}

private lemma runLoop (seed : Act E (fun _ ↦ Seed.seed true))
    (input : Act E (fun u ↦ stepInput (H u) (b u) (c u) (x u)))
    (loops : ∀ u, Loopless (H u)) (init : ∀ u, Feasible (H u) (b u) (x u)) :
    ∃ z : ∀ u, Fin (m u) → ℤ, Act E (fun u ↦ .integerVector (z u)) ∧
      ∀ u, Optimal (H u) (b u) (c u) (z u) := by
  obtain ⟨next,q,d,e,corr⟩ := update
  choose y hz done spec using fun u ↦ trajectory (H u) (loops u) (b u) (c u) (x u)
    (init u) next (fun i ↦ (corr i).1)
  let T := fun u ↦ quota (m u)
  let v := fun u t ↦ Value.integerVector (y u t)
  have count : Act E (fun u ↦ .idx (T u)) := by
    refine mapAct seed input.snd.snd.fst.len fun D a ↦ ?_
    have sq := a.mul a
    exact (((Run.const D 2).mul (sq.mul sq)).add (Run.one D)).congr fun i ↦ by
      simp only [T,quota]; congr 1; ring
  have first : Act E (fun u ↦ v u 0) :=
    actCongr input.snd.snd.snd fun u ↦ by simp only [v,hz]
  have hn : Time E.N T := indexBound count
  have hm : Time E.N m := indexBound input.snd.snd.fst.len
  have dim : Time E.N (fun u ↦ n u + m u) := (indexBound input.snd.fst.len).add hm
  let source := fun i : Steps T ↦ Value.pair (E.src i.1) (.pair (.idx i.2.val) (v i.1 i.2.val))
  have words : Time (fun i : Steps T ↦ E.N i.1) (fun i ↦ (source i).words) :=
    WordCost.pair (E.words.pull Sigma.fst) (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
      (WordCost.vec (hm.pull Sigma.fst) (.const 1)))
  have width : Small (fun i : Steps T ↦ E.N i.1) (fun i ↦ E.pre i.1)
      (fun i ↦ (source i).width) := by
    refine (E.width.pull Sigma.fst).max ((Small.const 0).max ?_)
    refine (Small.const 3).mono fun i ↦ Value.rats_width fun j ↦ ?_
    rcases (spec i.1 i.2.val).choose.1 j with h|h <;> rw [h] <;> decide
  let D : Env (Steps T) :=
    ⟨fun _ ↦ silent,fun i ↦ E.N i.1,source,fun i ↦ E.pre i.1,words,width⟩
  have arg : Act D source := Act.arg _ rfl
  have old : Act D (fun i ↦ start (stepInput (H i.1) (b i.1) (c i.1) (x i.1))) := by
    obtain ⟨_,a⟩ := arg.fst
    obtain ⟨p,t,h,ht,hw⟩ := seed.pair input
    exact ⟨_,a.comp (q := p) ⟨_,fun i ↦ h i.1,ht.pull Sigma.fst,hw.pull Sigma.fst⟩⟩
  have prep := old.fst.pair (old.snd.fst.pair (old.snd.snd.fst.pair
    (old.snd.snd.snd.fst.pair arg.snd.snd)))
  have body : Act D (fun i ↦ v i.1 (i.2.val+1)) := by
    obtain ⟨o,ho,eq⟩ := subroutine (q := q) (d := d) (e := e)
      (P := fun i out ↦ out = v i.1 (i.2.val+1)) prep (dim.pull Sigma.fst) (fun i ↦ by
        obtain ⟨feas,eq⟩ := spec i.1 i.2.val
        unfold v
        rw [eq]
        exact (corr (improvementStep_aux_Input.mk _ _ _ (loops i.1) _ _ _ feas)).2)
    exact actCongr ho eq
  obtain ⟨p,a,hp,ht,hw⟩ := count
  obtain ⟨r,b',hr,ht₀,hw₀⟩ := first
  obtain ⟨s,c',hs,ht₁,hw₁⟩ := body
  have t := (Small.sum (f := fun u i ↦ (c' ⟨u,i⟩).time) ht₁ hn).add ((hn.add (.const 1)).pow 2)
  have w := Small.sup (P := E.pre) (f := fun u i ↦ (c' ⟨u,i⟩).bits) hw₁
  exact ⟨fun u ↦ y u (T u),⟨.loop p r s,fun u ↦ (a u).join ((b' u).join (.many fun i ↦ c' ⟨u,i⟩)),
    fun u ↦ .loop (y := v u) (hp u) (hr u) fun i ↦ hs ⟨u,i⟩,
    (ht.add ((ht₀.add t).add (.const 1))).add (.const 1),hw.max (hw₀.max w)⟩,done⟩

end Iteration

section AuxiliaryGraph

open Cone.Moves

private def signed (f : Fin m → Dart (Fin n)) : SignedGraph (Fin n) (Fin m) where
  left e := (f e).tail.1
  right e := (f e).head.1
  ε e := if (f e).tail.2 then 1 else -1
  ε' e := if (f e).head.2 then -1 else 1

private lemma signed_incidence (f : Fin m → Dart (Fin n)) (v : Fin n) (e : Fin m) :
    (signed f).incidence v e = Values f e v := by
  simp only [SignedGraph.incidence,signed,Matrix.of_apply,Values,Dart.val,Pi.sub_apply,atom,sgn]
  cases hl : (f e).tail.2 <;> cases hr : (f e).head.2 <;>
    by_cases a : v = (f e).tail.1 <;> by_cases b : v = (f e).head.1 <;>
    simp only [a,b,↓reduceIte] <;> norm_num <;> split <;> norm_num

private lemma good_iff (f : Fin m → Dart (Fin n)) (x : Fin m → ℤ) :
    good f x ↔ Feasible (signed f) 0 x := by
  have eq : Cone.flux f x = (signed f).incidence *ᵥ x := by
    funext v
    simp only [Cone.flux,Finset.sum_apply,zsmul_eq_mul,mulVec,dotProduct,signed_incidence]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [good,eq]
  rfl

private lemma baseFlux (H : SignedGraph (Fin n) (Fin m)) (hl : Loopless H) (x : Fin m → ℤ) :
    Cone.flux (coneOfChanges_aux_darts H hl 0) x = H.incidence *ᵥ x := by
  rw [coneOfChanges_aux_flux]
  simp [changedIncidence]
  rfl

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {H : ∀ i, SignedGraph (Fin (n i)) (Fin (m i))}
    {b : ∀ i, Fin (n i) → ℤ} {c : ∀ i, Fin (m i) → ℤ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}

open cutwidthAndBalancing_aux_round (inputCode)

private lemma residualGraph (hl : ∀ i, Loopless (H i)) {y : ∀ i, Fin (m i) → ℤ}
    (hn : SP E (fun i ↦ .idx (n i))) (a : SP E (fun i ↦ .integerMatrix (H i).incidence))
    (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ Cone.graphCode (coneOfChanges_aux_darts (H i) (hl i) (y i))) := by
  unfold Cone.graphCode Value.integerMatrix Value.integerVector
  refine hn.both (Q := fun _ _ ↦ True) ?_
  refine hy.len.vec fun _ l j ↦ (hn.pull l).vector fun D t v ↦ ?_
  have val := (((a.pull (t.trans l)).get v).entry (j.pull t))
  have bit := (((hy.pull l).entry j).pull t).eqQ (Run.oneQ D)
  refine (bit.iteQ val.negQ val).congr fun ⟨⟨i,e⟩,r⟩ ↦ ?_
  have hv := congrFun (coneOfChanges_aux_flux (H i) (hl i) (y i) (Pi.single e 1)) r
  simp [Cone.flux,Finset.sum_apply,Pi.single_apply,mulVec,dotProduct,ite_smul,ite_apply] at hv
  simp [hv,changedIncidence,apply_ite Int.cast]

private lemma zeroCode (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) :=
  hn.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp

private lemma circulationCode (g : SP E (fun i ↦ Cone.graphCode (f i)))
    (w : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ stepInput (signed (f i)) 0 (c i) 0) := by
  refine Run.both (P := fun _ _ ↦ True) ?_ ((zeroCode g.fst).both (w.both (zeroCode w.len)))
  refine g.fst.vec fun _ l v ↦ (w.len.pull l).vector fun _ r e ↦ ?_
  have row := (g.snd.pull (r.trans l)).line (i := fun i ↦ i.2) e
  exact (row.entry (j := fun i ↦ i.1.2) (v.pull r)).congr fun _ ↦ by rw [signed_incidence]; rfl

/-- Duplicate the instance and use penalized artificial links between the copies.
The links encode the demand without any iteration depending on its magnitude. -/
private lemma optimize (seed : Act E (fun _ ↦ Seed.seed true))
    (h : Act E (fun i ↦ graphInput (H i))) (hl : ∀ i, Loopless (H i))
    (d : Act E (fun i ↦ .integerVector (b i))) (w : Act E (fun i ↦ .integerVector (c i))) :
    ∃ y : ∀ i, Fin (m i) → ℤ, Act E (fun i ↦ .integerVector (y i)) ∧
      Act E (fun i ↦ .bit (decide ((H i).incidence *ᵥ y i = b i))) ∧
      ∀ i, ((H i).incidence *ᵥ y i = b i → Optimal (H i) (b i) (c i) (y i)) ∧
        (¬ (H i).incidence *ᵥ y i = b i → ∀ z, ¬ Feasible (H i) (b i) z) := by
  let F := fun i ↦ coneOfChanges_aux_darts (H i) (hl i) 0
  let G := fun i ↦ graph (F i) (b i)
  let W := fun i ↦ pack (weights (b i) (c i))
  have base : Act E (fun i ↦ Cone.graphCode (F i)) := mapAct seed (h.pair w) fun _ a ↦
    residualGraph hl a.fst.fst (inputCode a.fst) (zeroCode a.snd.len)
  have doubleGraph := mapAct seed (base.pair d) fun _ a ↦ graphCodeDouble a.fst a.snd
  have weight := mapAct seed (d.pair w) fun _ a ↦ weightsCode a.fst a.snd
  have init := mapAct seed (doubleGraph.pair weight) fun _ a ↦ circulationCode a.fst a.snd
  obtain ⟨z,hz,ok⟩ := runLoop (H := fun i ↦ signed (G i)) seed init
    (fun i j ↦ (G i j).diff) (fun i ↦ ⟨fun _ ↦ Or.inl rfl,mulVec_zero _⟩)
  let y := fun i ↦ first (unpack (n := n i) (m := m i) (z i))
  have sol : Act E (fun i ↦ .integerVector (y i)) :=
    mapAct seed (w.pair hz) fun _ a ↦ firstCode (n := n) (m := m) a.fst.len a.snd
  have test := mapAct seed ((base.pair d).pair sol) fun _ a ↦ checkCode a.fst.fst a.fst.snd a.snd
  refine ⟨y,sol,actCongr test (fun i ↦ by simp only [F,baseFlux]),?_⟩
  intro i
  have opt := recover (F i) (b i) (c i) (z i) ((good_iff _ _).mpr (ok i).1)
    (fun x hx ↦ (ok i).2 x ((good_iff _ _).mp hx))
  change Cone.Optimal (F i) (b i) (c i) (y i) _ at opt
  simp only [Cone.Optimal,F,baseFlux] at opt
  exact ⟨fun a ↦ ⟨opt.1 a,fun x hx ↦ (opt.2 x hx.1 hx.2).2⟩,
    fun a x hx ↦ a (opt.2 x hx.1 hx.2).1⟩

end AuxiliaryGraph

section Thresholds

private def canonical (p : Fin n → ℤ) (v : Fin n) :=
  ∀ t, p t = p v → v ≤ t

private def adjacent (p : Fin n → ℤ) (l h : ℤ) (u v : Fin n) :=
  l ≤ p u ∧ p u < l+h ∧ p u < p v ∧ canonical p u ∧ canonical p v ∧
    ∀ t, p t ≤ p u ∨ p v ≤ p t

private def spanSize (p : Fin n → ℤ) (l h : ℤ) (u v : Fin n) :=
  min (p v) (l+h) - p u

private lemma uniqueLevel (p : Fin n → ℤ) (v : Fin n) :
    ∃ w, p w = p v ∧ canonical p w := by
  let A := univ.filter fun t ↦ p t = p v
  have ne : A.Nonempty := ⟨v,by simp [A]⟩
  have eq := (mem_filter.mp (min'_mem A ne)).2
  exact ⟨_,eq,fun t ht ↦ min'_le _ t (mem_filter.mpr ⟨mem_univ _,ht.trans eq⟩)⟩

private lemma uniquePair (p : Fin n → ℤ) (l h : ℤ)
    (left : ∃ v, p v = l) (right : ∃ v, l+h ≤ p v) (a : ℤ) (ha : a ∈ Ioc l (l+h)) :
    ∃! z : Fin n × Fin n, adjacent p l h z.1 z.2 ∧ p z.1 < a ∧ a ≤ p z.2 := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  obtain ⟨al,ar⟩ := mem_Ioc.mp ha
  obtain ⟨x,hx,maxx⟩ := (univ.filter fun t ↦ p t < a).exists_max_image p
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi.trans_lt al⟩⟩
  obtain ⟨y,hy,miny⟩ := (univ.filter fun t ↦ a ≤ p t).exists_min_image p
    ⟨j,mem_filter.mpr ⟨mem_univ _,ar.trans hj⟩⟩
  obtain ⟨u,eu,cu⟩ := uniqueLevel p x
  obtain ⟨v,ev,cv⟩ := uniqueLevel p y
  have hu : p u < a := eu.trans_lt (mem_filter.mp hx).2
  have hv : a ≤ p v := (mem_filter.mp hy).2.trans_eq ev.symm
  have low (t) (ht : p t < a) : p t ≤ p u :=
    (maxx t (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans_eq eu.symm
  have high (t) (ht : a ≤ p t) : p v ≤ p t :=
    ev.trans_le (miny t (mem_filter.mpr ⟨mem_univ _,ht⟩))
  refine ⟨(u,v),⟨⟨hi.symm.trans_le (low i (hi.trans_lt al)),hu.trans_le ar,
    hu.trans_le hv,cu,cv,fun t ↦ (lt_or_ge (p t) a).imp (low t) (high t)⟩,hu,hv⟩,?_⟩
  rintro ⟨r,s⟩ ⟨⟨_,_,_,cr,cs,gap⟩,hr,hs⟩
  have h₁ := le_antisymm (low r hr) ((gap u).resolve_right (not_le.mpr (hu.trans_le hs)))
  have h₂ := le_antisymm ((gap v).resolve_left (not_le.mpr (hr.trans_le hv))) (high s hs)
  exact Prod.ext (le_antisymm (cr _ h₁.symm) (cu _ h₁)) (le_antisymm (cs _ h₂.symm) (cv _ h₂))

/-- Sum the integer layers in one pass over consecutive attained levels.
Equal levels are represented by their first vertex. -/
private lemma compression (p : Fin n → ℤ) (l h : ℤ)
    (left : ∃ v, p v = l) (right : ∃ v, l+h ≤ p v) (F : Finset (Fin n) → ℤ) :
    (∑ u, ∑ v, if adjacent p l h u v then spanSize p l h u v *
      F (univ.filter fun t ↦ p v ≤ p t) else 0) =
    ∑ a ∈ Ioc l (l+h), F (univ.filter fun t ↦ a ≤ p t) := by
  let A := Ioc l (l+h)
  let P (z : Fin n × Fin n) (a : ℤ) :=
    adjacent p l h z.1 z.2 ∧ p z.1 < a ∧ a ≤ p z.2
  let g (a : ℤ) := F (univ.filter fun t ↦ a ≤ p t)
  rw [← Fintype.sum_prod_type' (f := fun u v ↦ if adjacent p l h u v then
    spanSize p l h u v * F (univ.filter fun t ↦ p v ≤ p t) else 0)]
  trans ∑ z, ∑ a ∈ A, if P z a then g a else 0
  · apply sum_congr rfl
    rintro ⟨u,v⟩ _
    by_cases adj : adjacent p l h u v
    · obtain ⟨lo,lt,lt',_,_,gap⟩ := id adj
      rw [ite_eq_left adj,← sum_filter]
      have eq : A.filter (P (u,v)) = Ioc (p u) (min (p v) (l+h)) := by
        ext a
        simp only [A,P,adj,true_and,mem_filter,mem_Ioc]
        omega
      rw [eq]
      have size : (((Ioc (p u) (min (p v) (l+h))).card : ℕ) : ℤ) = spanSize p l h u v := by
        rw [Int.card_Ioc]; unfold spanSize; omega
      rw [← size,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun a ha ↦ congrArg F ?_
      obtain ⟨m₁,m₂⟩ := mem_Ioc.mp ha
      ext t
      simp only [mem_filter,mem_univ,true_and]
      specialize gap t
      omega
    simp [P,adj]
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨z,hz,uniq⟩ := uniquePair p l h left right a ha
  rw [sum_eq_single_of_mem z (mem_univ _) (fun y _ ne ↦ ite_eq_right (fun hy ↦ ne (uniq y hy))),
    ite_eq_left (show P z a from hz)]

end Thresholds

section Shores

variable (H : SignedGraph (Fin n) (Fin m)) (hl : Loopless H) (y : Fin m → ℤ)

private lemma valueAt (e : Fin m) (r : Fin n) :
    Values (coneOfChanges_aux_darts H hl y) e r = changedIncidence H y r e := by
  have hv := congrFun (coneOfChanges_aux_flux H hl y (Pi.single e 1)) r
  simpa [Cone.flux,Finset.sum_apply,Pi.single_apply,mulVec,dotProduct,ite_smul,ite_apply] using hv

private lemma hardShore (S : Finset (Fin n))
    (hard : ¬ Cone.balanced (coneOfChanges_aux_darts H hl y) S) :
    ∃ C : H.Cycle, C.Unbalanced ∧ ∀ i, C.vertex i ∈ S := by
  let J : Cut.PortGraph (Fin n) (Fin m) Empty Unit :=
    ⟨H,hl,Empty.elim,Empty.elim,∅,fun _ ↦ (),fun _ ↦ ()⟩
  by_contra no
  have bad : ¬ J.UnbalancedIn (S : Set (Fin n)) := by
    rintro ⟨C,hC,h⟩
    exact no ⟨C,hC,fun i ↦ h ⟨i,rfl⟩⟩
  obtain ⟨s,c,mate,atEnd⟩ := Cut.unbalancedClosedWalks_aux_colors J _ bad
  apply hard
  refine ⟨fun v ↦ s v,fun v ↦ ?_,fun e he ↦ ?_⟩
  · rcases Int.units_eq_one_or (s v) with h|h <;> simp [h]
  have left : c (.inl e,false) = H.ε e * s (H.left e) :=
    atEnd _ (by simp [Cut.IsEnd,Cut.leaf,Set.mem_range]) he.1
  have right : c (.inl e,true) = H.ε' e * s (H.right e) :=
    atEnd _ (by simp [Cut.IsEnd,Cut.leaf,Set.mem_range]) he.2
  have eq : c (.inl e,true) = -c (.inl e,false) := mate (.inl e,false)
  rw [left,right] at eq
  have k := congrArg (fun a : ℤˣ ↦ (a : ℤ)) eq
  simp only [Units.val_mul,Units.val_neg] at k
  have zero : (∑ v, H.incidence v e * (s v : ℤ)) = 0 := by
    simp [SignedGraph.incidence,add_mul,sum_add_distrib,ite_mul,k]
  rw [dotProduct_comm]
  simp only [dotProduct,valueAt,changedIncidence,of_apply]
  by_cases h : y e = 1 <;> simp [h,neg_mul,sum_neg_distrib,zero]

private lemma localPrice {b : Fin n → ℤ} {c : Fin m → ℤ} (opt : Optimal H b c y)
    (z : Fin m → ℤ) (bz : Cone.bits z)
    (flow : Cone.flux (coneOfChanges_aux_darts H hl y) z = 0) :
    0 ≤ changedCost c y ⬝ᵥ z := by
  rw [coneOfChanges_aux_flux] at flow
  have feas : Feasible H b (Cone.Moves.toggle y z) := by
    refine ⟨Cone.Moves.toggle_bits _ _ bz,?_⟩
    rw [numberOfImprovements_aux_flip _ _ _ opt.1.1,opt.1.2,flow,add_zero]
  have h := opt.2 _ feas
  rw [numberOfImprovements_aux_cost _ _ _ opt.1.1] at h
  linarith

end Shores

section Certificate

private abbrev Dual (n m : ℕ) := FiniteLP.Witness (Cone.Tariff.Row (Fin m)) (Cone.Tariff.Col (Fin n) (Fin m))

private def emit (i : Fin m) (p : Fin n → ℤ) (l h : ℤ) (q : ℕ) (u v : Fin n) :
    List (SignedCycles.Cut n m) :=
  if adjacent p l h u v then
    [⟨univ.filter fun t ↦ p v ≤ p t, i, (spanSize p l h u v : ℚ) / q⟩]
  else []

private def tranche (i : Fin m) (p : Fin n → ℤ) (l h : ℤ) (q : ℕ) :=
  (List.finRange n).flatMap fun u ↦ (List.finRange n).flatMap (emit i p l h q u)

private def levels (H : SignedGraph (Fin n) (Fin m)) (Z : Dual n m) (i : Fin m) :=
  level Z.x i (max (H.left i) (H.right i))

private def listing (H : SignedGraph (Fin n) (Fin m)) (Z : Dual n m) :=
  (List.finRange m).flatMap fun i ↦
    tranche i (level Z.x i) (levels H Z i) (height Z.x i) Z.p

private def fee (H : SignedGraph (Fin n) (Fin m)) (j : Fin m) (D : SignedCycles.Cut n m) : ℚ :=
  D.α * ((if crosses H D.X j then 1 else 0) - if D.edge = j then 2 else 0)

private lemma sumFlat {k : ℕ} {α : Type} (L : Fin k → List α) (f : α → ℚ) :
    (((List.finRange k).flatMap L).map f).sum = ∑ i, ((L i).map f).sum := by
  simp only [List.finRange,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_def]

variable {H : SignedGraph (Fin n) (Fin m)} {y c : Fin m → ℤ} {Z : Dual n m}
  {hl : Loopless H}

private lemma totalFees (corr : (model (coneOfChanges_aux_darts H hl y)
      (changedCost c y) false).Cert Z) (j : Fin m) :
    ((listing H Z).map (fee H j)).sum ≤ (↑(∑ i, charge Z.x i j) : ℚ) / Z.p := by
  let f := coneOfChanges_aux_darts H hl y
  have ctl := ((primal_iff _).mp corr.primal).2.1
  unfold listing
  rw [sumFlat,Int.cast_sum,Finset.sum_div]
  refine sum_le_sum fun i _ ↦ ?_
  have right : ∃ v, levels H Z i + height Z.x i ≤ level Z.x i v :=
    ⟨low (f i),by
      change level Z.x i (high (f i)) + -charge Z.x i i ≤ _
      have gap : -charge Z.x i i ≤ level Z.x i (low (f i)) - level Z.x i (high (f i)) := ctl.gap i
      omega⟩
  have comp := compression (level Z.x i) (levels H Z i) (height Z.x i)
    ⟨high (f i),rfl⟩ right (fun S ↦ bill S f i j)
  have bound := comp.trans_le (bill_sum ctl i j)
  apply le_trans _ (div_le_div_of_nonneg_right (Int.cast_le.mpr bound) (Nat.cast_nonneg Z.p))
  unfold tranche
  rw [sumFlat,Int.cast_sum,Finset.sum_div]
  refine le_of_eq (sum_congr rfl fun u _ ↦ ?_)
  rw [sumFlat,Int.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases a : adjacent (level Z.x i) (levels H Z i) (height Z.x i) u v
  · simp only [emit,a,↓reduceIte,List.map_singleton,List.sum_singleton,fee,bill,Int.cast_mul,
      Int.cast_sub,apply_ite Int.cast,Int.cast_one,Int.cast_zero,Int.cast_ofNat,div_mul_eq_mul_div]
    simp only [show (j = i) = (i = j) from propext eq_comm]
    rfl
  simp [emit,a]

private lemma validCuts (corr : (model (coneOfChanges_aux_darts H hl y)
      (changedCost c y) false).Cert Z) (D : SignedCycles.Cut n m) (mem : D ∈ listing H Z) :
    D.Valid H := by
  let f := coneOfChanges_aux_darts H hl y
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,_,mem⟩ := List.mem_flatMap.mp mem
  unfold emit at mem
  split at mem
  case isFalse => contradiction
  rename_i a
  obtain rfl := List.mem_singleton.mp mem
  let p := level Z.x i
  let S := Cone.Tariff.cut Z.x i (p v)
  have ctl := ((primal_iff _).mp corr.primal).2.1
  change adjacent p (p (high (f i))) (height Z.x i) u v at a
  obtain ⟨lo,lt,up,_,_,gap⟩ := a
  have hpos : 0 < height Z.x i := by omega
  have hit : Cone.crosses S (f i) := by
    rw [cross_axis]
    have lower := (gap (low (f i))).resolve_left (by
      have h : height Z.x i ≤ p (low (f i)) - p (high (f i)) := ctl.gap i
      omega)
    exact fun eq ↦ (not_le.mpr (lo.trans_lt up))
      (mem_filter.mp (eq.mp (mem_filter.mpr ⟨mem_univ _,lower⟩))).2
  obtain ⟨a,b⟩ := both_hard corr hpos hit
  refine ⟨div_pos (Int.cast_pos.mpr ?_) (by exact_mod_cast corr.pos),hit,
    hardShore H hl y S a,?_⟩
  · change 0 < min (p v) (p (high (f i)) + height Z.x i) - p u
    omega
  obtain ⟨C,hC,sub⟩ := hardShore H hl y Sᶜ b
  exact ⟨C,hC,fun k ↦ mem_compl.mp (sub k)⟩

private def potential (Z : Dual n m) (v : Fin n) : ℚ := (↑(Cone.Tariff.price Z.x v : ℤ) : ℚ) / Z.p

private def slack (H : SignedGraph (Fin n) (Fin m)) (c y : Fin m → ℤ)
    (φ : Fin n → ℚ) (L : List (SignedCycles.Cut n m)) (j : Fin m) : ℚ :=
  (changedCost c y j : ℚ) - (∑ v, (changedIncidence H y v j : ℚ) * φ v) -
    (L.map (fee H j)).sum

private lemma certified (corr : (model (coneOfChanges_aux_darts H hl y)
      (changedCost c y) false).Cert Z) :
    Certificate H c y (potential Z) (slack H c y (potential Z) (listing H Z)) (listing H Z) := by
  refine ⟨fun j ↦ ?_,validCuts corr,fun j ↦ ?_⟩
  · obtain ⟨rateZero,_,cost⟩ := (primal_iff _).mp corr.primal
    have bound := cost j
    rw [lhs,rateZero.2 rfl,zero_add] at bound
    unfold dotProduct at bound
    simp only [valueAt] at bound
    have hq : 0 < (Z.p : ℚ) := by exact_mod_cast corr.pos
    unfold slack potential
    apply sub_nonneg.mpr
    refine (totalFees corr j).trans ?_
    rw [le_sub_iff_add_le,add_comm]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div,← add_div,div_le_iff₀ hq,mul_comm _ (Z.p : ℚ)]
    exact_mod_cast bound
  dsimp only
  unfold slack fee
  by_cases h : y j = 1 <;>
    simp [changedCost,changedIncidence,h] <;> ring

end Certificate

section CutCode

open cutwidthAndBalancing_aux_round (inputCode)

private def encodeCut (D : SignedCycles.Cut n m) : Value :=
  .pair (.mask D.X) (.pair (.idx D.edge.val) (.rat D.α))

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {p : ∀ i, Fin (n i) → ℤ}
  {l h : Ω → ℤ} {q : Ω → ℕ} {u v : ∀ i, Fin (n i)} {e : ∀ i, Fin (m i)}
  {H : ∀ i, SignedGraph (Fin (n i)) (Fin (m i))} {Z : ∀ i, Dual (n i) (m i)}

private lemma canonicalCode (a : SP E (fun i ↦ .integerVector (p i)))
    (k : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (canonical (p i) (v i)))) := by
  refine (a.len.all (R := fun i t ↦ p i t = p i (v i) → v i ≤ t) ?_).iff (fun _ ↦ Iff.rfl)
  intro _ r t
  exact ((((a.pull r).entry t).eqQ ((a.entry k).pull r)).imp ((k.pull r).le t)).iff
    fun _ ↦ by simp

private lemma adjacentCode (a : SP E (fun i ↦ .integerVector (p i)))
    (b : SP E (fun i ↦ .rat (l i))) (s : SP E (fun i ↦ .rat (h i)))
    (j : SP E (fun i ↦ .idx (u i).val)) (k : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (adjacent (p i) (l i) (h i) (u i) (v i)))) := by
  have x := a.entry j
  have y := a.entry k
  have gap := a.len.all (R := fun i t ↦ p i t ≤ p i (u i) ∨ p i (v i) ≤ p i t)
    (fun _ r t ↦ by
      have w := (a.pull r).entry t
      exact ((w.leQ (x.pull r)).disj ((y.pull r).leQ w)).iff fun _ ↦ by simp)
  have both := (canonicalCode a j).conj ((canonicalCode a k).conj gap)
  refine ((b.leQ x).conj ((x.ltQ (b.addQ s)).conj ((x.ltQ y).conj both))).iff fun i ↦ ?_
  simp only [adjacent,← Int.cast_add,Int.cast_le,Int.cast_lt]

private lemma emitCode (edge : SP E (fun i ↦ .idx (e i).val))
    (a : SP E (fun i ↦ .integerVector (p i))) (b : SP E (fun i ↦ .rat (l i)))
    (s : SP E (fun i ↦ .rat (h i))) (d : SP E (fun i ↦ .rat (q i))) (pos : ∀ i, 0 < q i)
    (j : SP E (fun i ↦ .idx (u i).val)) (k : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .list encodeCut (emit (e i) (p i) (l i) (h i) (q i) (u i) (v i))) := by
  let D := fun i ↦ (⟨univ.filter fun t ↦ p i (v i) ≤ p i t, e i,
    (spanSize (p i) (l i) (h i) (u i) (v i) : ℚ) / q i⟩ : SignedCycles.Cut (n i) (m i))
  have mask : SP E (fun i ↦ .mask (D i).X) := by
    refine a.len.mask fun _ r t ↦ ?_
    exact (((a.entry k).pull r).leQ ((a.pull r).entry t)).iff fun _ ↦ by simp [D]
  have amt : SP E (fun i ↦ .rat (D i).α) :=
    ((((a.entry k).minQ (b.addQ s)).subQ (a.entry j)).divQ d
      (fun i ↦ by exact_mod_cast (pos i).ne')).congr fun i ↦ by simp [D,spanSize]
  have one := Run.singleton (e := fun _ ↦ encodeCut) (a := D) (mask.both (edge.both amt))
  have nil := Run.nil E (fun i ↦ @encodeCut (n i) (m i))
  refine ((adjacentCode a b s j k).ite one nil).congr fun i ↦ ?_
  unfold emit
  split <;> rfl

private lemma trancheCode (edge : SP E (fun i ↦ .idx (e i).val))
    (a : SP E (fun i ↦ .integerVector (p i))) (b : SP E (fun i ↦ .rat (l i)))
    (s : SP E (fun i ↦ .rat (h i))) (d : SP E (fun i ↦ .rat (q i))) (pos : ∀ i, 0 < q i) :
    SP E (fun i ↦ .list encodeCut (tranche (e i) (p i) (l i) (h i) (q i))) := by
  unfold tranche
  refine a.len.finRange.flatList (enc := fun i ↦ @encodeCut (n i) (m i))
    (f := fun i u ↦ (List.finRange (n i)).flatMap (emit (e i) (p i) (l i) (h i) (q i) u))
    fun _ r j ↦ ?_
  refine (a.len.finRange.pull r).flatList (Ω := Steps fun i ↦ (List.finRange (n i)).length)
    (enc := fun i ↦ @encodeCut (n i.1) (m i.1))
    (f := fun i ↦ emit (e i.1) (p i.1) (l i.1) (h i.1) (q i.1)
      ((List.finRange (n i.1)).get i.2)) fun _ t k ↦ ?_
  exact emitCode (edge.pull (t.trans r)) (a.pull (t.trans r)) (b.pull (t.trans r))
    (s.pull (t.trans r)) (d.pull (t.trans r)) (fun i ↦ pos i.1.1) (j.pull t) k

private lemma listingCode (a : SP E (fun i ↦ graphInput (H i)))
    (d : SP E (fun i ↦ .rat (Z i).p)) (pos : ∀ i, 0 < (Z i).p)
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (Z i).x)) :
    SP E (fun i ↦ .list encodeCut (listing (H i) (Z i))) := by
  have ht := heightCode a.fst a.snd.len z
  unfold listing
  refine a.snd.len.finRange.flatList (enc := fun i ↦ @encodeCut (n i) (m i))
    (f := fun i j ↦ tranche j (level (Z i).x j) (levels (H i) (Z i) j)
      (height (Z i).x j) (Z i).p) fun D r k ↦ ?_
  let j := fun i : Steps (fun i ↦ (List.finRange (m i)).length) ↦ (List.finRange (m i.1)).get i.2
  have t := levelCode (e := j) (a.fst.pull r) (z.pull r) k
  have arc := ((a.snd.pull r).get (i := j) k).fst
  have high : SP D (fun i ↦ .idx (max ((H i.1).left (j i)) ((H i.1).right (j i))).val) := by
    refine ((arc.fst.le arc.snd).iteIdx arc.snd arc.fst).congr fun i ↦ ?_
    simp only [max_def,Fin.le_def]; split <;> rfl
  exact trancheCode k t (t.entry high) ((ht.pull r).entry k) (d.pull r) (fun i ↦ pos i.1)

private lemma potentialCode (a : SP E (fun i ↦ .idx (n i)))
    (d : SP E (fun i ↦ .rat (Z i).p)) (pos : ∀ i, 0 < (Z i).p)
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (Z i).x)) :
    SP E (fun i ↦ .rats (potential (Z i))) := by
  have pr := Cone.Tariff.priceCode a z
  refine a.vector fun _ r k ↦ ?_
  exact ((pr.pull r).entry k).divQ (d.pull r) (fun i ↦ by exact_mod_cast (pos i.1).ne')

private lemma feeCode {D : ∀ i, SignedCycles.Cut (n i) (m i)}
    (a : SP E (fun i ↦ graphInput (H i))) (k : SP E (fun i ↦ .idx (e i).val))
    (b : SP E (fun i ↦ encodeCut (D i))) :
    SP E (fun i ↦ .rat (fee (H i) (e i) (D i))) := by
  have pair := (a.snd.get (i := e) k).fst
  have left := b.fst.mem (i := fun i ↦ (H i).left (e i)) pair.fst
  have right := b.fst.mem (i := fun i ↦ (H i).right (e i)) pair.snd
  have hit : SP E (fun i ↦ .bit (decide (crosses (H i) (D i).X (e i)))) := by
    exact ((left.imp right).conj (right.imp left)).neg.iff fun _ ↦ by unfold crosses; tauto
  have edge := b.snd.fst.eqFin (j := e) k
  have one := Run.oneQ E
  have two : SP E (fun _ ↦ .rat 2) := (one.addQ one).congr fun _ ↦ by norm_num
  exact b.snd.snd.mulQ ((hit.iteQ one (Run.zeroQ E)).subQ (edge.iteQ two (Run.zeroQ E)))

variable {c y : ∀ i, Fin (m i) → ℤ} {φ : ∀ i, Fin (n i) → ℚ}
  {L : ∀ i, List (SignedCycles.Cut (n i) (m i))}

private lemma changedCostCode (w : SP E (fun i ↦ .integerVector (c i)))
    (sol : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (changedCost (c i) (y i))) := by
  refine sol.len.vector fun D r k ↦ ?_
  have val := (w.pull r).entry k
  have bit := ((sol.pull r).entry k).eqQ (Run.oneQ D)
  exact (bit.iteQ val.negQ val).congr fun _ ↦ by simp [changedCost,apply_ite Int.cast]

private lemma slackCode (a : SP E (fun i ↦ graphInput (H i)))
    (w : SP E (fun i ↦ .integerVector (c i))) (sol : SP E (fun i ↦ .integerVector (y i)))
    (price : SP E (fun i ↦ .rats (φ i))) (cuts : SP E (fun i ↦ .list encodeCut (L i))) :
    SP E (fun i ↦ .rats (slack (H i) (c i) (y i) (φ i) (L i))) := by
  have mat := inputCode a
  have cost := changedCostCode w sol
  refine sol.len.vector fun D r k ↦ ?_
  have line : SP D (fun i ↦ .rats fun v ↦ (changedIncidence (H i.1) (y i.1) v i.2 : ℚ)) := by
    have bit := ((sol.pull r).entry k).eqQ (Run.oneQ D)
    refine (a.fst.pull r).vector fun _ t j ↦ ?_
    have val := (((mat.pull (t.trans r)).get j).entry (k.pull t))
    exact ((bit.pull t).iteQ val.negQ val).congr fun _ ↦ by
      simp [changedIncidence,apply_ite Int.cast]
  have items : SP D (fun i ↦ .list Value.rat ((L i.1).map (fee (H i.1) i.2))) :=
    (cuts.pull r).listMap (d := fun _ ↦ Value.rat) (f := fun i ↦ fee (H i.1) i.2)
      fun _ t val ↦ feeCode (a.pull (t.trans r)) (k.pull t) val
  have total : SP D (fun i ↦ .rat ((L i.1).map (fee (H i.1) i.2)).sum) := by
    refine (items.sumQArray (x := fun i ↦ ((L i.1).map (fee (H i.1) i.2)).get)).congr fun i ↦ ?_
    rw [← List.sum_ofFn,List.ofFn_get]
  exact (((cost.pull r).entry k).subQ (line.dot (price.pull r))).subQ total

private lemma matrixBound {n' m' : ℕ} (f : Fin m' → Dart (Fin n')) (w : Fin m' → ℤ) :
    (model f w false).Small 1 := by
  rintro (d|j|⟨i,j,d⟩) (k|v|⟨l,v⟩|⟨l,k⟩)
  all_goals
    apply Nat.size_le.mpr
    simp only [model,Matrix.of_apply,entry,cap,Values,Dart.val,Pi.sub_apply,
      atom,sgn,Cone.Tariff.u,Cone.Tariff.slope,Cone.Tariff.factor,axis]
    first | decide | split_ifs <;> norm_num
  all_goals exact ((f j).diff (by grind)).elim

private lemma outputCode {b : ∀ i, Fin (n i) → ℤ}
    (seed : Act E (fun _ ↦ Seed.seed true)) (a : Act E (fun i ↦ graphInput (H i)))
    (hl : ∀ i, Loopless (H i)) (w : Act E (fun i ↦ .integerVector (c i)))
    (sol : Act E (fun i ↦ .integerVector (y i)))
    (opt : ∀ i, Optimal (H i) (b i) (c i) (y i)) :
    Computes E (fun i ↦ FlowOutput (H i) (b i) (c i)) := by
  let f := fun i ↦ coneOfChanges_aux_darts (H i) (hl i) (y i)
  let cost := fun i ↦ changedCost (c i) (y i)
  have graph : Act E (fun i ↦ Cone.graphCode (f i)) :=
    mapAct seed (a.pair sol) fun _ x ↦ residualGraph hl x.fst.fst (inputCode x.fst) x.snd
  have weights := mapAct seed (w.pair sol) fun _ x ↦ changedCostCode x.fst x.snd
  have mat := mapAct seed graph fun _ x ↦ matrixCode false x
  have rhs := mapAct seed weights fun _ x ↦ rhsCode false f x
  have obj := mapAct seed graph fun _ x ↦ objectiveCode false cost x
  obtain ⟨Z,cert,r⟩ := improvementStep_aux_number (E := E) (fun i ↦ rN (m i))
    (fun i ↦ cN (n i) (m i)) (fun i ↦ model (f i) (cost i) false)
    (seed.pair (mat.pair (rhs.pair obj))) (fun _ ↦ matrixBound _ _)
    (fun i ↦ final_ok _ _ (localPrice (H i) (hl i) (y i) (opt i)))
  have pos := fun i ↦ (cert i).pos
  have pr := mapAct seed (a.fst.pair r.fst) fun _ x ↦
    potentialCode (Z := Z) x.fst x.snd.fst pos x.snd.snd
  have cuts := mapAct seed (a.pair r.fst) fun _ x ↦
    listingCode (Z := Z) x.fst x.snd.fst pos x.snd.snd
  have sl := mapAct seed ((a.pair w).pair (sol.pair (pr.pair cuts))) fun _ x ↦
    slackCode x.fst.fst x.fst.snd x.snd.fst x.snd.snd.fst x.snd.snd.snd
  refine ⟨_,sol.pair (pr.pair (sl.pair cuts)),fun i ↦ Or.inr ?_⟩
  exact ⟨y i,_,_,_,(opt i).1,(opt i).2,certified (hl := hl i) (cert i),rfl⟩

end CutCode

private structure Input where
  n : ℕ
  m : ℕ
  H : SignedGraph (Fin n) (Fin m)
  b : Fin n → ℤ
  c : Fin m → ℤ
  hl : Loopless H

private def dim (i : Input) := i.n + i.m

private def src (i : Input) :=
  start (.pair (graphInput i.H) (.pair (.integerVector i.b) (.integerVector i.c)))

private lemma words : Time dim (fun i ↦ (src i).words) := by
  have hn : Time dim Input.n := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hm : Time dim Input.m := Small.base.mono fun _ ↦ Nat.le_add_left ..
  refine WordCost.pair (.const 4) (WordCost.pair ?_
    (WordCost.pair (WordCost.vec hn (.const 1)) (WordCost.vec hm (.const 1))))
  exact WordCost.pair (hn.add (.const 1)) (WordCost.vec hm
    (WordCost.pair (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
      (WordCost.index (hn.pull Sigma.fst))) (.const 3)))

private lemma solve :
    ∃ (q : ICode) (d e : ℕ), ∀ i : Input,
      Runs q d e (dim i) (src i) (FlowOutput i.H i.b i.c) := by
  let E := make dim src words
  have arg : Act E src := Act.arg _ rfl
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨y,sol,test,ok⟩ := optimize seed arg.snd.fst Input.hl arg.snd.snd.fst arg.snd.snd.snd
  have calcRun : Computes E (fun i ↦ FlowOutput i.H i.b i.c) := by
    refine branchAct (C := fun i ↦ i.H.incidence *ᵥ y i = i.b) test ?_ ?_
    · exact outputCode (actOn seed _) (actOn arg.snd.fst _) (fun i ↦ i.val.hl)
        (actOn arg.snd.snd.snd _) (actOn sol _) (fun i ↦ (ok i.val).1 i.property)
    · exact ⟨_,actOn (arg.snd.fst.fst.bool false) _,fun i ↦
        Or.inl ⟨rfl,(ok i.val).2 i.property⟩⟩
  obtain ⟨_,run,corr⟩ := calcRun
  exact Act.finish (N := dim) (src := src) (h := words) run corr

end binarySignedFlowsWithCutCertificates_aux_steps

/-- Proposition 13.8 (Binary signed flows with cut certificates). In strongly
polynomial time report infeasibility or minimize integral cost at the prescribed
demands and give the rational potential, nonnegative slack and weighted cuts
with an unbalanced cycle on each shore. -/
theorem binarySignedFlowsWithCutCertificates :
    ∃ (program : Program) (d e : ℕ), ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m))
      (b : Fin n → ℤ) (c : Fin m → ℤ), Loopless H →
      StrongRun program d e (n + m)
        (.pair (graphInput H) (.pair (.integerVector b) (.integerVector c)))
        (FlowOutput H b c) := by
  obtain ⟨p,d,e,run⟩ := binarySignedFlowsWithCutCertificates_aux_steps.solve
  refine ⟨.code p,d,e,fun {n m} H b c hl ↦ ?_⟩
  obtain ⟨t,out,exec,calls,time,bits,corr⟩ := run ⟨n,m,H,b,c,hl⟩
  rw [one_mul] at time bits
  exact ⟨t,out,.code exec,calls,time,bits,corr⟩

end GroupOptimization.DeltaModularIP
end
