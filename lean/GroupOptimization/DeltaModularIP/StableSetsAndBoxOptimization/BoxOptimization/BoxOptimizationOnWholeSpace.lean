import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.BoxOptimizationOnWholeSpace.Kernel
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Potentials.BalancesWithTables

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

open boxOptimizationOnWholeSpace_aux_range SignedCycles Finset
open boxOptimizationOnWholeSpace_aux_parts boxOptimizationOnWholeSpace_aux_reduction
open GroupConstrainedIP.Certificates

namespace Transport

variable {d q m : ℕ} {S : TUBlocks n}
    {M : Matrix (Fin m) (Fin (S.v+d)) ℤ} {Y : Fin S.t → Placement (S.v+d)}

private def Included (S : TUBlocks n) {d : ℕ} (Y : Fin S.t → Placement (S.v+d)) :=
  ∀ j i (v : Fin S.v) a, Y j i = some (Fin.castAdd d v,a) → (S.Λ j).sign v = some a

private def Single (M : Matrix (Fin m) (Fin k) ℤ) :=
  ∀ i u v, M i u ≠ 0 → M i v ≠ 0 → u = v

private def low (S : TUBlocks n) {d : ℕ} {M : Matrix (Fin m) (Fin (S.v+d)) ℤ}
    {Y : Fin S.t → Placement (S.v+d)} (e : {e // IsLink M Y e}) :=
  e.val.u.val < S.v ∧ e.val.v.val < S.v

private def edge (one : Single M) (inc : Included S Y) :
    {e : {e // IsLink M Y e} // low S e} ↪ {e : S.Link // S.IsLink e} := by
  have tag (e : {e // IsLink M Y e}) :
      ∃ j, e.val.source = Sum.inr j := by
    obtain ⟨⟨s,u,v,a,b⟩,lt,h⟩ := e
    cases s with
    | inr j => exact ⟨j,rfl⟩
    | inl i =>
      change M i u = (a : ℤ) ∧ M i v = (b : ℤ) at h
      exact (lt.ne (one i u v (ne_of_eq_of_ne h.1 a.ne_zero) (ne_of_eq_of_ne h.2 b.ne_zero))).elim
  let f (e : {e : {e // IsLink M Y e} // low S e}) : S.Link :=
    ⟨.inl (tag e.1).choose,⟨e.1.1.u.val,e.2.1⟩,⟨e.1.1.v.val,e.2.2⟩,e.1.1.a,e.1.1.b⟩
  have ok e : S.IsLink (f e) := by
    obtain ⟨lt,h⟩ := e.1.2
    rw [(tag e.1).choose_spec] at h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
    exact ⟨lt,inc _ i _ _ hi,inc _ j _ _ hj⟩
  refine ⟨fun e ↦ ⟨f e,ok e⟩,?_⟩
  intro e z eq
  have he := congrArg Subtype.val eq
  have j := Sum.inl.inj (congrArg TUBlocks.Link.source he)
  have s := (tag e.1).choose_spec.trans ((congrArg Sum.inr j).trans (tag z.1).choose_spec.symm)
  have u : e.1.1.u = z.1.1.u := Fin.ext (congrArg (fun x ↦ x.u.val) he)
  have v : e.1.1.v = z.1.1.v := Fin.ext (congrArg (fun x ↦ x.w.val) he)
  have a : e.1.1.a = z.1.1.a := congrArg TUBlocks.Link.a he
  have b : e.1.1.b = z.1.1.b := congrArg TUBlocks.Link.b he
  have same (x y : Link (S.v+d) m S.t) : x.source = y.source → x.u = y.u →
      x.v = y.v → x.a = y.a → x.b = y.b → x = y := by
    cases x
    cases y
    simp only
    rintro rfl rfl rfl rfl rfl
    rfl
  exact Subtype.ext (Subtype.ext (same _ _ s u v a b))

private def below (C : (linkGraph M Y).Cycle) :=
  ∀ i, (C.vertex i).val < S.v

private def project (one : Single M) (inc : Included S Y) (C : (linkGraph M Y).Cycle)
    (h : below (S := S) C) : S.linkGraph.Cycle := by
  have lo (i) : low S (C.edge i) := by
    change ((linkGraph M Y).left (C.edge i)).val < S.v ∧
      ((linkGraph M Y).right (C.edge i)).val < S.v
    rcases C.follows i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> exact ⟨h _,h _⟩
  let f : Fin C.length ↪ {e : {e // IsLink M Y e} // low S e} :=
    ⟨fun i ↦ ⟨C.edge i,lo i⟩, fun _ _ e ↦ C.edge.injective (congrArg Subtype.val e)⟩
  refine ⟨C.length,C.positive,⟨fun i ↦ ⟨(C.vertex i).val,h i⟩,fun i j e ↦
    C.vertex.injective (Fin.ext (congrArg (@Fin.val S.v) e))⟩,f.trans (edge one inc),?_⟩
  intro i
  rcases C.follows i with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨Fin.ext (congrArg (@Fin.val (S.v+d)) l),Fin.ext (congrArg (@Fin.val (S.v+d)) r)⟩
  exact .inr ⟨Fin.ext (congrArg (@Fin.val (S.v+d)) l),Fin.ext (congrArg (@Fin.val (S.v+d)) r)⟩

/-- At most one member of a disjoint packing meets each new vertex.
Every cycle avoiding the new vertices retains both its signs and edge identities. -/
private theorem packing (one : Single M) (inc : Included S Y)
    (bound : S.linkGraph.PackingAtMost q) : ComponentPacking (linkGraph M Y) (q+d) := by
  rintro _ ⟨C,neg,sep⟩
  let X := univ.filter fun i ↦ below (S := S) (C i)
  have few : (Xᶜ : Finset _).card ≤ d := by
    have bad (i : ↥(Xᶜ : Finset _)) : ∃ v, S.v ≤ ((C i.val).vertex v).val := by
      have notin : i.val ∉ X := Finset.mem_compl.mp i.2
      have e : ¬ below (S := S) (C i.val) := fun h ↦ notin (mem_filter.mpr ⟨mem_univ _,h⟩)
      simpa only [below, not_forall, not_lt] using e
    choose v hv using bad
    let f : ↥(Xᶜ : Finset _) → Fin d :=
      fun i ↦ ⟨((C i.val).vertex (v i)).val - S.v,by
        have := ((C i.val).vertex (v i)).isLt
        have := hv i
        omega⟩
    have inj : Function.Injective f := by
      intro i j eq
      have same : (C i.val).vertex (v i) = (C j.val).vertex (v j) := by
        have e := congrArg Fin.val eq
        simp only [f] at e
        exact Fin.ext (by have := hv i; have := hv j; omega)
      by_contra ne
      exact Set.disjoint_left.mp (sep (mt Subtype.ext ne)) (Set.mem_range_self (v i)) ⟨v j,same.symm⟩
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have many : Fintype.card (Fin (q+1)) ≤ Fintype.card X := by
    have eq := card_compl_add_card X
    simp only [Fintype.card_fin,Fintype.card_coe] at eq ⊢
    omega
  let f := (Function.Embedding.nonempty_of_card_le many).some
  have h i : below (S := S) (C (f i)) := (mem_filter.mp (f i).property).2
  refine bound ⟨fun i ↦ project one inc (C (f i)) (h i),fun i ↦ (neg (f i)).1,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨u,rfl⟩ ⟨v,e⟩
  exact Set.disjoint_left.mp (sep (fun a ↦ ne (f.injective (Subtype.ext a))))
    (Set.mem_range_self u) ⟨v,Fin.ext (congrArg (@Fin.val S.v) e)⟩

end Transport

namespace Catalog

variable {A : Ω → Catalog}

private def reply (A : Catalog) (o : Option A.Pick) := Value.pair (.bit o.isSome)
  (match o with
  | none => .bit false
  | some s => choices s)

private def price (A : Catalog) (o : Option A.Pick) : ℚ := (o.map A.cost).getD 0

private def Best (A : Catalog) (P : A.Pick → Prop) (out : Value) :=
  (out = .pair (.bit false) (.bit false) ∧ ¬ ∃ s, P s) ∨
  ∃ s : A.Pick, out = .pair (.bit true) (choices s) ∧ P s ∧
    ∀ a, P a → A.cost s ≤ A.cost a

private def Range (A : Catalog) (P : A.Pick → Prop) {m : ℕ} (v : Fin m → Value) : Prop :=
  ∃ f : Fin m → Option A.Pick, (∀ j, v j = A.reply (f j)) ∧
    (∀ j s, f j = some s → P s) ∧
    (∀ s, P s → ∃ j b, f j = some b ∧ A.cost b ≤ A.cost s)

private def Covers (A : Catalog) {m : ℕ} (v : Fin m → Value) : Prop := A.Range A.validPick v

private theorem costCode {s : ∀ i, (A i).Pick} (tab : SP E (fun i ↦ (A i).code))
    (pick : SP E (fun i ↦ choices (s i))) :
    SP E (fun i ↦ .rat ((A i).cost (s i))) := by
  refine tab.len.sumQ fun _ t j ↦ ?_
  have row := ((tab.pull t).get (i := fun i ↦ i.2) j).snd.snd
  have idx := (pick.pull t).get (i := fun i ↦ i.2) j
  exact (row.get (i := fun i ↦ s i.1 i.2) idx).snd.snd.fst

private theorem priceCode {o : ∀ i, Option (A i).Pick}
    (tab : SP E (fun i ↦ (A i).code))
    (hit : SP E (fun i ↦ (A i).reply (o i))) :
    SP E (fun i ↦ .rat ((A i).price (o i))) := by
  refine hit.fst.holds.branchOn ?_ ?_
  · intro D r
    choose s hs using fun i : {i // (o i).isSome = true} ↦ Option.isSome_iff_exists.mp i.2
    have sel : SP D (fun i ↦ choices (s i)) :=
      (hit.snd.pull r).congr fun i ↦ by simp only [hs i]
    exact (costCode (E := D) (A := fun i ↦ A i.1) (s := s) (tab.pull r) sel).congr
      fun i ↦ by simp [price,hs i]
  intro D r
  exact (Run.zeroQ D).congr fun i ↦ by simp [price,Option.not_isSome_iff_eq_none.mp i.2]

private theorem compare {m : Ω → ℕ} {C : ∀ i, Fin (m i) → Prop} [∀ i, DecidablePred (C i)]
    {x : ∀ i, Fin (m i) → ℚ}
    (data : SP E (fun i ↦ .vec (m i) fun j ↦ .pair (.bit (decide (C i j))) (.rat (x i j))))
    (ex : ∀ i, ∃ j, C i j) :
    ∃ b : ∀ i, Fin (m i), SP E (fun i ↦ .idx (b i).val) ∧
      ∀ i, C i (b i) ∧ ∀ j, C i j → x i (b i) ≤ x i j := by
  let R := fun i b ↦ C i b ∧ ∀ j, C i j → x i b ≤ x i j
  have win i : ∃ b, R i b := by
    obtain ⟨j,hj⟩ := ex i
    obtain ⟨b,hb,min⟩ := exists_min_image (univ.filter (C i)) (x i)
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact ⟨b,(mem_filter.mp hb).2,fun l hl ↦ min l (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩
  refine ⟨_,data.len.selectIndex (R := R) win ?_,fun i ↦ pick_spec (win i)⟩
  intro _ r b
  have row := (data.pull r).get (i := fun i ↦ i.2) b
  refine row.fst.conj ((data.len.pull r).all
    (R := fun i j ↦ C i.1 j → x i.1 i.2 ≤ x i.1 j) ?_)
  intro _ t j
  have other := (data.pull (t.trans r)).get (i := fun i ↦ i.2) j
  exact other.fst.imp ((row.snd.pull t).leQ other.snd)

private theorem minimize {m : Ω → ℕ} {v : ∀ i, Fin (m i) → Value}
    {ok : ∀ i, (A i).Pick → Prop}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (tab : Fast E (fun i ↦ (A i).code)) (data : Fast E (fun i ↦ .vec (m i) (v i)))
    (covers : ∀ i, (A i).Range (ok i) (v i)) : Solves E (fun i ↦ (A i).Best (ok i)) := by
  choose f eq ok full using covers
  let C := fun i j ↦ (f i j).isSome = true
  let P := fun i ↦ ∃ j, C i j
  have raw := data.congr (y := fun i ↦ .vec (m i) fun j ↦ (A i).reply (f i j))
    (fun i ↦ congrArg _ (funext (eq i)))
  have costs : Fast E (fun i ↦ .vec (m i) fun j ↦
      .pair (.bit (decide (C i j))) (.rat ((A i).price (f i j)))) := by
    refine Fast.sp unit (tab.pair raw) fun _ a ↦ a.snd.len.vec fun D r j ↦ ?_
    have z := (a.snd.pull r).get (i := fun i ↦ i.2) j
    exact z.fst.holds.both (priceCode (E := D) (A := fun i ↦ A i.1)
      (o := fun i ↦ f i.1 i.2) (a.fst.pull r) z)
  have test : Fast E (fun i ↦ .bit (decide (P i))) :=
    Fast.sp unit costs fun _ z ↦ z.len.any (R := C) fun _ r j ↦
      ((z.pull r).get (i := fun i ↦ i.2) j).fst
  refine Solves.branch (C := P) test ?_ ?_
  · refine Part.Table.compute (unit.on P) ((costs.pair raw).on P) fun D a ↦ ?_
    obtain ⟨b,hb,best⟩ := compare (E := D) (C := fun i ↦ C i.1) a.fst (fun i ↦ i.2)
    refine ⟨_,a.snd.get (i := b) hb,fun i ↦ ?_⟩
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (best i).1
    refine .inr ⟨s,by rw [hs]; rfl,ok i.1 _ _ hs,fun x hx ↦ ?_⟩
    obtain ⟨j,y,hy,le⟩ := full i.1 x hx
    have k := (best i).2 j (by simp [C,hy])
    exact le_trans (by simpa [price,hs,hy] using k) le
  have no := Fast.sp unit unit fun D _ ↦ (Run.no D).both (Run.no D)
  refine ⟨_,no.on _,fun i ↦ .inl ⟨rfl,?_⟩⟩
  rintro ⟨s,hs⟩
  obtain ⟨j,y,hy,_⟩ := full i.1 s hs
  exact i.2 ⟨j,by simp [C,hy]⟩

private theorem select {m : Ω → ℕ} {v : ∀ i, Fin (m i) → Value}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (tab : Fast E (fun i ↦ (A i).code)) (data : Fast E (fun i ↦ .vec (m i) (v i)))
    (covers : ∀ i, (A i).Covers (v i)) : Solves E (fun i ↦ (A i).Result) :=
  minimize (A := A) (ok := fun i ↦ (A i).validPick) unit tab data covers

end Catalog

namespace Demand

open Terminal

variable (A : Catalog)

private theorem includes (R : Region) :
    Transport.Included (d := 3) R.part.piece (Terminal.kernel R) := by
  intro j i v a h
  apply present R j (i := i)
  change some (dummy i (y R j i)) = some (Fin.castAdd 3 (show Fin R.S.v from v),a) at h
  change Fin R.S.v at v
  cases e : y R j i with
  | none =>
    have eq := congrArg (fun z ↦ z.1.val) (Option.some.inj h)
    simp [e,dummy] at eq
    omega
  | some z =>
    obtain ⟨w,b⟩ := z
    rw [e] at h
    have ha := Option.some.inj h
    have hw : w = v := Fin.ext (congrArg (fun z ↦ z.1.val) ha)
    have hb : b = a := congrArg Prod.snd ha
    rw [hw,hb]

private def limit := ∑ j, 3 * (A.O j).radius

private def side (s : A.Pick) : Triple := Terminal.flow A s ∘ Fin.natAdd A.R.S.v

private theorem small (s : A.Pick) (i : Fin 3) :
    |side A s i| ≤ (limit A : ℤ) := by
  let v := Fin.natAdd A.R.S.v i
  have term (j : A.R.idx) (k : Fin 3) :
      |((A.C j).entry (s j)).q k * Terminal.vec (Terminal.kernel A.R j k) v| ≤ ((A.O j).radius : ℤ) := by
    have h := (A.valid j).2.2.2.1 (s j) k
    generalize Terminal.kernel A.R j k = e
    cases e with
    | none => simp [Terminal.vec]
    | some p =>
      obtain ⟨w,b⟩ := p
      by_cases hv : v = w
      · rcases Int.units_eq_one_or b with rfl | rfl <;>
          simpa [Terminal.vec,signedUnit,hv,abs_mul] using h
      simp [Terminal.vec,signedUnit,hv]
  unfold side limit
  rw [expand]
  simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k _ ↦ term j k)).trans (by simp))

private theorem scaled : Scaled (factor A.R.B.y₀) (Terminal.target A) := by
  choose a eq using fun j ↦ (A.valid j).1
  refine ⟨-(∑ j, ∑ i, a j i • Terminal.col A.R j i),?_⟩
  ext v
  simp only [Terminal.target,Pi.smul_apply,Pi.neg_apply,Finset.sum_apply,smul_eq_mul,intVec,
    Int.cast_neg,Int.cast_sum,Int.cast_mul,mul_neg,Finset.mul_sum]
  refine congrArg Neg.neg (sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_)
  have h : (a j i : ℚ) = (factor A.R.B.y₀ : ℚ) * (A.O j).α i := congrFun (eq j) i
  rw [h,mul_assoc]

private abbrev number := (2 * limit A + 1)^3

private def need (b : Fin A.R.S.v → ℤ) (j : Fin (number A)) :=
  Fin.append b (level (0 : Triple) (limit A) j)

private theorem covers (s : A.Pick) {b : Fin A.R.S.v → ℤ}
    (h : intVec ℚ b = Terminal.target A) (ker : A.R.b = true) (ok : A.validPick s) :
    ∃ j, Terminal.flow A s = need A b j := by
  have e := ((kernel_eq A ker s).mp ok.1).trans h.symm
  let f := fun i ↦ (⟨(side A s i + limit A).toNat, by
    have := abs_le.mp (small A s i)
    omega⟩ : Fin (2 * limit A + 1))
  refine ⟨finFunctionFinEquiv f,?_⟩
  funext u
  induction u using Fin.addCases with
  | left k =>
    rw [need,Fin.append_left]
    exact Int.cast_injective (α := ℚ) (congrFun e k)
  | right k =>
    rw [need,Fin.append_right,level,Equiv.symm_apply_apply]
    change side A s k = _
    simp only [Pi.zero_apply,f]
    have := abs_le.mp (small A s k)
    omega

private theorem success {b : Fin A.R.S.v → ℤ} (h : intVec ℚ b = Terminal.target A)
    (ker : A.R.b = true) {v : Fin (number A) → Value}
    (solved : ∀ j, BalanceReply (Terminal.kernel A.R) A.C (need A b j) A.R.B.labels.r (v j)) :
    A.Covers v := by
  let good := fun (j : Fin (number A)) (s : A.Pick) ↦
    Terminal.flow A s = need A b j ∧ A.tag s = A.R.B.labels.r
  have row j : ∃ o : Option A.Pick, v j = A.reply o ∧ (∀ s, o = some s → good j s) ∧
      ∀ s, good j s → ∃ a, o = some a ∧ A.cost a ≤ A.cost s := by
    rcases solved j with ⟨e,no⟩|⟨s,e,hx,best⟩
    · exact ⟨none,e,by simp,fun s hs ↦ (no ⟨s,hs⟩).elim⟩
    exact ⟨some s,e,by rintro y h; cases h; exact hx,fun y hy ↦ ⟨s,rfl,best _ hy⟩⟩
  choose f eq ok full using row
  refine ⟨f,eq,fun j s e ↦ ?_,fun s hs ↦ ?_⟩
  · obtain ⟨g,t⟩ := ok j s e
    refine ⟨(kernel_eq A ker s).mpr ?_,t⟩
    rw [g,← h]
    ext i
    simp [intVec,need]
  obtain ⟨j,hj⟩ := covers A s h ker hs
  exact ⟨j,full j s ⟨hj,hs.2⟩⟩

end Demand

namespace Terminal

private def encode (z : Fin n × ℤˣ) := Value.pair (.idx z.1.val) (.bit (decide (z.2 = -1)))

private def port (e : End n) := Value.ofList encode e.toList

private theorem decode {n : Ω → ℕ} {u : ∀ i, Fin (n i)} {a : Ω → ℤˣ}
    (h : SP E (fun i ↦ .integerVector (signedUnit (u i) (a i)))) :
    SP E (fun i ↦ encode (u i,a i)) := by
  let P := fun i k ↦ signedUnit (u i) (a i) k ≠ 0
  have ex i : ∃ k, P i k := ⟨u i,by simp [P,signedUnit]⟩
  have idx : SP E (fun i ↦ .idx (u i).val) := by
    refine (h.len.selectIndex (R := P) ex ?_).congr fun i ↦ ?_
    · intro D r j
      exact (((h.pull r).entry j).eqQ (Run.zeroQ D)).neg.iff fun _ ↦ not_congr Int.cast_eq_zero
    have e : pick (ex i) = u i := by
      by_contra hn
      exact pick_spec (ex i) (by simp [signedUnit,hn])
    rw [e]
  refine idx.both (Q := fun _ _ ↦ True) ?_
  exact ((h.entry (j := u) idx).ltQ (Run.zeroQ E)).iff fun i ↦ by
    rcases Int.units_eq_one_or (a i) with t|t <;> simp [signedUnit,t]

private theorem splitCode {n : Ω → ℕ} {e : ∀ i, End (n i)} {z : Ω → Value}
    (h : SP E (fun i ↦ .integerVector (vec (e i))))
    (yes : ∀ (D : Env {i // (e i).isSome = true}), Lift D E Subtype.val →
      ∀ (a : ∀ i : {i // (e i).isSome = true}, Fin (n i.val) × ℤˣ),
      (∀ i, e i.val = some (a i)) → SP D (fun i ↦ encode (a i)) → SP D (fun i ↦ z i.val))
    (no : ∀ (D : Env {i // ¬ (e i).isSome = true}), Lift D E Subtype.val →
      SP D (fun i ↦ z i.val)) : SP E z := by
  have test := h.len.any (R := fun i k ↦ vec (e i) k ≠ 0)
    fun D r j ↦ (((h.pull r).entry j).eqQ (Run.zeroQ D)).neg.iff fun _ ↦ not_congr Int.cast_eq_zero
  have hit := test.iff (B := fun i ↦ (e i).isSome = true) fun i ↦ by
    cases e i with
    | none => simp [vec]
    | some z =>
      obtain ⟨u,a⟩ := z
      exact iff_of_true ⟨u,by simp [vec,signedUnit]⟩ rfl
  refine hit.branchOn ?_ no
  intro D r
  choose a ha using fun i : {i // (e i).isSome = true} ↦ Option.isSome_iff_exists.mp i.2
  exact yes D r a ha (decode (E := D) (u := fun i ↦ (a i).1) (a := fun i ↦ (a i).2)
    ((h.pull r).congr fun i ↦ by rw [ha]; rfl))

private theorem portCode {n : Ω → ℕ} {e : ∀ i, End (n i)}
    (h : SP E (fun i ↦ .integerVector (vec (e i)))) :
    SP E (fun i ↦ port (e i)) := by
  refine splitCode (e := e) h ?_ ?_
  · intro D r a ha z
    exact (z.singleton (e := fun _ ↦ encode) (a := a)).congr fun i ↦ by rw [ha]; rfl
  intro D r
  exact (Run.nil D (fun i ↦ @encode (n i.val))).congr fun i ↦ by
    rw [Option.not_isSome_iff_eq_none.mp i.2]; rfl

private theorem dummyCode {n : Ω → ℕ} {e : ∀ i, End (n i)} {j : Ω → Fin 3}
    (h : SP E (fun i ↦ .integerVector (vec (e i)))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ port (some (dummy (j i) (e i)))) := by
  suffices a : SP E (fun i ↦ encode (dummy (j i) (e i))) from
    a.singleton (e := fun _ ↦ encode) (a := fun i ↦ dummy (j i) (e i))
  refine splitCode (e := e) h ?_ ?_
  · intro D r a ha z
    exact z.congr fun i ↦ by rw [ha]; rfl
  intro D r
  exact (((h.len.pull r).add (idx.pull r)).both (Run.no D)).congr fun i ↦ by
    simp [Option.not_isSome_iff_eq_none.mp i.2,dummy,encode]

private def columns (R : Region) :=
  Value.vec R.S.t fun j ↦ .vec 3 fun i ↦ .integerVector (col R j i)

variable {R : Ω → Region}

private theorem columnsCode (h : SP E (fun i ↦ (R i).data))
    (a : SP E (fun i ↦ (R i).active)) : SP E (fun i ↦ columns (R i)) := by
  have d := h.snd.fst
  refine d.len.vec fun D r j ↦ ?_
  have z := ((d.pull r).get (i := fun i ↦ i.2) j).snd.fst
  have on := (a.pull r).get (i := fun i ↦ i.2) j
  have none := h.fst.snd.snd.fst.len.zeroHeights
  refine (Run.const D 3).vec fun F s k ↦ ?_
  have rawCode : SP F (fun i ↦ .integerVector (raw (R i.1.1) i.1.2 i.2)) := by
    refine (k.lt (z.len.pull s)).branchOn ?_ ?_
    · intro H t
      exact ((z.pull (t.trans s)).get (E := H) (i := fun i ↦ ⟨i.1.2.val,i.2⟩)
        (k.pull t)).congr fun i ↦ by simp only [raw,dite_eq_left i.2]
    intro H t
    exact (none.pull (t.trans (s.trans r))).congr fun i ↦ by
      simp only [raw,dite_eq_right i.2]; rfl
  refine ((on.pull s).ite rawCode (none.pull (s.trans r))).congr fun i ↦ ?_
  unfold col
  split <;> rfl

private theorem kernelCode (h : SP E (fun i ↦ columns (R i))) :
    SP E (fun i ↦ .vec (R i).S.t fun j ↦ placementInput (Terminal.kernel (R i) j)) := by
  refine h.len.vec fun _ r j ↦ (Run.const _ 3).vec fun D t k ↦ ?_
  have c := ((h.pull (t.trans r)).get (i := fun i ↦ i.1.2) (j.pull t)).get (i := fun i ↦ i.2) k
  exact dummyCode (E := D) (e := fun i ↦ y (R i.1.1) i.1.2 i.2) (j := fun i ↦ i.2)
    (c.congr fun i ↦ by rw [actual]) k

end Terminal

namespace Demand

open Terminal

variable {A : Ω → Catalog}

private theorem targetCode (size : SP E (fun i ↦ .idx (A i).R.S.v))
    (cols : SP E (fun i ↦ Terminal.columns (A i).R)) (tab : SP E (fun i ↦ (A i).code)) :
    SP E (fun i ↦ .rats (Terminal.target (A i))) := by
  refine size.vector fun _ r v ↦ ?_
  refine Run.congr (he := fun i ↦ ?_) (Run.negQ ((tab.len.pull r).sumQ
    (x := fun i j ↦ ∑ k, ((A i.1).O j).α k * Terminal.col (A i.1).R j k i.2) ?_))
  swap
  · simp [Terminal.target,intVec]
  intro D s j
  have row := ((tab.pull (s.trans r)).get (i := fun i ↦ i.2) j).fst
  have block := (cols.pull (s.trans r)).get (i := fun i ↦ i.2) j
  refine row.len.sumQ fun _ t k ↦ ?_
  have a := (block.pull t).get (i := fun i ↦ i.2) k
  exact ((row.pull t).entry k).mulQ (a.entry (j := fun i ↦ i.1.1.2) (v.pull (t.trans s)))

private def request (A : Catalog) (b : Fin A.R.S.v → ℤ) (j : Fin (number A)) :=
  balanceInput A.R.B.labels.e (Terminal.kernel A.R) A.C (need A b j) A.R.B.labels.r

private theorem input {b : ∀ i, Fin (A i).R.S.v → ℤ} {j : ∀ i, Fin (number (A i))}
    (labels : SP E (fun i ↦ (A i).R.B.labels.input))
    (place : SP E (fun i ↦ .vec (A i).R.S.t fun j ↦ placementInput (Terminal.kernel (A i).R j)))
    (tab : SP E (fun i ↦ (A i).code))
    (base : SP E (fun i ↦ .integerVector (b i)))
    (tail : SP E (fun i ↦ .integerVector (level (0 : Triple) (limit (A i)) (j i)))) :
    SP E (fun i ↦ request (A i) (b i) (j i)) := by
  have rhs := appendProgram base tail
  refine labels.fst.both (Q := fun _ _ ↦ True) (Run.both (P := fun _ _ ↦ True)
    (tab.len.vec ?_) (rhs.both labels.snd.snd))
  intro _ r k
  have row := ((tab.pull r).get (i := fun i ↦ i.2) k).snd.snd
  have pos := (place.pull r).get (i := fun i ↦ i.2) k
  refine pos.both (Q := fun _ _ ↦ True) (row.len.vec ?_)
  intro _ t x
  have z := (row.pull t).get (i := fun i ↦ i.2) x
  exact z.fst.both (z.snd.fst.both z.snd.snd.fst)

private def size (A : Catalog) := A.R.S.v + 3 + A.R.S.t + ∑ j, (A.C j).size

private theorem call {q : ℕ} {b : ∀ i, Fin (A i).R.S.v → ℤ} {j : ∀ i, Fin (number (A i))}
    (order : ∀ i, (A i).R.B.labels.m ≤ g)
    (pack : ∀ i, (A i).R.part.piece.linkGraph.PackingAtMost q)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (A i).R.data))
    (tab : Fast E (fun i ↦ (A i).code))
    (place : Fast E (fun i ↦ .vec (A i).R.S.t fun j ↦ placementInput (Terminal.kernel (A i).R j)))
    (base : Fast E (fun i ↦ .integerVector (b i)))
    (tail : Fast E (fun i ↦ .integerVector (level (0 : Triple) (limit (A i)) (j i)))) :
    Solves E (fun i ↦ BalanceReply (Terminal.kernel (A i).R) (A i).C
      (need (A i) (b i) (j i)) (A i).R.B.labels.r) := by
  have labels := h.snd.snd.snd.fst.snd.snd.snd.snd
  have data := Fast.sp unit (labels.pair (place.pair (tab.pair (base.pair tail)))) fun _ z ↦
    input (A := A) (b := b) (j := j) z.fst z.snd.fst z.snd.snd.fst z.snd.snd.snd.fst z.snd.snd.snd.snd
  have bound : Fast E (fun i ↦ .idx (size (A i))) := by
    refine Fast.sp unit (h.fst.snd.snd.fst.pair tab) fun D z ↦ ?_
    exact ((z.fst.len.add (Run.const D 3)).add z.snd.len).add
      (z.snd.len.sumIdx (x := fun i j ↦ ((A i).C j).size) fun _ r k ↦
        ((z.snd.pull r).get (i := fun i ↦ i.2) k).snd.snd.len)
  obtain ⟨p,d,e,run⟩ := balancesWithTables (q+3) (g+2) (by omega)
  refine (unit.pair data).call (q := p) (d := d) (e := e) (s := fun i ↦ size (A i))
    (bound.fit.1.mono fun i ↦ Nat.le_succ _) fun i ↦ ?_
  refine run (A i).R.B.labels.e _ _ _ _ ((order i).trans (Nat.le_add_right _ _))
    (fun l ↦ ⟨((A i).valid l).2.1,((A i).valid l).2.2.1,placed _ _ _⟩) ?_
  exact Transport.packing (S := (A i).R.part.piece) (d := 3)
    (fun k ↦ k.elim0) (includes _) (pack i)

private theorem solve {q : ℕ} (ker : ∀ i, (A i).R.b = true)
    (order : ∀ i, (A i).R.B.labels.m ≤ g)
    (pack : ∀ i, (A i).R.part.piece.linkGraph.PackingAtMost q)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (A i).R.data))
    (cols : Fast E (fun i ↦ Terminal.columns (A i).R)) (tab : Fast E (fun i ↦ (A i).code)) :
    Solves E (fun i ↦ (A i).Result) := by
  have goal := Fast.sp unit (h.fst.snd.snd.fst.pair (cols.pair tab)) fun _ z ↦
    targetCode (A := A) z.fst.len z.snd.fst z.snd.snd
  have den := Fast.sp unit h.snd.snd.snd.fst.fst fun _ z ↦
    factors (v := fun i ↦ (A i).R.B.y₀) z
  obtain ⟨b,base,test,ok⟩ := Scaled.integer (fun i ↦ positive (A i).R.B.y₀)
    (fun i ↦ scaled (A i)) unit den goal
  let P := fun i ↦ intVec ℚ (b i) = Terminal.target (A i)
  refine Solves.branch (C := P) test ?_ ?_
  · have radius : Fast E (fun i ↦ .idx (limit (A i))) := by
      refine Fast.sp unit tab fun _ z ↦ z.len.sumIdx fun D r k ↦ ?_
      exact (Run.const D 3).mul (((z.pull r).get (i := fun i ↦ i.2) k).snd.fst)
    have zero : Fast E (fun _ ↦ .integerVector (0 : Triple)) :=
      Fast.sp unit unit fun D _ ↦ (Run.const D 3).zeroHeights
    have all := levels (a := fun _ ↦ (0 : Triple)) 3 (fun _ ↦ le_rfl) unit zero radius
    have place := Fast.sp unit cols fun _ z ↦ kernelCode (R := fun i ↦ (A i).R) z
    have count := Fast.sp unit all fun _ a ↦ a.len
    obtain ⟨v,hv,good⟩ := count.tab (P := fun i j ↦ BalanceReply (Terminal.kernel (A i).R)
        (A i).C (need (A i) (b i) j) (A i).R.B.labels.r) fun D l j ↦
      call (E := D) (A := fun i ↦ A i.1) (b := fun i ↦ b i.1) (j := fun i ↦ i.2)
        (g := g) (q := q) (fun i ↦ order i.1) (fun i ↦ pack i.1)
        (l unit) (l h) (l tab) (l place) (l base)
        (Fast.sp (l unit) ((l all).pair j) fun _ z ↦ z.fst.get (i := fun i ↦ i.2) z.snd)
    exact Catalog.select (E := E.on P) (A := fun i ↦ A i.1) (v := fun i ↦ v i.1)
      (unit.on P) (tab.on P) (hv.on P) (fun i ↦ success _ i.2 (ker i.1) (good i.1))
  have no := Fast.sp unit unit fun D _ ↦ (Run.no D).both (Run.no D)
  refine ⟨_,no.on _,fun i ↦ .inl ⟨rfl,?_⟩⟩
  rintro ⟨s,hs⟩
  exact i.2 (ok i.1 ⟨_,(kernel_eq _ (ker i.1) s).mp hs.1⟩)

end Demand

namespace Potential

/-- Translation preserves the identity of every option, including ties. -/
private def move {G H : Type} (C : TraceTable G) (f : G ↪ H) {z : Triple} (hz : z ∈ W) :
    TraceTable H where
  size := C.size
  entry i := ⟨(C.entry i).q + z, f (C.entry i).h, (C.entry i).c⟩
  valid i := by
    have h := C.valid i
    simp only [W,Set.mem_ofPred_eq,Pi.add_apply] at h hz ⊢
    omega
  distinct := by
    intro i j h
    exact C.distinct (Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (f.injective (congrArg Prod.snd h)))

private theorem options {G : Type} [AddCommGroup G] [Fintype G]
    {C : TraceTable G} (cost : IntegralCosts C) (ex : C.Exchange)
    (f : G ↪ ℕ) {z : Triple} (hz : z ∈ W) : OptionTable (move C f hz) := by
  obtain ⟨_,_,_,_,all⟩ := exchangeProperty
  let D := move C (Function.Embedding.refl G) hz
  have change : TableChange C D.Offers := by
    refine .inr (.inl ⟨z,hz,fun ξ a c ↦ ?_⟩)
    change (∃ i : Fin C.size,
      Ports.Entry.mk ((C.entry i).q + z) (C.entry i).h (C.entry i).c = ⟨ξ,a,c⟩) ↔
      ∃ i, C.entry i = ⟨ξ - z,a,c⟩
    refine exists_congr fun i ↦ ?_
    cases C.entry i
    simp only [Ports.Entry.mk.injEq,eq_sub_iff_add_eq]
  obtain ⟨_,⟨l,u,box⟩,root,_⟩ := (all D).2 (((all C).2 ex).2.2.2.1 D change)
  have mem {ξ} (h : D.cheapest ξ ≠ ⊤) : ξ ∈ D.domain := by
    by_contra out
    have ne (i) : (D.entry i).q ≠ ξ := fun e ↦ out (mem_image.mpr ⟨i,mem_univ _,e⟩)
    exact h (by simp [TraceTable.cheapest,ne])
  refine ⟨cost,⟨l,u,fun ξ ↦ ?_⟩,?_⟩
  · change ξ ∈ (↑D.domain : Set Triple) ↔ _
    rw [box]
    rfl
  change StableBox.RootInequalities D.cheapest
  intro ξ x a b ha hb dot y _
  exact root ξ (mem x) a b ha hb dot (mem y) (by simp)

open Terminal

private theorem consistent (R : Region) (j : R.idx) (i i' : Fin 3) (v : Fin R.S.v)
    (a b : ℤˣ) (h : ports R j i = some (v,a)) (k : ports R j i' = some (v,b)) : a = b :=
  Option.some.inj ((sign R j h).2.symm.trans (sign R j k).2)

private theorem valQ (v : Fin n) (a : ℤˣ) (φ : Fin n → ℚ) :
    readQ (some (v,a)) φ = ((a : ℤ) : ℚ) * φ v := by
  simp [readQ,Terminal.vec,signedUnit,dotProduct,intVec,ite_mul]

private theorem nilQ (φ : Fin n → ℚ) : readQ none φ = 0 := by
  simp [readQ,Terminal.vec,dotProduct,intVec]

private def cycleQ (p : Placement n) (φ : Fin n → ℚ) : Fin 3 → ℚ :=
  let a := fun i ↦ readQ (p i) φ
  ![a 2 - a 0, a 0 - a 1, a 1 - a 2]

private theorem cycle_add (p : Placement n) (φ ψ : Fin n → ℚ) :
    cycleQ p (φ + ψ) = cycleQ p φ + cycleQ p ψ := by
  ext i
  fin_cases i <;> simp [cycleQ,readQ,dotProduct_add] <;> ring

private theorem cycle_int (p : Placement n) (z : Fin n → ℤ) :
    cycleQ p (intVec ℚ z) = intVec ℚ (trace p z) := by
  let val (i : Fin 3) : ℤ := match p i with
    | none => 0
    | some (v,a) => (a : ℤ) * z v
  have eq i : readQ (p i) (intVec ℚ z) = (val i : ℚ) := by
    unfold val
    cases p i with
    | none => simp [nilQ]
    | some a => obtain ⟨v,a⟩ := a; simp [valQ,intVec]
  change _ = intVec ℚ ![val 2 - val 0, val 0 - val 1, val 1 - val 2]
  ext i
  fin_cases i <;> simp only [cycleQ,eq] <;> simp [intVec]

private theorem trace_mem (p : Placement n) (z : Fin n → ℤ) : trace p z ∈ W := by
  simp [W,trace]

private def restrict (R : Region) (φ : Fin R.S.v → ℚ) :=
  fun v ↦ if R.part.site v then φ v else 0

private theorem masked (R : Region) (j : R.idx) (φ : Fin R.S.v → ℚ) (i : Fin 3) :
    readQ (y R j i) φ = intVec ℚ (raw R j i) ⬝ᵥ restrict R φ := by
  rw [readQ,actual]
  unfold dotProduct
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases h : raw R j i v = 0
  · simp [intVec,Terminal.col,restrict,h,ite_apply]
  have eq : R.part.block j ↔ R.part.site v := by
    rcases listed R j i with e|⟨w,a,hw,e⟩
    · simp [e] at h
    have same : v = w := by
      by_contra ne
      exact h (by simp [e,signedUnit,ne])
    subst w
    exact R.part.agree j v a hw
  by_cases on' : R.part.site v <;> simp [intVec,Terminal.col,restrict,eq,on']

private theorem rotation {V : Type} (B : BlockChart n V) (hr : B.r ≤ 2)
    (φ : Fin n → ℚ) (u : Fin 3 → ℚ)
    (e : ∀ i : Fin 3, u i = intVec ℚ
      (if h : i.val < B.r+1 then B.a ⟨i.val,h⟩ else 0) ⬝ᵥ φ) :
    let f := u ∘ pos B.r
    ![f 2 - f 0, f 0 - f 1, f 1 - f 2] = Padding.triple
      (B.rowTrace ((overQ (differences B.a))ᵀ *ᵥ φ)) := by
  have diff (i : Fin B.r) : ((overQ (differences B.a))ᵀ *ᵥ φ) i =
      intVec ℚ (B.a i.castSucc) ⬝ᵥ φ - intVec ℚ (B.a i.succ) ⬝ᵥ φ := by
    rw [← sub_dotProduct]
    simp [mulVec,dotProduct,differences,overQ,intVec]
  obtain ⟨p,T,b,r,a,A⟩ := B
  change r ≤ 2 at hr
  dsimp only at diff e ⊢
  interval_cases r <;> ext i <;> fin_cases i <;>
    simp [pos,Padding.triple,BlockChart.rowTrace,Fin.sum_univ_two,diff,e,Fin.castSucc,Fin.succ]
  ring

private theorem cycled (R : Region) (j : R.idx) (φ : Fin R.S.v → ℚ) :
    cycleQ (ports R j) φ = Padding.triple ((R.D j).B.rowTrace
      ((overQ (differences (R.D j).B.a))ᵀ *ᵥ restrict R φ)) :=
  rotation _ (R.charts.2.1 j).1.1 (restrict R φ) _ (masked R j φ)

private theorem link (A : Catalog) (row : A.R.b = false) (s : A.Pick) :
    A.R.linked (A.traces s) ↔
    ∃ φ, ∀ j, A.traces s j = cycleQ (ports A.R j) φ := by
  rw [Region.linked,row,ite_eq_right (by decide)]
  constructor
  · rintro ⟨φ,hφ⟩
    refine ⟨φ,fun j ↦ ?_⟩
    by_cases h : A.R.part.block j
    · have h' (i : Fin 3) : readQ (y A.R j i) φ = intVec ℚ (raw A.R j i) ⬝ᵥ φ := by
        rw [readQ,actual,Terminal.col,ite_eq_left h]
      exact (hφ j).trans (rotation _ (A.R.charts.2.1 j).1.1 φ _ h').symm
    rw [inactive A s j h]
    ext i
    fin_cases i <;> simp [cycleQ,ports,y,Terminal.col,h,Terminal.zero,nilQ]
  rintro ⟨φ,hφ⟩
  exact ⟨restrict A.R φ,fun j ↦ (hφ j).trans (cycled A.R j φ)⟩

private theorem inside (b : ℤ) (x : Fin n → ℝ) :
    x ∈ (bounds n b).Q ↔ ∀ j, |x j| ≤ (b : ℝ) := by
  have plus (i : Fin n) : (realMat (unary n) *ᵥ x) (Fin.castAdd n i) = x i := by
    simp [realMat,unary,mulVec,dotProduct,Matrix.one_apply,ite_mul]
  have neg (i : Fin n) : (realMat (unary n) *ᵥ x) (Fin.natAdd n i) = -x i := by
    simp only [realMat,unary,mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,Fin.append_right]
    simp [Matrix.one_apply,ite_mul]
  change (∀ i, (realMat (unary n) *ᵥ x) i ≤ (b : ℝ) ∧
    ∀ a : ℤ, none = some a → (a : ℝ) ≤ (realMat (unary n) *ᵥ x) i) ↔ _
  simp only [reduceCtorEq, false_implies,forall_const,and_true]
  constructor
  · intro h i
    have hx : -x i ≤ (b : ℝ) := (neg i).symm.trans_le (h _)
    exact abs_le.mpr ⟨by linarith only [hx],(plus i).symm.trans_le (h _)⟩
  intro h i
  induction i using Fin.addCases with
  | left i => rw [plus]; exact (abs_le.mp (h i)).2
  | right i => rw [neg]; linarith only [(abs_le.mp (h i)).1]

private def free (n : ℕ) : IP.Fractions n := ⟨0,fun _ ↦ 1,fun _ ↦ one_pos⟩

private def ids (A : Catalog) : A.R.B.labels.G ↪ ℕ :=
  ⟨fun x ↦ (A.R.B.labels.e.symm x).val,fun _ _ h ↦ A.R.B.labels.e.symm.injective (Fin.ext h)⟩

private def task (A : Catalog) (b : ℤ) {d : A.R.idx → Triple} (hd : ∀ j, d j ∈ W) :
    Potentials A.R.S.v (A.R.S.v+A.R.S.v) A.R.S.t where
  bounds := bounds _ b
  upperOnly _ := rfl
  y := ports A.R
  consistent := consistent A.R
  C j := move (A.C j) (ids A) (hd j)
  cost := free _

variable (A : Catalog) (b : ℤ) {d : A.R.idx → Triple} (hd : ∀ j, d j ∈ W)

private theorem compact : (task A b hd).Bounded := by
  refine (isCompact_Icc (a := fun _ : Fin A.R.S.v ↦ -(b : ℝ))
    (b := fun _ ↦ (b : ℝ))).isBounded.subset ?_
  rintro x ⟨h,_⟩
  have hx := (inside b x).mp h
  exact ⟨fun j ↦ (abs_le.mp (hx j)).1,fun j ↦ (abs_le.mp (hx j)).2⟩

private theorem packed {q : ℕ} (p : A.R.part.piece.linkGraph.PackingAtMost q) :
    ComponentPacking (linkGraph (task A b hd).bounds.A (task A b hd).y) q := by
  refine Transport.packing (S := A.R.part.piece) (d := 0)
    (M := unary A.R.S.v) (Y := ports A.R) ?_ ?_ p
  · intro i u v hu hv
    obtain ⟨k,h⟩ := unit_row i
    have e (w : Fin A.R.S.v) (hw : unary A.R.S.v i w ≠ 0) : k = w := by
      by_contra ne
      exact hw (abs_eq_zero.mp ((h w).trans (ite_eq_right ne)))
    exact (e u hu).symm.trans (e v hv)
  intro j i v a h
  exact present A.R j (i := pos (A.R.D j).B.r i) h

private theorem labels : (task A b hd).labels 1 (fun z ↦ A.tag z.2) := by
  refine ⟨0,A.R.S.t,fun j z ↦ ((A.C j).entry (z.2 j)).h,?_,?_⟩
  · intro z; simp [IP.evaluate,Catalog.tag]
  intro j
  refine ⟨{j},by simp,fun x y h ↦ ?_⟩
  have eq : x.2 j = y.2 j := Fin.ext (congrArg Prod.snd (h j (mem_singleton_self _)))
  exact congrArg (fun t : Fin (A.C j).size ↦ ((A.C j).entry t).h) eq

private theorem price (z : (task A b hd).Solution) : (task A b hd).price z = A.cost z.2 := by
  simp [Potentials.price,task,IP.evaluate,free,IP.Fractions.val,move,Catalog.cost]

private def liftable (φ : Fin A.R.S.v → ℚ) (s : A.Pick) :=
  A.tag s = A.R.B.labels.r ∧ ∃ z : Fin A.R.S.v → ℤ, (∀ v, |z v| ≤ b) ∧
    ∀ j, A.traces s j = cycleQ (ports A.R j) (φ + intVec ℚ z)

private def residual (φ : Fin A.R.S.v → ℚ) (j : A.R.idx) :=
  (A.O j).α - cycleQ (ports A.R j) φ

private theorem criterion (φ : Fin A.R.S.v → ℚ)
    (agree : ∀ j, intVec ℚ (d j) = residual A φ j) (s : A.Pick) :
    liftable A b φ s ↔ A.tag s = A.R.B.labels.r ∧
      ∃ z, (task A b hd).Feasible (z,s) := by
  refine and_congr_right fun _ ↦ exists_congr fun z ↦ ?_
  refine and_congr ?_ (forall_congr' fun j ↦ ?_)
  · rw [show (task A b hd).bounds = bounds _ b from rfl,inside]
    exact forall_congr' fun v ↦ by
      change |z v| ≤ b ↔ |(z v : ℝ)| ≤ (b : ℝ)
      norm_cast
  change A.traces s j = _ ↔ trace (ports A.R j) z = ((A.C j).entry (s j)).q + d j
  have cast (x y : Triple) : x = y ↔ intVec ℚ x = intVec ℚ y := by
    simp [funext_iff,intVec]
  rw [cast,cycle_add,cycle_int]
  have e (x : Triple) : intVec ℚ (x + d j) = intVec ℚ x + residual A φ j := by
    rw [← agree j]
    ext i; simp [intVec]
  rw [e,residual,Catalog.traces]
  constructor
  · intro h
    rw [eq_sub_iff_add_eq.mpr h]
    abel
  intro h
  rw [h]
  abel

private def keep (s : A.Pick) := if A.tag s = A.R.B.labels.r then some s else none

private theorem extract (φ : Fin A.R.S.v → ℚ)
    (agree : ∀ j, intVec ℚ (d j) = residual A φ j)
    (xs : List (task A b hd).Solution) (feas : ∀ z ∈ xs, (task A b hd).Feasible z)
    (best : ListsMaxima xs (task A b hd).Feasible (fun z ↦ -(task A b hd).price z)
      (fun z ↦ A.tag z.2)) :
    A.Range (liftable A b φ) (fun j ↦ A.reply (keep A (xs.get j).2)) := by
  refine ⟨fun j ↦ keep A (xs.get j).2,fun _ ↦ rfl,?_,?_⟩
  · intro j s h
    change keep A (xs.get j).2 = some s at h
    by_cases he : A.tag (xs.get j).2 = A.R.B.labels.r
    · unfold keep at h
      rw [ite_eq_left he] at h
      obtain rfl := Option.some.inj h
      exact (criterion A b hd φ agree _).mpr ⟨he,_,feas _ (List.get_mem ..)⟩
    unfold keep at h
    rw [ite_eq_right he] at h
    contradiction
  intro s hs
  obtain ⟨lab,z,hz⟩ := (criterion A b hd φ agree _).mp hs
  obtain ⟨x,mem,eq,le⟩ := best _ ⟨(z,s),hz,lab⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  refine ⟨i,x.2,?_,?_⟩
  · change keep A (xs.get i).2 = some x.2
    rw [hi]
    unfold keep
    rw [ite_eq_left eq]
    rfl
  have h := neg_le_neg_iff.mp (show -(task A b hd).price (z,s) ≤ -(task A b hd).price x
    from le (z,s) hz lab)
  rw [price,price] at h
  exact h

section

variable {A : Ω → Catalog} {b : Ω → ℤ} {d : ∀ i, (A i).R.idx → Triple}
  {hd : ∀ i j, d i j ∈ W}

private theorem boxCode {n : Ω → ℕ} (size : SP E (fun i ↦ .idx (n i)))
    (upper : SP E (fun i ↦ .rat (b i))) :
    SP E (fun i ↦ (bounds (n i) (b i)).systemInput) := by
  have id : SP E (fun i ↦ .integerMatrix (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ)) :=
    size.identityMatrix.congr fun i ↦ congrArg Value.mat (show _ = overQ
      (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ) by ext; simp [overQ,Matrix.one_apply])
  exact (stackProgram id (minus id)).both (((size.add size).vector fun _ r _ ↦ upper.pull r).both
    ((size.add size).vec fun D _ _ ↦ (Run.no D).both (Run.no D)))

private def diagram (R : Region) :=
  Value.vec R.S.t fun j ↦ .vec 3 fun i ↦ .integerVector (Terminal.vec (ports R j i))

private theorem diagramCode {R : Ω → Region} (h : SP E (fun i ↦ (R i).data))
    (cols : SP E (fun i ↦ Terminal.columns (R i))) : SP E (fun i ↦ diagram (R i)) := by
  refine cols.len.vec fun D r j ↦ ?_
  have block := (cols.pull r).get (i := fun i ↦ i.2) j
  have len := ((h.snd.fst.pull r).get (i := fun i ↦ i.2) j).snd.fst.len
  have test := len.eq (Run.const D 3)
  have empty := len.eq (Run.const D 1)
  refine (Run.const D 3).vec fun F l k ↦ ?_
  have idx : SP F (fun i ↦ .idx (pos ((R i.1.1).D i.1.2).B.r i.2).val) := by
    have a := k.eq (Run.const F 0)
    have b := k.eq (Run.const F 1)
    refine (a.ite ((empty.pull l).ite (Run.const F 0) (Run.const F 1))
      ((b.conj (test.pull l)).ite (Run.const F 2) (Run.const F 0))).congr ?_
    rintro ⟨⟨w,j⟩,i⟩
    have hr := ((R w).charts.2.1 j).1.1
    rcases (show ((R w).D j).B.r = 0 ∨ ((R w).D j).B.r = 1 ∨
        ((R w).D j).B.r = 2 by omega) with e|e|e <;>
      fin_cases i <;> simp [pos,e]
  exact ((block.pull l).get (i := fun i ↦ pos ((R i.1.1).D i.1.2).B.r i.2) idx).congr
    fun i ↦ by simp only [ports,Function.comp_apply,actual]

private def shifts (A : Catalog) (d : A.R.idx → Triple) :=
  Value.vec A.R.S.t fun j ↦ .integerVector (d j)

private theorem input (hd : ∀ i j, d i j ∈ W)
    (size : SP E (fun i ↦ .idx (A i).R.S.v)) (upper : SP E (fun i ↦ .rat (b i)))
    (diag : SP E (fun i ↦ diagram (A i).R)) (tab : SP E (fun i ↦ (A i).code))
    (num : SP E (fun i ↦ shifts (A i) (d i))) :
    SP E (fun i ↦ (task (A i) (b i) (hd i)).systemInput) := by
  have c : SP E (fun i ↦ .fractions (free (A i).R.S.v)) :=
    size.zeroHeights.both (size.vector fun H _ _ ↦ (Run.oneQ H).congr fun _ ↦ by simp [free])
  refine (boxCode size upper).both (Q := fun _ _ ↦ True)
    (c.both (Q := fun _ _ ↦ True) (tab.len.vec ?_))
  intro D r j
  have block := (diag.pull r).get (i := fun i ↦ i.2) j
  have row := ((tab.pull r).get (i := fun i ↦ i.2) j).snd.snd
  have delta := (num.pull r).get (i := fun i ↦ i.2) j
  have place : SP D (fun i ↦ placementInput (ports (A i.1).R i.2)) :=
    block.len.vec fun F t k ↦ portCode (E := F)
      (e := fun i ↦ ports (A i.1.1).R i.1.2 i.2) ((block.pull t).get (i := fun i ↦ i.2) k)
  refine place.both (Q := fun _ _ ↦ True) (row.len.vec ?_)
  intro F t k
  have z := (row.pull t).get (i := fun i ↦ i.2) k
  exact (z.fst.addHeights (delta.pull t)).both z.snd.snd.fst

private theorem chooseCode {s : ∀ i, (A i).Pick}
    (lab : SP E (fun i ↦ (A i).R.B.labels.input))
    (tab : SP E (fun i ↦ (A i).code))
    (pick : SP E (fun i ↦ choices (s i))) :
    SP E (fun i ↦ (A i).reply (keep (A i) (s i))) := by
  have v : SP E (fun i ↦ .labels (A i).R.B.labels.e fun j ↦ ((A i).C j).entry (s i j) |>.h) := by
    refine tab.len.vec fun _ r j ↦ ?_
    have row := ((tab.pull r).get (i := fun i ↦ i.2) j).snd.snd
    have idx := (pick.pull r).get (i := fun i ↦ i.2) j
    exact (row.get (i := fun i ↦ s i.1 i.2) idx).snd.fst
  have sum : SP E (fun i ↦ .element (A i).R.B.labels.e ((A i).tag (s i))) :=
    lab.labellingGroup.labelSum v tab.len.univ
  have test : SP E (fun i ↦ .bit (decide ((A i).tag (s i) = (A i).R.B.labels.r))) :=
    (sum.eqFin (i := fun i ↦ (A i).R.B.labels.e.symm ((A i).tag (s i)))
      (j := fun i ↦ (A i).R.B.labels.e.symm (A i).R.B.labels.r) lab.snd.snd).iff
        fun _ ↦ Equiv.apply_eq_iff_eq _
  exact (test.ite ((Run.yes E).both pick) ((Run.no E).both (Run.no E))).congr fun i ↦ by
    unfold keep
    split <;> rfl

end

private def size (A : Catalog) := A.R.S.v + (A.R.S.v+A.R.S.v) + A.R.S.t + ∑ j, (A.C j).size

private def candidates (φ : Fin A.R.S.v → ℚ) (out : Value) :=
  ∃ xs : List (task A b hd).Solution, out = .ofList (task A b hd).output xs ∧
    A.Range (liftable A b φ) (fun j ↦ A.reply (keep A (xs.get j).2))

section

variable {A : Ω → Catalog} {b : Ω → ℤ} {d : ∀ i, (A i).R.idx → Triple}
  {φ : ∀ i, Fin (A i).R.S.v → ℚ}

private theorem call {q : ℕ} (hg : 1 ≤ g)
    (order : ∀ i, (A i).R.B.labels.m ≤ g)
    (pack : ∀ i, (A i).R.part.piece.linkGraph.PackingAtMost q)
    (hd : ∀ i j, d i j ∈ W)
    (agree : ∀ i j, intVec ℚ (d i j) = residual (A i) (φ i) j)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (A i).R.data))
    (diag : Fast E (fun i ↦ diagram (A i).R)) (tab : Fast E (fun i ↦ (A i).code))
    (upper : Fast E (fun i ↦ .rat (b i))) (num : Fast E (fun i ↦ shifts (A i) (d i))) :
    Solves E (fun i ↦ (A i).Best (liftable (A i) (b i) (φ i))) := by
  have v := h.fst.snd.snd.fst
  have data := Fast.sp unit (v.pair (upper.pair (diag.pair (tab.pair num)))) fun _ z ↦
    input (A := A) (b := b) (d := d) hd z.fst.len z.snd.fst z.snd.snd.fst
      z.snd.snd.snd.fst z.snd.snd.snd.snd
  have bound : Fast E (fun i ↦ .idx (size (A i))) := by
    refine Fast.sp unit (v.pair tab) fun _ z ↦ ?_
    exact ((z.fst.len.add (z.fst.len.add z.fst.len)).add z.snd.len).add
      (z.snd.len.sumIdx (x := fun i j ↦ ((A i).C j).size) fun _ r k ↦
        ((z.snd.pull r).get (i := fun i ↦ i.2) k).snd.snd.len)
  obtain ⟨p,dt,de,run⟩ := potentialsWithTablesStrong q g 1 hg le_rfl
  have solve : Solves E (fun i ↦ candidates (A i) (b i) (hd i) (φ i)) := by
    refine (unit.pair data).call (q := p) (d := dt) (e := de) (s := fun i ↦ size (A i))
      (bound.fit.1.mono fun i ↦ Nat.le_succ _) fun i ↦ ?_
    have inst := run (task (A i) (b i) (hd i)) (compact _ _ _) (packed _ _ _ (pack i))
      (fun j ↦ options ((A i).valid j).2.1 ((A i).valid j).2.2.1 (ids (A i)) (hd i j))
    obtain ⟨c,out,exec,calls,time,bits,xs,eq,feas,maxima⟩ := inst
    have small : Fintype.card (A i).R.B.labels.G ≤ g := by
      rw [← Fintype.card_congr (A i).R.B.labels.e,Fintype.card_fin]
      exact order i
    exact ⟨c,out,exec,calls,time,bits,xs,eq,extract _ _ _ _ (agree i) xs feas
      (maxima small _ (labels _ _ _))⟩
  obtain ⟨v,hv,good⟩ := solve
  choose xs eq covers using good
  have lab := h.snd.snd.snd.fst.snd.snd.snd.snd
  refine Catalog.minimize (A := A) (ok := fun i ↦ liftable (A i) (b i) (φ i))
    (v := fun i j ↦ (A i).reply (keep (A i) ((xs i).get j).2)) unit tab ?_ covers
  refine Fast.sp unit (lab.pair (tab.pair (hv.congr eq))) fun _ z ↦ z.snd.snd.len.vec fun D r j ↦ ?_
  exact chooseCode (E := D) (A := fun i ↦ A i.1) (s := fun i ↦ ((xs i.1).get i.2).2)
    (z.fst.pull r) (z.snd.fst.pull r) (((z.snd.snd.pull r).get (i := fun i ↦ i.2) j).snd)

end

private theorem cycle_scale (p : Placement n) (r : ℚ) (φ : Fin n → ℚ) :
    cycleQ p (r • φ) = r • cycleQ p φ := by
  ext i
  fin_cases i <;> simp [cycleQ,readQ,dotProduct_smul, mul_sub]

private theorem cycle_scaled {m : ℕ} {φ : Fin n → ℚ} (h : Scaled m φ)
    (p : Placement n) : Scaled m (cycleQ p φ) := by
  obtain ⟨z,e⟩ := h
  exact ⟨trace p z,by rw [← cycle_int,e,cycle_scale]⟩

private theorem twice {m : ℕ} {φ : Fin n → ℚ} (h : Scaled m φ) : Scaled (2*m) φ := by
  obtain ⟨z,e⟩ := h
  refine ⟨z+z,?_⟩
  have f : intVec ℚ (z+z) = intVec ℚ z + intVec ℚ z := by ext; simp [intVec]
  rw [f,e,Nat.cast_mul,Nat.cast_ofNat,two_mul,add_smul]

private theorem possible (φ : Fin A.R.S.v → ℚ) {s : A.Pick} (hs : liftable A b φ s)
    (j : A.R.idx) : ∃ w ∈ W, intVec ℚ w = residual A φ j := by
  obtain ⟨_,z,_,eq⟩ := hs
  let t := (A.C j).entry (s j) |>.q
  let x := trace (ports A.R j) z
  have ht : t ∈ W := (A.C j).valid _
  have hx : x ∈ W := trace_mem _ _
  refine ⟨x-t,?_,?_⟩
  · simp only [W,Set.mem_ofPred_eq,Pi.sub_apply] at ht hx ⊢
    omega
  have e := eq j
  rw [cycle_add,cycle_int] at e
  change (A.O j).α + intVec ℚ t = cycleQ (ports A.R j) φ + intVec ℚ x at e
  have f : intVec ℚ (x-t) = intVec ℚ x - intVec ℚ t := by ext; simp [intVec]
  rw [f,residual,eq_sub_iff_add_eq.mpr e]
  abel

section

variable {A : Ω → Catalog} {φ : ∀ i, Fin (A i).R.S.v → ℚ}

private theorem vec3 {u : Ω → Fin 3 → ℚ} (a : SP E (fun i ↦ .rat (u i 0)))
    (b : SP E (fun i ↦ .rat (u i 1))) (c : SP E (fun i ↦ .rat (u i 2))) :
    SP E (fun i ↦ .rats (u i)) := by
  refine (Run.const E 3).vector fun D r j ↦ ?_
  refine ((j.eq (Run.const D 0)).ite (a.pull r)
    ((j.eq (Run.const D 1)).ite (b.pull r) (c.pull r))).congr ?_
  rintro ⟨i,k⟩
  fin_cases k <;> rfl

private theorem cycleCode {n : Ω → ℕ} {p : ∀ i, Placement (n i)}
    {v : ∀ i, Fin (n i) → ℚ}
    (a : SP E (fun i ↦ .vec 3 fun j ↦ .integerVector (Terminal.vec (p i j))))
    (x : SP E (fun i ↦ .rats (v i))) :
    SP E (fun i ↦ .rats (cycleQ (p i) (v i))) := by
  have y (k : Fin 3) : SP E (fun i ↦ .rat (readQ (p i k) (v i))) :=
    ((a.get (i := fun _ ↦ k) (Run.const E k.val)).dot x)
  exact vec3 ((y 2).subQ (y 0)) ((y 0).subQ (y 1)) ((y 1).subQ (y 2))

private theorem inW {x : Ω → Triple} (h : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .bit (decide (x i ∈ W))) := by
  have a (k : Fin 3) := h.entry (j := fun _ ↦ k) (Run.const E k.val)
  exact ((((a 0).addQ (a 1)).addQ (a 2)).eqQ (Run.zeroQ E)).iff fun i ↦ by
    simp only [W,Set.mem_ofPred_eq,← Int.cast_add,Int.cast_eq_zero]

private def fits (A : Catalog) (φ : Fin A.R.S.v → ℚ) (j : A.R.idx) :=
  ∃ w ∈ W, intVec ℚ w = residual A φ j

private def check (A : Catalog) (φ : Fin A.R.S.v → ℚ) (j : A.R.idx) (out : Value) :=
  ∃ w : Triple, out = .pair (.bit (decide (fits A φ j))) (.integerVector w) ∧
    (fits A φ j → w ∈ W ∧ intVec ℚ w = residual A φ j)

private theorem checkOne {j : ∀ i, (A i).R.idx}
    (scaled : ∀ i, Scaled (2 * factor (A i).R.B.y₀) (φ i))
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (den : Fast E (fun i ↦ .rat (factor (A i).R.B.y₀)))
    (diag : Fast E (fun i ↦ diagram (A i).R)) (tab : Fast E (fun i ↦ (A i).code))
    (v : Fast E (fun i ↦ .rats (φ i))) (k : Fast E (fun i ↦ .idx (j i).val)) :
    Solves E (fun i ↦ check (A i) (φ i) (j i)) := by
  let m := fun i ↦ 2 * factor (A i).R.B.y₀
  have divisor : Fast E (fun i ↦ .rat (m i)) :=
    Fast.sp unit den fun _ z ↦ (z.addQ z).congr fun i ↦ by simp [m,two_mul]
  have val : Fast E (fun i ↦ .rats (residual (A i) (φ i) (j i))) := by
    refine Fast.sp unit (diag.pair (tab.pair (v.pair k))) fun _ z ↦ ?_
    have a := (z.snd.fst.get (i := j) z.snd.snd.snd).fst
    have c := cycleCode (p := fun i ↦ ports (A i).R (j i))
      (z.fst.get (i := j) z.snd.snd.snd) z.snd.snd.fst
    exact a.len.vector fun _ r l ↦ ((a.pull r).entry l).subQ ((c.pull r).entry l)
  have positive' (i) : 0 < m i := Nat.mul_pos (by decide) (positive _)
  obtain ⟨w,hw,test,ok⟩ := Scaled.integer positive' (x := fun i ↦ residual (A i) (φ i) (j i))
    (fun i ↦ (twice ((A i).valid (j i)).1).sub (cycle_scaled (scaled i) _)) unit divisor val
  have good (i) (h : fits (A i) (φ i) (j i)) :
      w i ∈ W ∧ intVec ℚ (w i) = residual (A i) (φ i) (j i) := by
    obtain ⟨z,hz,eq⟩ := h
    have e := ok i ⟨_,eq⟩
    have same : w i = z := by simpa [intVec,funext_iff] using e.trans eq.symm
    exact ⟨same.symm ▸ hz,e⟩
  have bit : Fast E (fun i ↦ .bit (decide (fits (A i) (φ i) (j i)))) := by
    refine Fast.sp unit (hw.pair test) fun _ z ↦ ((inW z.fst).conj z.snd).iff ?_
    exact fun i ↦ ⟨fun h ↦ ⟨_,h⟩,good i⟩
  exact ⟨_,bit.pair hw,fun i ↦ ⟨_,rfl,good i⟩⟩

private theorem trial {q : ℕ} {b : Ω → ℤ} (hg : 1 ≤ g)
    (order : ∀ i, (A i).R.B.labels.m ≤ g)
    (pack : ∀ i, (A i).R.part.piece.linkGraph.PackingAtMost q)
    (scaled : ∀ i, Scaled (2 * factor (A i).R.B.y₀) (φ i))
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (A i).R.data))
    (diag : Fast E (fun i ↦ diagram (A i).R)) (tab : Fast E (fun i ↦ (A i).code))
    (upper : Fast E (fun i ↦ .rat (b i))) (v : Fast E (fun i ↦ .rats (φ i))) :
    Solves E (fun i ↦ (A i).Best (liftable (A i) (b i) (φ i))) := by
  have den := Fast.sp unit h.snd.snd.snd.fst.fst fun _ z ↦
    factors (v := fun i ↦ (A i).R.B.y₀) z
  have t := Fast.sp unit tab fun _ z ↦ z.len
  obtain ⟨x,hx,ok⟩ := t.tab (P := fun i ↦ check (A i) (φ i)) fun D r k ↦
    checkOne (E := D) (A := fun i ↦ A i.1) (j := fun i ↦ i.2) (φ := fun i ↦ φ i.1)
      (fun i ↦ scaled i.1) (r unit) (r den) (r diag) (r tab) (r v) k
  choose w shape good using ok
  have list := hx.congr fun i ↦ congrArg (Value.vec _) (funext (shape i))
  let P i := ∀ j, fits (A i) (φ i) j
  have test : Fast E (fun i ↦ .bit (decide (P i))) :=
    Fast.sp unit list fun _ z ↦ z.len.all (R := fun i ↦ fits (A i) (φ i)) fun _ r j ↦
      ((z.pull r).get (i := fun i ↦ i.2) j).fst
  refine Solves.branch (C := P) test ?_ ?_
  · have num : Fast E (fun i ↦ shifts (A i) (w i)) :=
      Fast.sp unit list fun _ z ↦ z.len.vec fun _ r j ↦
        ((z.pull r).get (i := fun i ↦ i.2) j).snd
    exact call (E := E.on P) (A := fun i ↦ A i.val) (φ := fun i ↦ φ i.val)
      (b := fun i ↦ b i.val) (d := fun i ↦ w i.val) hg (fun i ↦ order i.val)
      (fun i ↦ pack i.val) (fun i j ↦ (good _ j (i.2 j)).1) (fun i j ↦ (good _ j (i.2 j)).2)
      (unit.on P) (h.on P) (diag.on P) (tab.on P) (upper.on P) (num.on P)
  have no := Fast.sp unit unit fun D _ ↦ (Run.no D).both (Run.no D)
  refine ⟨_,no.on _,fun i ↦ .inl ⟨rfl,?_⟩⟩
  rintro ⟨s,hs⟩
  exact i.2 (possible _ _ _ hs)

end

namespace Tree

open Shared.Stable RationalTape
open private height height_add from GroupOptimization.Computation.RationalSize

private theorem source {f : Fin n → Pair} (ok : (take f).1 ≠ 0) :
    ∃ i, take f = f i := by
  by_cases h : ∃ i, (f i).1 ≠ 0
  · exact ⟨pick h,by rw [take,dite_eq_left h]⟩
  exact (ok (by rw [take,dite_eq_right h]; rfl)).elim

private theorem found {f : Fin n → Pair} (i : Fin n) (hi : (f i).1 ≠ 0) :
    (take f).1 ≠ 0 := by
  rw [take,dite_eq_left (show ∃ j, (f j).1 ≠ 0 from ⟨i,hi⟩)]
  exact pick_spec (show ∃ j, (f j).1 ≠ 0 from ⟨i,hi⟩)

private theorem miss {f : Fin n → Pair} (bad : (take f).1 = 0) : take f = 0 := by
  have no : ¬∃ i, (f i).1 ≠ 0 := fun ⟨i,hi⟩ ↦ found i hi bad
  rw [take,dite_eq_right no]

private def enc (x : Pair) := Value.pair (.rat x.1) (.rat x.2)

private def store (s : State n) := Value.vec n fun v ↦ enc (s v)

private theorem takeCode {n : Ω → ℕ} {f : ∀ i, Fin (n i) → Pair}
    (h : SP E (fun i ↦ .vec (n i) fun j ↦ enc (f i j))) :
    SP E (fun i ↦ enc (take (f i))) := by
  let P i j := (f i j).1 ≠ 0
  have test : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (P i j))) := by
    refine h.len.vec fun D r j ↦ ?_
    exact ((((h.pull r).get (i := fun i ↦ i.2) j).fst.eqQ (Run.zeroQ D)).neg).iff
      fun _ ↦ not_congr Int.cast_eq_zero
  refine (h.len.any (R := P) fun _ r j ↦ (test.pull r).get (i := fun i ↦ i.2) j).branchOn ?_ ?_
  · intro D r
    have z := (h.len.pull r).selectIndex (R := fun i ↦ P i.val) (fun i ↦ i.2)
      fun _ l j ↦ (test.pull (l.trans r)).get (i := fun i ↦ i.2) j
    exact ((h.pull r).get (i := fun i ↦ pick i.2) z).congr fun i ↦ by
      rw [take,dite_eq_left i.2]
  intro D r
  exact ((Run.zeroQ D).both (Run.zeroQ D)).congr fun i ↦ by
    rw [take,dite_eq_right i.2]
    simp [enc]

private theorem cast_signed (p : End n) (x : Fin n → ℤ) :
    (signed p x : ℚ) = readQ p (intVec ℚ x) := by
  cases p with
  | none => simp [signed,nilQ]
  | some a => obtain ⟨v,a⟩ := a; simp [signed,valQ,intVec]

private def adjustment (x : Triple) : Triple := ![x 1,0,-x 2]

private theorem differences_eq (p : Placement n) (φ : Fin n → ℚ) (x : Fin 3 → ℚ)
    (t : Triple) (eq : x + intVec ℚ t = cycleQ p φ) (i k : Fin 3) :
    readQ (p i) φ - readQ (p k) φ = base x i - base x k +
      ((adjustment t i - adjustment t k : ℤ) : ℚ) := by
  have h := congrFun eq 1
  have e := congrFun eq 2
  simp [cycleQ,intVec] at h e
  fin_cases i <;> fin_cases k <;> simp [base,adjustment] <;> linarith

variable (A : Catalog)

private def tree := grow A A.R.S.v

private theorem origin {s : State A.R.S.v} {v : V A} (h : (step A s v).1 ≠ 0) :
    step A s v = s v ∨ ∃ j i k, step A s v = proposal A s v j i k := by
  unfold step at *
  split
  · exact .inl rfl
  rename_i n
  rw [ite_eq_right n] at h
  obtain ⟨j,e⟩ := source h
  rw [e] at h
  obtain ⟨i,f⟩ := source h
  rw [f] at h
  obtain ⟨k,g⟩ := source h
  exact .inr ⟨j,i,k,e.trans (f.trans g)⟩

private theorem parent {s : State A.R.S.v} {v : V A} {j : A.R.idx} {i k : Fin 3}
    (h : (proposal A s v j i k).1 ≠ 0) :
    ∃ (u : V A) (a c : ℤˣ), ports A.R j i = some (v,a) ∧ ports A.R j k = some (u,c) ∧
      (s u).1 ≠ 0 := by
  cases e : ports A.R j i with
  | none => simp [proposal,e,Terminal.vec] at h
  | some x =>
    obtain ⟨w,a⟩ := x
    have eq : v = w := by
      by_contra ne
      simp [proposal,e,Terminal.vec,signedUnit,ne] at h
    subst w
    cases f : ports A.R j k with
    | none => simp [proposal,f,signed] at h
    | some z =>
      obtain ⟨u,c⟩ := z
      exact ⟨u,a,c,rfl,rfl,fun bad ↦ h (by simp [proposal,f,signed,sigma,bad])⟩

private theorem zero {l : ℕ} {v : V A} (h : (grow A l v).1 = 0) : grow A l v = 0 := by
  cases l with
  | zero =>
    rw [grow,startAt] at h ⊢
    split at h
    · exact (one_ne_zero h).elim
    rw [ite_eq_right (by assumption)]
  | succ l =>
    rw [grow,step] at h ⊢
    by_cases e : (grow A l v).1 ≠ 0
    · rw [ite_eq_left e] at h; exact (e h).elim
    rw [ite_eq_right e] at h ⊢
    exact miss h

private theorem appears (j : A.R.idx) {v : V A} {a : ℤˣ}
    (on' : A.R.part.block j) (at' : (A.R.S.Λ j).sign v = some a) :
    ∃ i, ports A.R j i = some (v,a) := by
  have mem : signedUnit v a ∈ (A.R.S.Λ j).entries := .inr ⟨v,a,at',rfl⟩
  have h := (A.R.charts.2.1 j).1.2.1
  have hr := (A.R.charts.2.1 j).1.1
  split at h
  · rw [h.1] at mem; exact mem.elim
  obtain ⟨l,hl⟩ := (show signedUnit v a ∈ Set.range (A.R.D j).B.a by rw [h.2]; exact mem)
  have ex : ∃ i, (pos (A.R.D j).B.r i).val = l.val := by
    by_cases b : (A.R.D j).B.r = 2
    · rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 by omega) with e|e|e
      · exact ⟨2,by simp [pos,b,e]⟩
      · exact ⟨0,by simp [pos,b,e]⟩
      exact ⟨1,by simp [pos,b,e]⟩
    rcases (show l.val = 0 ∨ l.val = 1 by omega) with e|e
    · exact ⟨1,by simp [pos,b,e]⟩
    exact ⟨0,by simp [pos,b,e,show (A.R.D j).B.r ≠ 0 by omega]⟩
  obtain ⟨i,hi⟩ := ex
  refine ⟨i, Terminal.injective ?_⟩
  rw [ports,Function.comp_apply,actual,Terminal.col,ite_eq_left on',raw,
    dite_eq_left (show (pos (A.R.D j).B.r i).val < (A.R.D j).B.r+1 by rw [hi]; exact l.isLt)]
  exact (congrArg (A.R.D j).B.a (Fin.ext hi)).trans hl

private theorem reached {n : ℕ} (D : Finset (Fin n × Fin n)) (o w : Fin n) (l : ℕ)
    (h : w ∈ visit D o (l+1)) : w ∈ visit D o l ∨ ∃ u ∈ visit D o l, (u,w) ∈ D := by
  simpa only [visit, Finset.mem_filter, Finset.mem_univ, true_and] using h

private theorem spans (v : V A) (hv : A.R.part.site v) : (tree A v).1 ≠ 0 := by
  let S := grounded A.R.S
  let o := Part.root S v
  have inTree (l : ℕ) (w : V A) (hw : A.R.part.site w)
      (path : w ∈ visit (Part.arcs S) o l) : (grow A l w).1 ≠ 0 := by
    induction l generalizing w with
    | zero =>
      have ew : w = o := mem_singleton.mp path
      subst w
      have er : Part.root S o = o := Part.sameRoot (S := S) (Part.root_mem (S := S) v)
      rw [grow]
      unfold startAt
      rw [ite_eq_left er]
      exact one_ne_zero
    | succ l ih =>
      rw [grow,step]
      split
      · assumption
      rename_i old
      rcases reached _ _ _ _ path with prior|⟨u,hu,e⟩
      · exact (old (ih w hw prior)).elim
      obtain ⟨j,hj,hk⟩ := (mem_filter.mp e).2
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hj
      obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp hk
      have active := (A.R.part.agree j w c hc).mpr hw
      have seen := ih u ((A.R.part.agree j u a ha).mp active) hu
      obtain ⟨i,hi⟩ := appears A j active hc
      obtain ⟨k,he⟩ := appears A j active ha
      apply found j
      apply found i
      apply found k
      simp [proposal,hi,he,Terminal.vec,signedUnit,signed,sigma,seen]
  apply inTree A.R.S.v v hv
  exact (visitAll (Numbering.fin S.v) (Part.arcs S) o v).mpr
    ((Part.path (groundedSystem A.R.sys) o v).mpr (Part.root_mem (S := S) v))

private def den := factor A.R.B.y₀

private def multiple (d : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = (d : ℚ) * x

private theorem mult_zero (d : ℕ) : multiple d 0 := ⟨0,by simp⟩

private theorem mult_base (j : A.R.idx) (i : Fin 3) : multiple (den A) (base (A.O j).α i) := by
  obtain ⟨w,e⟩ := (A.valid j).1
  fin_cases i
  · exact ⟨w 1,congrFun e 1⟩
  · exact mult_zero _
  refine ⟨-w 2,?_⟩
  have f : (w 2 : ℚ) = (den A : ℚ) * (A.O j).α 2 := congrFun e 2
  simp [base,f]

private theorem sign_abs (a : ℤˣ) : |(a : ℤ)| = 1 := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp

private theorem height_sign (a : ℤˣ) (x : ℚ) :
    height (((a : ℤ) : ℚ) * x) = height x := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp [height]

private def width := A.code.width

private theorem base_height (j : A.R.idx) (k : Fin 3) :
    height (base (A.O j).α k) ≤ width A + 1 := by
  have bound (i : Fin 3) : ratSize ((A.O j).α i) ≤ width A :=
    (Value.rats_entry (A.O j).α i).trans <| (le_max_left _ _).trans <|
      Finset.le_sup (f := fun j ↦ (A.O j).code.width) (mem_univ j)
  have h := bound 1
  have e := bound 2
  fin_cases k <;> simp [base,height,ratSize] at * <;> omega

private theorem well (l : ℕ) (v : V A) :
    |(grow A l v).1| ≤ 1 ∧ multiple (den A) (grow A l v).2 ∧
      height (grow A l v).2 ≤ l * (2 * width A + 4) + 1 := by
  induction l generalizing v with
  | zero =>
    simp only [grow,startAt]
    split <;> simp [multiple,height]
  | succ l ih =>
    by_cases e : (grow A (l+1) v).1 = 0
    · rw [zero A e]; simp [multiple,height]
    rw [grow] at e ⊢
    rcases origin A e with old|⟨j,i,k,h⟩
    · rw [old]
      rw [Nat.succ_mul]
      exact ⟨(ih v).1,(ih v).2.1,(ih v).2.2.trans (by omega)⟩
    rw [h] at e ⊢
    obtain ⟨u,a,c,ha,hc,_⟩ := parent A e
    obtain ⟨sg,⟨x,hx⟩,small⟩ := ih u
    obtain ⟨y,hy⟩ := mult_base A j i
    obtain ⟨z,hz⟩ := mult_base A j k
    simp only [proposal,ha,hc,Terminal.vec,signedUnit,ite_true,signed,valQ,
      sigma,offset,abs_mul,sign_abs,one_mul]
    refine ⟨sg,⟨(a : ℤ) * ((c : ℤ) * x + (y-z)),?_⟩,?_⟩
    · simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,hx,hy,hz]
      ring
    rw [height_sign,Nat.succ_mul]
    have e' := height_add (base (A.O j).α i) (-base (A.O j).α k)
    rw [← sub_eq_add_neg,show height (-base (A.O j).α k) =
      height (base (A.O j).α k) by simp [height]] at e'
    refine (height_add _ _).trans ?_
    rw [height_sign]
    have := base_height A j i
    have := base_height A j k
    omega

private theorem scaled : Scaled (den A) (offset (tree A)) := by
  choose x hx using fun v ↦ (well A A.R.S.v v).2.1
  exact ⟨x,funext hx⟩

private def radius : ℤ := ∑ j, ((A.O j).radius : ℤ)

private theorem nonneg : 0 ≤ radius A := by unfold radius; positivity

private theorem coord_bound (s : A.Pick) (j : A.R.idx) (i : Fin 3) :
    |((A.C j).entry (s j)).q i| ≤ radius A := by
  refine ((A.valid j).2.2.2.1 _ _).trans ?_
  exact single_le_sum (f := fun j ↦ ((A.O j).radius : ℤ)) (fun _ _ ↦ by positivity) (mem_univ j)

private theorem adjust_bound (s : A.Pick) (j : A.R.idx) (i : Fin 3) :
    |adjustment ((A.C j).entry (s j)).q i| ≤ radius A := by
  fin_cases i
  · exact coord_bound A s j 1
  · simpa [adjustment] using nonneg A
  simpa [adjustment] using coord_bound A s j 2

private def error (l : ℕ) := (l : ℤ) * (2 * radius A)

/-- For a point realizing the selected traces, the discrepancy on the tree
is an integer bounded by the length of the root path times the trace width. -/
private theorem path (s : A.Pick) (φ : V A → ℚ)
    (eq : ∀ j, A.traces s j = cycleQ (ports A.R j) φ)
    (r : ℚ) (root : ∀ v, A.R.part.site v → Part.root (grounded A.R.S) v = v → φ v = r)
    (l : ℕ) (v : V A) (site : A.R.part.site v) (seen : (grow A l v).1 ≠ 0) :
    ∃ z : ℤ, |z| ≤ error A l ∧
      φ v = (grow A l v).2 + (grow A l v).1 * r + z := by
  induction l generalizing v with
  | zero =>
    rw [grow,startAt] at seen ⊢
    split at seen
    · rename_i h
      rw [ite_eq_left h]
      exact ⟨0,by simp [error],by simp [root v site h]⟩
    exact (seen rfl).elim
  | succ l ih =>
    rw [grow] at seen ⊢
    have e : error A (l+1) = error A l + 2 * radius A := by simp [error,add_mul]
    rw [e]
    rcases origin A seen with old|⟨j,i,k,h⟩
    · rw [old] at seen ⊢
      obtain ⟨z,b,eq⟩ := ih v site seen
      exact ⟨z,b.trans (le_add_of_nonneg_right (mul_nonneg (by decide) (nonneg A))),eq⟩
    rw [h] at seen ⊢
    obtain ⟨u,a,c,ha,hc,hseen⟩ := parent A seen
    obtain ⟨on',hu⟩ := sign A.R j hc
    obtain ⟨z,b,hz⟩ := ih u ((A.R.part.agree j u c hu).mp on') hseen
    let t := ((A.C j).entry (s j)).q
    let δ := adjustment t i - adjustment t k
    have ht : |δ| ≤ 2 * radius A := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (adjust_bound A s j i) (adjust_bound A s j k))
    refine ⟨(a : ℤ) * ((c : ℤ) * z + δ),?_,?_⟩
    · rw [abs_mul,sign_abs,one_mul]
      exact (abs_add_le ..).trans (add_le_add (by simpa [abs_mul,sign_abs] using b) ht)
    have diff := differences_eq _ φ (A.O j).α t (eq j) i k
    rw [ha,hc,valQ,valQ,hz] at diff
    simp only [proposal,ha,hc,Terminal.vec,signedUnit,ite_true,signed,valQ,sigma,offset,
      Int.cast_mul,Int.cast_add,δ]
    rcases Int.units_eq_one_or a with e'|e' <;> rw [e'] at diff ⊢ <;>
      simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one] at diff ⊢ <;>
      linarith only [diff]

private def coord (A : Catalog) (r : ℚ) :=
  offset (tree A) + r • intVec ℚ (sigma (tree A))

private def c (A : Catalog) (j : A.R.idx) := trace (ports A.R j) (sigma (tree A))

private def beta (A : Catalog) := residual A (offset (tree A))

private def rootEq (A : Catalog) : Pair :=
  take fun j ↦ take fun i ↦ (c A j i,beta A j i)

private def caseRoot (A : Catalog) (k : Fin 2) : ℚ :=
  if (rootEq A).1 = 0 then 0 else ((rootEq A).2 + (k.val : ℚ)) / (rootEq A).1

private def candidate (A : Catalog) (k : Fin 2) := coord A (caseRoot A k)

private def tol (A : Catalog) := error A A.R.S.v

/-- The correction along the tree costs at most tol. A root equation has
one table entry and two tree corrections, and rounding the root residue
costs at most one more unit. These bounds give unary readings even when
the root can be freely translated. -/
private def bound (A : Catalog) := radius A + 3 * tol A + 1

private theorem treeSign (v : V A) : |sigma (tree A) v| ≤ 1 := (well A _ v).1

private theorem trace_bound {x : Fin n → ℤ} {b : ℤ} (nn : 0 ≤ b) (small : ∀ v, |x v| ≤ b)
    (p : Placement n) (i : Fin 3) : |trace p x i| ≤ 2 * b := by
  have h (e : End n) : |signed e x| ≤ b := by
    cases e with
    | none => simpa [signed] using nn
    | some z =>
      obtain ⟨v,a⟩ := z
      simpa [signed,abs_mul,sign_abs] using small v
  have le (u v : Fin 3) : |signed (p u) x - signed (p v) x| ≤ 2*b := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (h _) (h _))
  fin_cases i
  · exact le 2 0
  · exact le 0 1
  exact le 1 2

private theorem rootSource (h : (rootEq A).1 ≠ 0) :
    ∃ j i, rootEq A = (c A j i,beta A j i) := by
  unfold rootEq at *
  obtain ⟨j,e⟩ := source h
  rw [e] at h
  obtain ⟨i,f⟩ := source h
  exact ⟨j,i,e.trans f⟩

private theorem rootFree (h : (rootEq A).1 = 0) (j : A.R.idx) : c A j = 0 := by
  ext i
  by_contra bad
  have sub : (take fun k ↦ (c A j k,beta A j k)).1 ≠ 0 :=
    found (f := fun k ↦ (c A j k,beta A j k)) i bad
  exact found (f := fun u ↦ take fun k ↦ (c A u k,beta A u k)) j sub h

private theorem rootSmall (h : (rootEq A).1 ≠ 0) : |(rootEq A).1| ≤ 2 := by
  obtain ⟨j,i,e⟩ := rootSource A h
  rw [e]
  simpa only [c,mul_one] using trace_bound (by decide : (0 : ℤ) ≤ 1)
    (treeSign A) (ports A.R j) i

private theorem case_scaled (k : Fin 2) : multiple (2 * den A) (caseRoot A k) := by
  by_cases h : (rootEq A).1 = 0
  · rw [caseRoot,ite_eq_left h]; exact mult_zero _
  have small := rootSmall A h
  obtain ⟨j,i,e⟩ := rootSource A h
  have hb : Scaled (den A) (beta A j) :=
    (Scaled.sub (A.valid j).1 (cycle_scaled (scaled A) _))
  obtain ⟨w,eq⟩ := hb
  have hw : (w i : ℚ) = (den A : ℚ) * (rootEq A).2 := by rw [e]; exact congrFun eq i
  obtain ⟨t,ht⟩ : ∃ t : ℤ, t * (rootEq A).1 = 2 := by
    have lim := abs_le.mp small
    rcases (show (rootEq A).1 = -2 ∨ (rootEq A).1 = -1 ∨
      (rootEq A).1 = 1 ∨ (rootEq A).1 = 2 by omega) with he|he|he|he
    · exact ⟨-1,by rw [he]; decide⟩
    · exact ⟨-2,by rw [he]; decide⟩
    · exact ⟨2,by rw [he]; decide⟩
    exact ⟨1,by rw [he]; decide⟩
  refine ⟨t * (w i + (den A : ℤ) * k.val),?_⟩
  have H : (t : ℚ) * (rootEq A).1 = 2 := by exact_mod_cast ht
  have nz : ((rootEq A).1 : ℚ) ≠ 0 := by exact_mod_cast h
  simp only [caseRoot,ite_eq_right h,Int.cast_mul,Int.cast_add,Int.cast_natCast,hw,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [← H]
  field_simp

private theorem candidate_scaled (k : Fin 2) :
    Scaled (2 * factor A.R.B.y₀) (candidate A k) := by
  apply (twice (scaled A)).add
  obtain ⟨t,e⟩ := case_scaled A k
  refine ⟨t • sigma (tree A),?_⟩
  ext v
  simp [intVec,e,den,mul_assoc]

private theorem on_tree (s : A.Pick) (φ : V A → ℚ)
    (eq : ∀ j, A.traces s j = cycleQ (ports A.R j) φ) :
    ∃ (r : ℚ) (z : V A → ℤ), (∀ v, |z v| ≤ tol A) ∧
      ∀ j, A.traces s j = cycleQ (ports A.R j) (coord A r + intVec ℚ z) := by
  let r := ((finSuccEquiv _ A.R.slot).map φ).getD 0
  have root (v : V A) (hv : A.R.part.site v) (e : Part.root (grounded A.R.S) v = v) :
      φ v = r := by
    change some (Part.root (grounded A.R.S) v) = finSuccEquiv _ A.R.slot at hv
    unfold r
    rw [← hv,e]
    rfl
  have aux (v : V A) : ∃ z : ℤ, |z| ≤ tol A ∧
      (A.R.part.site v → φ v = coord A r v + z) := by
    by_cases h : A.R.part.site v
    · obtain ⟨z,small,e⟩ := path A s φ eq r root _ v h (spans A v h)
      refine ⟨z,small,fun _ ↦ ?_⟩
      simpa [coord,tree,sigma,offset,intVec,mul_comm] using e
    exact ⟨0,by rw [abs_zero]; unfold tol error; have := nonneg A; positivity,fun p ↦ (h p).elim⟩
  choose z small same using aux
  refine ⟨r,z,small,fun j ↦ ?_⟩
  rw [eq j,cycled,cycled]
  have e : restrict A.R φ = restrict A.R (coord A r + intVec ℚ z) := by
    ext v
    simp only [restrict]
    split
    · exact same _ (by assumption)
    rfl
  rw [e]

private theorem parity {c : ℤ} (nz : c ≠ 0) (small : |c| ≤ 2) (x : ℤ) :
    ∃ (k : Fin 2) (o : ℤ), x = k.val + c * o ∧ |o| ≤ |x| + 1 := by
  have hc := abs_le.mp small
  have half : |x / 2| ≤ |x| + 1 := by
    have lo := neg_le_abs x
    have hi := le_abs_self x
    rw [abs_le]
    omega
  rcases (show c = -2 ∨ c = -1 ∨ c = 1 ∨ c = 2 by omega) with rfl|rfl|rfl|rfl
  · by_cases he : x % 2 = 0
    · exact ⟨0,-(x/2),by simp [half]; omega⟩
    exact ⟨1,-(x/2),by simp [half]; omega⟩
  · exact ⟨0,-x,by simp⟩
  · exact ⟨0,x,by simp⟩
  by_cases he : x % 2 = 0
  · exact ⟨0,x/2,by simp [half]; omega⟩
  exact ⟨1,x/2,by simp [half]; omega⟩

private theorem coordinate (r : ℚ) (j : A.R.idx) :
    cycleQ (ports A.R j) (coord A r) =
      cycleQ (ports A.R j) (offset (tree A)) + r • intVec ℚ (c A j) := by
  rw [coord,cycle_add,cycle_scale,cycle_int]; rfl

private theorem normalized (s : A.Pick) (r : ℚ) (z : V A → ℤ) (small : ∀ v, |z v| ≤ tol A)
    (eq : ∀ j, A.traces s j = cycleQ (ports A.R j) (coord A r + intVec ℚ z)) :
    ∃ (k : Fin 2) (o : ℤ), |o| ≤ radius A + 2 * tol A + 1 ∧
      ∀ j, cycleQ (ports A.R j) (coord A r) =
        cycleQ (ports A.R j) (coord A (caseRoot A k + o)) := by
  have nn : 0 ≤ tol A := by unfold tol error; have := nonneg A; positivity
  by_cases h : (rootEq A).1 = 0
  · refine ⟨0,0,by rw [abs_zero]; have := nonneg A; positivity,fun j ↦ ?_⟩
    rw [coordinate,coordinate,rootFree A h]
    simp
  obtain ⟨j,i,e⟩ := rootSource A h
  let t := ((A.C j).entry (s j)).q
  let y := trace (ports A.R j) z
  have b : |t i - y i| ≤ radius A + 2 * tol A :=
    (abs_sub ..).trans (add_le_add (coord_bound A s j i) (trace_bound nn small _ _))
  obtain ⟨k,o,eo,bo⟩ := parity h (rootSmall A h) (t i - y i)
  refine ⟨k,o,bo.trans (by omega),fun l ↦ ?_⟩
  have he := eq j
  rw [cycle_add,coordinate,cycle_int] at he
  have f := congrFun he i
  have ee : (t i : ℚ) - y i = k.val + ((rootEq A).1 : ℚ) * o := by exact_mod_cast eo
  have nz : ((rootEq A).1 : ℚ) ≠ 0 := by exact_mod_cast h
  have er : r = caseRoot A k + o := by
    rw [caseRoot,ite_eq_right h,← sub_eq_iff_eq_add,eq_div_iff nz]
    rw [e] at ee ⊢
    simp only [Catalog.traces,Pi.add_apply,Pi.smul_apply,smul_eq_mul,intVec,beta,residual,
      Pi.sub_apply,t,y] at f ee ⊢
    linarith only [f,ee]
  rw [er]

private theorem covers (row : A.R.b = false) (s : A.Pick) (ok : A.validPick s) :
    ∃ k, liftable A (bound A) (candidate A k) s := by
  obtain ⟨φ,hφ⟩ := (link A row s).mp ok.1
  obtain ⟨r,z,small,eq⟩ := on_tree A s φ hφ
  obtain ⟨k,o,bo,he⟩ := normalized A s r z small eq
  refine ⟨k,ok.2,o • sigma (tree A) + z,fun v ↦ ?_,fun j ↦ ?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have a := abs_add_le (o * sigma (tree A) v) (z v)
    rw [abs_mul] at a
    have b := mul_le_mul_of_nonneg_left (treeSign A v) (abs_nonneg o)
    rw [mul_one] at b
    unfold bound
    have := small v
    omega
  rw [eq j,cycle_add,he,← cycle_add]
  congr 1
  ext v
  simp [candidate,coord,intVec]
  ring

private theorem store_bound (l : ℕ) (le : l ≤ A.R.S.v) :
    (store (grow A l)).width ≤ 2 * (A.R.S.v * (2 * width A + 4) + 1) + 3 := by
  refine Finset.sup_le fun v _ ↦ max_le ?_ ?_
  · change ratSize (((grow A l v).1 : ℤ) : ℚ) ≤ _
    have h := (well A l v).1
    have small : ratSize (((grow A l v).1 : ℤ) : ℚ) ≤ 3 := by
      have lo := (abs_le.mp h).1
      have hi := (abs_le.mp h).2
      rcases (show (grow A l v).1 = -1 ∨ (grow A l v).1 = 0 ∨
        (grow A l v).1 = 1 by omega) with e|e|e <;> rw [e] <;> decide
    exact small.trans (by omega)
  change ratSize (grow A l v).2 ≤ _
  have h := (well A l v).2.2.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2 * width A + 4) le) 1)
  unfold height at h
  unfold ratSize
  omega

section

variable {A : Ω → Catalog} {s : ∀ i, State (A i).R.S.v}
  {v : ∀ i, V (A i)} {j : ∀ i, (A i).R.idx} {a k : Ω → Fin 3}

private theorem fields {n : Ω → ℕ} {x : ∀ i, State (n i)}
    (h : SP E (fun i ↦ store (x i))) :
    SP E (fun i ↦ .integerVector (sigma (x i))) ∧ SP E (fun i ↦ .rats (offset (x i))) :=
  ⟨h.len.vector fun _ r j ↦ ((h.pull r).get (i := fun i ↦ i.2) j).fst,
   h.len.vector fun _ r j ↦ ((h.pull r).get (i := fun i ↦ i.2) j).snd⟩

private theorem baseCode {x : Ω → Fin 3 → ℚ} (h : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rats (base (x i))) :=
  vec3 (h.entry (j := fun _ ↦ 1) (Run.const E 1)) (Run.zeroQ E)
    (h.entry (j := fun _ ↦ 2) (Run.const E 2)).negQ

private theorem proposalCode (h : SP E (fun i ↦ store (s i)))
    (diag : SP E (fun i ↦ diagram (A i).R)) (tab : SP E (fun i ↦ (A i).code))
    (u : SP E (fun i ↦ .idx (v i).val)) (idx : SP E (fun i ↦ .idx (j i).val))
    (left : SP E (fun i ↦ .idx (a i).val)) (right : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ enc (proposal (A i) (s i) (v i) (j i) (a i) (k i))) := by
  obtain ⟨σ,x⟩ := fields h
  have p := diag.get (i := j) idx
  have sign := (p.get (i := a) left).entry (j := v) u
  have row := p.get (i := k) right
  have b := baseCode (tab.get (i := j) idx).fst
  have y := (row.dot x).addQ ((b.entry left).subQ (b.entry right))
  refine (sign.mulQ (row.dot σ)).both (sign.mulQ y) |>.congr fun i ↦ ?_
  simp only [proposal,enc,Int.cast_mul,cast_signed,readQ]
  rfl

private theorem stepCode (h : SP E (fun i ↦ store (s i)))
    (diag : SP E (fun i ↦ diagram (A i).R)) (tab : SP E (fun i ↦ (A i).code)) :
    SP E (fun i ↦ store (step (A i) (s i))) := by
  refine h.len.vec fun D r v ↦ ?_
  have old := (h.pull r).get (i := fun i ↦ i.2) v
  have test := (old.fst.eqQ (Run.zeroQ D)).neg.iff
    (B := fun i ↦ (s i.1 i.2).1 ≠ 0) fun _ ↦ not_congr Int.cast_eq_zero
  have new : SP D (fun i ↦ enc (take fun j ↦ take fun a ↦
      take (proposal (A i.1) (s i.1) i.2 j a))) := by
    refine takeCode ((tab.len.pull r).vec fun F l j ↦ ?_)
    refine takeCode ((Run.const F 3).vec fun H t a ↦ ?_)
    refine takeCode ((Run.const H 3).vec fun K m k ↦ ?_)
    have g := m.trans (t.trans (l.trans r))
    exact proposalCode (E := K) (A := fun i ↦ A i.1.1.1.1) (s := fun i ↦ s i.1.1.1.1)
      (v := fun i ↦ i.1.1.1.2) (j := fun i ↦ i.1.1.2) (a := fun i ↦ i.1.2) (k := fun i ↦ i.2)
      (h.pull g) (diag.pull g) (tab.pull g) (v.pull (m.trans (t.trans l)))
      (j.pull (m.trans t)) (a.pull m) k
  exact (test.ite old new).congr fun i ↦ by unfold step; split <;> rfl

private theorem initial (data : SP E (fun i ↦ (A i).R.data)) :
    SP E (fun i ↦ store (startAt (A i))) := by
  have v := data.fst.snd.snd.snd
  have mask : SP E (fun i ↦ (grounded (A i).R.S).terminalMask) := by
    refine v.len.vec fun _ r j ↦ ?_
    have row := ((v.pull r).get (i := fun i ↦ i.2) j).snd.snd
    exact row.len.vec fun _ t k ↦ ((row.pull t).get (i := fun i ↦ i.2) k).fst
  have count := data.fst.snd.snd.fst.len
  refine count.vec fun D r j ↦ ?_
  have key := Part.rootCode (E := D) (S := fun i ↦ grounded (A i.1).R.S) (s := fun i ↦ i.2)
    (fun i ↦ groundedSystem (A i.1).R.sys) (count.pull r) (mask.pull r) j
  have test := key.eq j
  exact ((test.ite (Run.oneQ D) (Run.zeroQ D)).both (Run.zeroQ D)).congr fun i ↦ by
    unfold startAt
    split
    · rename_i e
      rw [ite_eq_left (Fin.ext e)]
      simp [enc]
    rename_i e
    rw [ite_eq_right (mt Fin.ext_iff.mp e)]
    simp [enc]

private theorem treeCode (data : SP E (fun i ↦ (A i).R.data))
    (diag : SP E (fun i ↦ diagram (A i).R)) (tab : SP E (fun i ↦ (A i).code)) :
    SP E (fun i ↦ store (tree (A i))) := by
  refine tab.share fun D r list hw ↦ ?_
  let count := fun i ↦ (A i).R.S.v
  have n : SP D (fun i ↦ .idx (count i)) := data.fst.snd.snd.fst.len.pull r
  have storage : Storage D count (fun i l ↦ store (grow (A i) l)) (fun _ _ _ ↦ True) := by
    constructor
    · have t := n.idx_time
      refine (((t.mul (.const 3)).add t).add (.const 1)).pull Sigma.fst |>.mono fun i ↦ ?_
      simp [store,enc,Value.words,count]
    have w := ((Small.const 2).mul ((n.idx_time.of_time.mul
      (((Small.const 2).mul hw).add (.const 4))).add (.const 1))).add (.const 3)
    exact ((w.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦
      store_bound (A i.1) _ i.2.isLt.le
  refine n.fold (initial (A := A) (data.pull r)) storage ?_
  intro F t _ old
  exact stepCode (E := F) (A := fun i ↦ A i.1) (s := fun i ↦ grow (A i.1) i.2.val)
    old (diag.pull (t.trans r)) (list.pull t)

private theorem rootCode (st : SP E (fun i ↦ store (tree (A i))))
    (diag : SP E (fun i ↦ diagram (A i).R)) (tab : SP E (fun i ↦ (A i).code)) :
    SP E (fun i ↦ enc (rootEq (A i))) := by
  obtain ⟨σ,x⟩ := fields st
  refine takeCode (tab.len.vec fun D r j ↦ ?_)
  have p := (diag.pull r).get (i := fun i ↦ i.2) j
  have y := ((tab.pull r).get (i := fun i ↦ i.2) j).fst
  let f := fun i : Steps (fun i ↦ (A i).R.S.t) ↦ ports (A i.1).R i.2
  have a := cycleCode (E := D) (p := f) (v := fun i ↦ offset (tree (A i.1))) p (x.pull r)
  have b := cycleCode (E := D) (p := f)
    (v := fun i ↦ intVec ℚ (sigma (tree (A i.1)))) p (σ.pull r)
  have signs : SP D (fun i ↦ .integerVector (c (A i.1) i.2)) :=
    b.congr fun i ↦ congrArg Value.rats (cycle_int _ _)
  refine takeCode ((Run.const D 3).vec fun _ t k ↦ ?_)
  exact ((signs.pull t).entry k).both (((y.pull t).entry k).subQ ((a.pull t).entry k))

private theorem candidateCode {k : Ω → Fin 2}
    (st : SP E (fun i ↦ store (tree (A i))))
    (eq : SP E (fun i ↦ enc (rootEq (A i)))) (idx : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rats (candidate (A i) (k i))) := by
  have test := (eq.fst.eqQ (Run.zeroQ E)).iff (B := fun i ↦ (rootEq (A i)).1 = 0)
    fun _ ↦ Int.cast_eq_zero
  have value : SP E (fun i ↦ .rat (caseRoot (A i) (k i))) := by
    refine test.branchOn ?_ ?_
    · intro D r
      exact (Run.zeroQ D).congr fun i ↦ by rw [caseRoot,ite_eq_left i.2]
    intro D r
    exact (((eq.snd.addQ (scalar idx)).pull r).divQ (eq.fst.pull r)
      (fun i ↦ mt Int.cast_eq_zero.mp i.2)).congr fun i ↦ by rw [caseRoot,ite_eq_right i.2]
  obtain ⟨σ,x⟩ := fields st
  exact st.len.vector fun _ r v ↦ ((x.pull r).entry v).addQ
    ((value.pull r).mulQ ((σ.pull r).entry v))

private theorem boundCode (data : SP E (fun i ↦ (A i).R.data))
    (tab : SP E (fun i ↦ (A i).code)) : SP E (fun i ↦ .rat (bound (A i))) := by
  have n := scalar data.fst.snd.snd.fst.len
  have b : SP E (fun i ↦ .rat (radius (A i))) := by
    refine (tab.len.sumQ (x := fun i j ↦ ((A i).O j).radius) ?_).congr fun i ↦ ?_
    · intro D r j
      exact scalar ((tab.pull r).get (i := fun i ↦ i.2) j).snd.fst
    simp [radius]
  have t := n.mulQ (b.addQ b)
  exact ((b.addQ ((t.addQ t).addQ t)).addQ (Run.oneQ E)).congr fun _ ↦ by
    simp [bound,tol,error]
    ring

end
end Tree

private theorem complete (row : A.R.b = false) {v : Fin 2 → Value}
    (h : ∀ k, A.Best (liftable A (Tree.bound A) (Tree.candidate A k)) (v k)) :
    A.Covers v := by
  let P := fun k ↦ liftable A (Tree.bound A) (Tree.candidate A k)
  have aux (k) : ∃ x : Option A.Pick, v k = A.reply x ∧
      (∀ s, x = some s → P k s) ∧
      ∀ s, P k s → ∃ t, x = some t ∧ A.cost t ≤ A.cost s := by
    rcases h k with ⟨eq,no⟩|⟨t,eq,good,best⟩
    · exact ⟨none,eq,by simp,fun s hs ↦ (no ⟨s,hs⟩).elim⟩
    exact ⟨some t,eq,fun s e ↦ Option.some.inj e ▸ good,fun s hs ↦ ⟨t,rfl,best s hs⟩⟩
  choose f eq ok le using aux
  refine ⟨f,eq,?_,?_⟩
  · intro k s e
    obtain ⟨lab,z,_,same⟩ := ok k s e
    exact ⟨(link A row s).mpr ⟨_,same⟩,lab⟩
  intro s hs
  obtain ⟨k,hk⟩ := Tree.covers A row s hs
  exact ⟨k,le k s hk⟩

private theorem solve {q : ℕ} {A : Ω → Catalog} (hg : 1 ≤ g) (row : ∀ i, (A i).R.b = false)
    (order : ∀ i, (A i).R.B.labels.m ≤ g)
    (pack : ∀ i, (A i).R.part.piece.linkGraph.PackingAtMost q)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (h : Fast E (fun i ↦ (A i).R.data))
    (cols : Fast E (fun i ↦ Terminal.columns (A i).R)) (tab : Fast E (fun i ↦ (A i).code)) :
    Solves E (fun i ↦ (A i).Result) := by
  have diag := Fast.sp unit (h.pair cols) fun _ z ↦
    diagramCode (R := fun i ↦ (A i).R) z.fst z.snd
  have st := Fast.sp unit (h.pair (diag.pair tab)) fun _ z ↦
    Tree.treeCode (A := A) z.fst z.snd.fst z.snd.snd
  have root := Fast.sp unit (st.pair (diag.pair tab)) fun _ z ↦
    Tree.rootCode (A := A) z.fst z.snd.fst z.snd.snd
  have upper := Fast.sp unit (h.pair tab) fun _ z ↦ Tree.boundCode (A := A) z.fst z.snd
  have count := Fast.sp unit unit fun D _ ↦ Run.const D 2
  obtain ⟨v,hv,ok⟩ := count.tab (P := fun i k ↦
    (A i).Best (liftable (A i) (Tree.bound (A i)) (Tree.candidate (A i) k))) fun D r k ↦
      trial (E := D) (A := fun i ↦ A i.1) (b := fun i ↦ Tree.bound (A i.1))
        (φ := fun i ↦ Tree.candidate (A i.1) i.2)
        hg (fun i ↦ order i.1) (fun i ↦ pack i.1) (fun i ↦ Tree.candidate_scaled _ _)
        (r unit) (r h) (r diag) (r tab) (r upper)
        (Fast.sp (r unit) ((r st).pair ((r root).pair k)) fun F z ↦
          Tree.candidateCode (E := F) (A := fun i ↦ A i.1) (k := fun i ↦ i.2)
            z.fst z.snd.fst z.snd.snd)
  exact Catalog.select (A := A) (v := v) unit tab hv (fun i ↦ complete (A i) (row i) (ok i))

end Potential

/-- The two coupling rules of Theorem 11.3(ii) use the same local menus.
Theorem 16.2 enforces balances and Theorem 16.1 enforces differences. -/
private theorem combine {q : ℕ} (hg : 1 ≤ g) : Region.Combine g q := by
  intro Ω E A order pack unit h active tab
  let C i := (A i).R.b = true
  have cols := Fast.sp unit (h.pair active) fun _ z ↦
    Terminal.columnsCode (R := fun i ↦ (A i).R) z.fst z.snd
  have test : Fast E (fun i ↦ .bit (decide (C i))) :=
    h.snd.snd.fst.congr fun i ↦ by simp [C]
  refine Solves.branch (C := C) test ?_ ?_
  · exact Demand.solve (A := fun i ↦ A i.val) (E := E.on C) (q := q) (g := g)
      (fun i ↦ i.2) (fun i ↦ order i.1) (fun i ↦ pack i.1)
      (unit.on C) (h.on C) (cols.on C) (tab.on C)
  exact Potential.solve (A := fun i ↦ A i.val) (E := E.on fun i ↦ ¬ C i) (q := q) hg
    (fun i ↦ Bool.eq_false_iff.mpr i.2) (fun i ↦ order i.1) (fun i ↦ pack i.1)
    (unit.on _) (h.on _) (cols.on _) (tab.on _)

end boxOptimizationOnWholeSpace_aux_tables

/-- Theorem 18.2 (Box optimization on the whole space of a system). For bounded
group order and bounded packing per link component, solve the labelled box problem
on a translate of the row space or kernel in deterministic strongly polynomial time.
Lists have arbitrary size and independence is not required. -/
theorem boxOptimizationOnWholeSpace (g q : ℕ) (hg : 1 ≤ g) :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n) (useKernel : Bool) (B : Box n),
      S.System → ComponentPacking S.linkGraph q → B.labels.m ≤ g →
      StrongRun program d e (n + S.m + S.v + S.t) (wholeSpaceInput S useKernel B)
        (Returns (B.Correct (S.space useKernel))) := by
  apply boxOptimizationOnWholeSpace_aux_parts.Part.Table.Request.compile
  apply boxOptimizationOnWholeSpace_aux_reduction.localized hg
  apply boxOptimizationOnWholeSpace_aux_tables.Plan.reduce
  exact boxOptimizationOnWholeSpace_aux_tables.combine hg

end GroupOptimization.DeltaModularIP.StableBox
end
