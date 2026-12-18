import GroupOptimization.RAM.LiteralLift
import GroupOptimization.Verifier.Lists
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

/-!
# Theorem 9.1. Optimization over flows
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open GroupSFM.Machine
open Ports ResiduePatterns Polyhedra IP Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k m κ : ℕ}
  {P : TableGraph G n e k} {T : Survivor P m κ} {B : Branch G n e k}
  {X : TableAssignment G e k}

/-! ### Capping the residual problem -/

omit [Fintype G] in
theorem optimizationOverFlows_aux_chosen (h : Labelled P (.inl 0) 0 X) :
    ∃ Y, Chosen P Y := by
  let D := (Icc P.lo P.hi) ×ˢ (univ : Finset (∀ j, Fin (P.table j).size))
  let read := fun w : (Fin e → ℤ) × (∀ j, Fin (P.table j).size) ↦
    (⟨w.1, fun j ↦ ((P.table j).row (w.2 j)).q, fun j ↦ ((P.table j).row (w.2 j)).h,
      fun j ↦ ((P.table j).row (w.2 j)).c⟩ : TableAssignment G e k)
  let S := (D.image read).filter (Labelled P (.inl 0) 0)
  have mem (Y : TableAssignment G e k) (hy : Labelled P (.inl 0) 0 Y) : Y ∈ S := by
    choose r hr using hy.1.2.2.2
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(Y.x,r),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hy.1.2.1,hy.1.2.2.1⟩,mem_univ _⟩,?_⟩,hy⟩
    simp [read, hr]
  obtain ⟨Y,hy,lo⟩ := exists_min_image S P.cost ⟨X,mem X h⟩
  obtain ⟨Z,hz,hmin⟩ := exists_min_image (S.filter fun A ↦ P.cost A = P.cost Y)
    zeroLabels ⟨Y,mem_filter.mpr ⟨hy,rfl⟩⟩
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact ⟨Z,(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2,fun A ha hl ↦
    ⟨he.trans_le (lo A (mem A ⟨ha,hl⟩)),fun eq ↦
      hmin A (mem_filter.mpr ⟨mem A ⟨ha,hl⟩,eq.symm.trans he⟩)⟩⟩

def optimizationOverFlows_aux_keep (P : TableGraph G n e k) (m : ℕ) (j : Fin k) :=
  univ.filter fun i : Fin (P.table j).size ↦ ∀ a, (((P.table j).row i).q a).natAbs ≤ m-1

def optimizationOverFlows_aux_trim (h : Residual P m) : TableGraph G n e k := by
  let keep := optimizationOverFlows_aux_keep P m
  have pos (j) : 0 < (keep j).card := by
    obtain ⟨i,hi⟩ := (h.2.2.2.2.2.2.2.2.1 j).1
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [hi]⟩⟩
  let ix := fun j ↦ (keep j).orderEmbOfFin rfl
  let rows (j : Fin k) : Table G :=
    ⟨_,fun i ↦ (P.table j).row (ix j i),pos j,fun i ↦ (P.table j).valid _,
      fun _ _ eq ↦ (ix j).injective ((P.table j).distinct eq)⟩
  exact
    { P with
      hi := cappedUpper P.hi m
      table := rows
      prices := fun j ↦ ⟨(P.prices j).num ∘ ix j, (P.prices j).den ∘ ix j,
        fun i ↦ (P.prices j).pos _⟩
      displayed := fun j i ↦ P.displayed j (ix j i) }

theorem optimizationOverFlows_aux_cap (h : Residual P m) :
    let Q := optimizationOverFlows_aux_trim h
    Capped Q m ∧ SameResidualData P Q ∧ Q.hi = cappedUpper P.hi m ∧
      ∀ j, TraceRestriction (P.table j) (Q.table j) m := by
  intro Q
  let keep := optimizationOverFlows_aux_keep P m
  let ix := fun j ↦ (keep j).orderEmbOfFin rfl
  have res (j) : TraceRestriction (P.table j) (Q.table j) m := by
    intro q g c
    constructor
    · rintro ⟨i,hi⟩
      change (P.table j).row (ix j i) = _ at hi
      have hk := (mem_filter.mp (show ix j i ∈ keep j from orderEmbOfFin_mem _ _ _)).2
      rw [hi] at hk
      exact ⟨⟨_,hi⟩,hk⟩
    · rintro ⟨⟨i,hi⟩,hb⟩
      have hi' : i ∈ keep j := mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact hb⟩
      obtain ⟨t,ht⟩ := (show i ∈ Set.range (ix j) from by
        simp only [ix,range_orderEmbOfFin,SetLike.mem_coe]; exact hi')
      exact ⟨t,show (P.table j).row (ix j t) = _ from ht.symm ▸ hi⟩
  have same : SameResidualData P Q := ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨⟨P,h,same,rfl,res⟩,same,rfl,res⟩

variable {Q' : TableGraph G n e k}

theorem optimizationOverFlows_aux_survives (h : Residual P m) (s : SameResidualData P Q')
    (u : Q'.hi = cappedUpper P.hi m) (r : ∀ j, TraceRestriction (P.table j) (Q'.table j) m)
    (hx : Chosen P X) : Chosen Q' X := by
  obtain ⟨hd,hc,hl,ht,hg⟩ := s
  choose U split using fun j ↦ (h.2.2.1.2 j) (h.2.2.2.2.2.2.2.2.1 j).1 (hx.1.2.2.2 j)
  have sp (j) : Split (P.table j) ⟨0,0,0⟩ ⟨X.q j,X.h j,X.c j⟩ (U j) :=
    ⟨(h.2.2.2.2.2.2.2.2.1 j).1,hx.1.2.2.2 j,split j⟩
  obtain ⟨_,_,_,ha,hq⟩ := cyclesOfChosenOptimum P X h hx U sp
  refine ⟨⟨?_,hl.symm ▸ hx.1.2.1,?_,fun j ↦ (r j _ _ _).mpr ⟨hx.1.2.2.2 j,hq j⟩⟩,?_,?_⟩
  · simpa only [Linked, FlowBalance,hd,ht] using hx.1.1
  · rw [u]
    exact fun i ↦ le_min (hx.1.2.2.1 i) (ha i)
  · simpa only [totalLabel,hd,hg] using hx.2.1
  · intro Y hy htgt
    have hY : ResidualFlow P Y := by
      refine ⟨?_,hl ▸ hy.2.1,?_,fun j ↦ ((r j _ _ _).mp (hy.2.2.2 j)).1⟩
      · simpa only [Linked, FlowBalance,hd,ht] using hy.1
      · exact hy.2.2.1.trans (by rw [u]; exact fun _ ↦ min_le_left _ _)
    have htgt' : totalLabel P Y = P.target := by simpa only [totalLabel,hd,hg] using htgt
    simpa only [TableGraph.cost,hc] using hx.2.2 Y hY htgt'

/-! ### Estimates and the inputs to the cost test -/

theorem optimizationOverFlows_aux_estimate (hp : Capped P m) (hx : Chosen P X) :
    ∃ z, Estimate P m z ∧ P.cost X ≤ z ∧ z ≤ 2 * P.cost X := by
  obtain ⟨R,hr,⟨hd,hc,hl,ht,hg⟩,hu,rr⟩ := hp
  have hz (j) : (R.table j).offers (X.q j) (X.h j) (X.c j) :=
    ((rr j _ _ _).mp (hx.1.2.2.2 j)).1
  have flow : ResidualFlow R X := by
    refine ⟨?_,hl ▸ hx.1.2.1,?_,hz⟩
    · simpa only [Linked,FlowBalance,hd,ht] using hx.1.1
    · exact hx.1.2.2.1.trans (by rw [hu]; exact fun _ ↦ min_le_left _ _)
  obtain ⟨_,_,_,_,hlo,_,_,hprice,htab,hpos,_⟩ := hr
  have pos : 0 < P.cost X := by
    simpa only [TableGraph.cost,hc] using
      hpos X flow (by simpa only [totalLabel,hd,hg] using hx.2.1)
  have lower : 0 ≤ X.x := hlo ▸ flow.2.1
  have upper (i) : (X.x i : ℚ) ≤ m := by
    have ha := hx.1.2.2.1 i
    rw [hu] at ha
    have hb : X.x i ≤ ((m-1 : ℕ) : ℤ) := ha.trans (min_le_right _ _)
    exact_mod_cast (show X.x i ≤ (m : ℤ) by omega)
  have nn (j) : 0 ≤ X.c j := by
    obtain ⟨t,he⟩ := hz j
    simpa only [he] using (htab j).2 t
  let a (i) := (X.x i : ℚ) * P.price.val i
  have ap (i) : 0 < P.price.val i := hc.symm ▸ hprice i
  have an (i) : 0 ≤ a i := mul_nonneg (by exact_mod_cast lower i) (ap i).le
  have sum : P.cost X = ∑ i, a i + ∑ j, X.c j := by
    simp [TableGraph.cost,IP.evaluate,a,zsmul_eq_mul]
  let E := univ.filter fun i ↦ 0 < X.x i
  let S := insert 0 (E.image P.price.val ∪ univ.image X.c)
  obtain ⟨c,hm,hmax⟩ := exists_max_image S id ⟨0,mem_insert_self ..⟩
  change ∀ x ∈ S, x ≤ c at hmax
  have cn := hmax 0 (mem_insert_self ..)
  have ca (i) (hi : 0 < X.x i) : P.price.val i ∈ S :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  have cb (j) : X.c j ∈ S :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  have hupper : P.cost X ≤ ((1+m*e+k : ℕ) : ℚ) * c := by
    have ha (i) (_ : i ∈ univ) : a i ≤ (m : ℚ) * c := by
      by_cases hi : 0 < X.x i
      · exact mul_le_mul (upper i) (hmax _ (ca i hi)) (ap i).le (Nat.cast_nonneg _)
      have he := (lower i).antisymm (not_lt.mp hi)
      simp only [a,← he,Pi.zero_apply,Int.cast_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) cn
    rw [sum]
    apply (add_le_add (sum_le_sum ha) (sum_le_sum fun j (_ : j ∈ univ) ↦ hmax _ (cb j))).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith
  have cp : 0 < c := lt_of_le_of_ne cn fun h ↦ by rw [← h,mul_zero] at hupper; exact pos.not_ge hupper
  have hc' : ((∃ i, P.price.val i = c) ∨ (∃ j i, ((P.table j).row i).c = c)) ∧
      c ≤ P.cost X := by
    rw [sum]
    rcases mem_insert.mp hm with he|hm
    · exact (cp.ne he.symm).elim
    rcases mem_union.mp hm with he|he
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hi' : 1 ≤ (X.x i : ℚ) := by
        have h := (mem_filter.mp hi).2
        exact_mod_cast (show (1 : ℤ) ≤ X.x i by omega)
      have le : P.price.val i ≤ a i := le_mul_of_one_le_left (ap i).le hi'
      exact ⟨.inl ⟨i,rfl⟩,le.trans ((single_le_sum (fun j _ ↦ an j) (mem_univ i)).trans
        (le_add_of_nonneg_right (sum_nonneg fun j _ ↦ nn j)))⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp he
      obtain ⟨t,he⟩ := hx.1.2.2.2 j
      exact ⟨.inr ⟨j,t,by rw [he]⟩,(single_le_sum (fun j _ ↦ nn j) (mem_univ j)).trans
        (le_add_of_nonneg_left (sum_nonneg fun i _ ↦ an i))⟩
  let l := Nat.clog 2 (1+m*e+k)
  have ex : ∃ i : ℕ, P.cost X ≤ 2^i * c := by
    have le : (((1+m*e+k : ℕ) : ℚ)) ≤ (2 : ℚ)^l := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (1+m*e+k)
    exact ⟨l,hupper.trans (mul_le_mul_of_nonneg_right le cn)⟩
  have bd : Nat.find ex ≤ l := by
    apply Nat.find_min'
    exact hupper.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (1+m*e+k)) cn)
  refine ⟨_,⟨c,cp,hc'.1,_,bd,rfl⟩,Nat.find_spec ex,?_⟩
  cases h : Nat.find ex with
  | zero => rw [pow_zero,one_mul]; linarith [hc'.2]
  | succ i =>
    have hi := lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    rw [pow_succ]
    linarith

omit [Fintype G] in
theorem optimizationOverFlows_aux_testGraph (P : TableGraph G n e k) (a : ℚ) :
    ∃ I H f, ∃ (D : NetworkOpt.PricedGraph G n f), Reserved P a I H ∧ TestGraph P a I D := by
  let I := univ.filter fun j ↦ corrections P a (Iio j) ≠ corrections P a (Iic j)
  let Y := corrections P a univ
  let H : AddSubgroup G :=
    { carrier := {g | ∀ x, x ∈ Y ↔ x + g ∈ Y}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {g h} hg hh x ↦ by rw [← add_assoc]; exact (hg x).trans (hh _)
      neg_mem' := fun {g} hg x ↦ by simpa using (hg (x + -g)).symm }
  let L := ((univ.filter fun i ↦ 0 < P.hi i).val.map (testArc P.toPricedGraph) +
    (Iᶜ).val.bind (eligibleTransfers P a)).toList
  let D : NetworkOpt.PricedGraph G n L.length :=
    { D := {tail := fun i ↦ (L.get i).tail, head := fun i ↦ (L.get i).head,
            gain := fun i ↦ (L.get i).label}
      price := ⟨fun i ↦ (L.get i).cost.num, fun i ↦ (L.get i).cost.den, fun _ ↦ Rat.den_pos _⟩ }
  refine ⟨I,H,L.length,D,⟨fun j ↦ by simp [I],fun _ ↦ Iff.rfl⟩,?_⟩
  have eq : testArc D = L.get := by
    funext i
    simp [testArc,D,Fractions.val,Rat.num_div_den]
  unfold TestGraph
  rw [eq,Fin.univ_val_map,List.ofFn_get]
  exact Multiset.coe_toList _

/-! ### The partition and the number of simultaneous choices -/

abbrev optimizationOverFlows_aux_cells (T : Survivor P m κ) (B : Branch G n e k) :=
  {S : Finset (Fin n) // Cell T B S}

def optimizationOverFlows_aux_signature (T : Survivor P m κ) (B : Branch G n e k)
    (x : Fin n) (i : Fin B.pairs.length × Bool) :=
  decide (x ∈ balls T.D.D T.dist (B.pairs.get i.1) i.2)

theorem optimizationOverFlows_aux_signature_eq {x y : Fin n} :
    optimizationOverFlows_aux_signature T B x = optimizationOverFlows_aux_signature T B y ↔
      ∀ p ∈ B.pairs, ∀ b, x ∈ balls T.D.D T.dist p b ↔ y ∈ balls T.D.D T.dist p b := by
  simp only [funext_iff,optimizationOverFlows_aux_signature,decide_eq_decide,Prod.forall]
  constructor
  · intro h p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact h i
  · exact fun h i ↦ h _ (List.get_mem _ _)

def optimizationOverFlows_aux_cell (T : Survivor P m κ) (B : Branch G n e k) (u : Fin n) :
    optimizationOverFlows_aux_cells T B :=
  ⟨univ.filter fun x ↦ optimizationOverFlows_aux_signature T B x =
      optimizationOverFlows_aux_signature T B u,
    u,by simp, fun x ↦ by simp only [mem_filter,mem_univ,true_and,
      optimizationOverFlows_aux_signature_eq]⟩

theorem optimizationOverFlows_aux_member (S : optimizationOverFlows_aux_cells T B) (x : Fin n) :
    x ∈ S.val ↔ S = optimizationOverFlows_aux_cell T B x := by
  constructor
  · intro hx
    obtain ⟨u,_,hu⟩ := S.property
    have ex := optimizationOverFlows_aux_signature_eq.mpr ((hu x).mp hx)
    apply Subtype.ext
    ext y
    rw [hu,← optimizationOverFlows_aux_signature_eq,← ex]
    simp [optimizationOverFlows_aux_cell]
  · rintro rfl
    simp [optimizationOverFlows_aux_cell]

theorem optimizationOverFlows_aux_count (hb : CellBranch T B) :
    Fintype.card (optimizationOverFlows_aux_cells T B) ≤ 2 ^ (2 * Ξ₄ m (Θ m κ)) := by
  let v (S : optimizationOverFlows_aux_cells T B) := S.property.choose
  have hv (S) : S = optimizationOverFlows_aux_cell T B (v S) :=
    (optimizationOverFlows_aux_member _ _).mp S.property.choose_spec.1
  have inj : Function.Injective (fun S ↦ optimizationOverFlows_aux_signature T B (v S)) := by
    intro S U eq
    exact (hv S).trans ((show optimizationOverFlows_aux_cell T B (v S) =
      optimizationOverFlows_aux_cell T B (v U) by
        apply Subtype.ext
        simp only [optimizationOverFlows_aux_cell,eq]).trans (hv U).symm)
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by rw [mul_comm]; gcongr; exact hb.2.1.1))

/-! ### Combining independent cells -/

open LocalFlows

omit [Fintype G] [AddCommGroup G] in
theorem optimizationOverFlows_aux_cost_unique {C : Table G} {q : Triple} {g : G} {a b : ℚ}
    (ha : C.offers q g a) (hb : C.offers q g b) : a = b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have eq := C.distinct (show ((C.row i).q,(C.row i).h) = ((C.row j).q,(C.row j).h) by
    rw [hi,hj])
  subst j
  exact (Entry.mk.inj (hi.symm.trans hj)).2.2

theorem optimizationOverFlows_aux_zero (T : Survivor P m κ) :
    P.lo = 0 ∧ ∀ j, (P.table j).offers 0 0 0 := by
  obtain ⟨R,h,hs,_,hr⟩ := T.test.1
  exact ⟨hs.2.2.1.trans h.2.2.2.2.1,fun j ↦
    (hr j _ _ _).mpr ⟨(h.2.2.2.2.2.2.2.2.1 j).1,by simp⟩⟩

variable {A : optimizationOverFlows_aux_cells T B → TableAssignment G e k}

def optimizationOverFlows_aux_join (B : Branch G n e k) {T : Survivor P m κ}
    (A : optimizationOverFlows_aux_cells T B → TableAssignment G e k) :=
  decode (encode B.fixed + ∑ S, encode (A S))

theorem optimizationOverFlows_aux_arc
    (ha : ∀ S, LocalChoice P B S.val (A S)) (i : Fin e) :
    (optimizationOverFlows_aux_join B A).x i =
      B.fixed.x i + (A (optimizationOverFlows_aux_cell T B (P.D.tail i))).x i := by
  change arc i (encode B.fixed + ∑ S, encode (A S)) = _
  rw [map_add,map_sum,sum_eq_single_of_mem (optimizationOverFlows_aux_cell T B (P.D.tail i))
    (mem_univ _)]
  · rfl
  · intro S _ hs
    exact show (A S).x i = 0 from by_contra fun hn ↦
      hs ((optimizationOverFlows_aux_member S _).mp (((ha S).2.2.1 i hn).2.1))

theorem optimizationOverFlows_aux_entry
    (ha : ∀ S, LocalChoice P B S.val (A S)) (j : Fin k) :
    entry j (encode (optimizationOverFlows_aux_join B A)) =
      entry j (encode B.fixed) + entry j (encode (A (optimizationOverFlows_aux_cell T B (B.owner j)))) := by
  change entry j (encode B.fixed + ∑ S, encode (A S)) = _
  rw [map_add,map_sum,sum_eq_single_of_mem (optimizationOverFlows_aux_cell T B (B.owner j))
    (mem_univ _)]
  intro S _ hs
  obtain ⟨ho,hm,_⟩ := (ha S).2.2.2.1 j
  have eq : ((A S).q j,(A S).h j) = (0,0) := by_contra fun hn ↦
    hs ((optimizationOverFlows_aux_member S _).mp (hm hn).2)
  obtain ⟨hq,hh⟩ := Prod.mk.inj eq
  rw [hq,hh] at ho
  have hc := optimizationOverFlows_aux_cost_unique ho ((optimizationOverFlows_aux_zero T).2 j)
  exact show ((A S).q j,(A S).h j,(A S).c j) = (0,0,0) by rw [hq,hh,hc]

omit [Fintype G] in
theorem optimizationOverFlows_aux_vanish {S : Finset (Fin n)} (h : LocalChoice P B S X)
    {v : Fin n} (hv : v ∉ S) : net P (encode X) v = 0 := by
  have zero (f : Fin e → Fin n) (hf : ∀ i, X.x i ≠ 0 → f i ∈ S) :
      contribution f X.x v = 0 := by
    apply sum_eq_zero
    intro i _
    split
    next he => exact by_contra fun hn ↦ hv (he ▸ hf i hn)
    next => rfl
  change (P.D.outflow X.x + ∑ j, contribution (P.terminals j) (X.q j)) v = 0
  rw [Pi.add_apply,ArcEndpoints.outflow,Pi.sub_apply,zero _ (fun i hi ↦ (h.2.2.1 i hi).2.1),
    zero _ (fun i hi ↦ (h.2.2.1 i hi).2.2),sub_zero,zero_add]
  simp only [Finset.sum_apply]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro i _
  split
  next he => exact (h.2.2.2.1 j).2.2 i (he.symm ▸ hv)
  next => rfl

theorem optimizationOverFlows_aux_feasible (hb : CellBranch T B)
    (ha : ∀ S, LocalChoice P B S.val (A S)) :
    ResidualFlow P (optimizationOverFlows_aux_join B A) := by
  obtain ⟨hlo,hzero⟩ := optimizationOverFlows_aux_zero T
  obtain ⟨bl,bu,bt,ba,bj⟩ := hb.1
  have bound (i) : 0 ≤ (optimizationOverFlows_aux_join B A).x i ∧
      (optimizationOverFlows_aux_join B A).x i ≤ P.hi i := by
    rw [optimizationOverFlows_aux_arc ha i]
    let S := optimizationOverFlows_aux_cell T B (P.D.tail i)
    by_cases hi : i ∈ B.arcs
    · have hz : (A S).x i = 0 := by_contra fun hn ↦ ((ha S).2.2.1 i hn).1 hi
      rw [hz,add_zero]
      exact ⟨bl i,bu i⟩
    · rw [(ba i hi).1,zero_add]
      exact ⟨(ha S).1 i,(ha S).2.1 i⟩
  refine ⟨⟨rfl,?_⟩,?_,fun i ↦ (bound i).2,fun j ↦ ?_⟩
  · change net P (encode B.fixed + ∑ S, encode (A S)) = 0
    ext v
    let S := optimizationOverFlows_aux_cell T B v
    rw [map_add,map_sum,Pi.add_apply]
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem S (mem_univ _)]
    · have he : net P (encode (A S)) v = -net P (encode B.fixed) v :=
        (ha S).2.2.2.2 v ((optimizationOverFlows_aux_member S v).mpr rfl)
      rw [he,add_neg_cancel]
      rfl
    · exact fun U _ hu ↦ optimizationOverFlows_aux_vanish (ha U)
        (fun h ↦ hu ((optimizationOverFlows_aux_member U _).mp h))
  · rw [hlo]
    exact fun i ↦ (bound i).1
  · let S := optimizationOverFlows_aux_cell T B (B.owner j)
    let offer := fun t : Triple × G × ℚ ↦ (P.table j).offers t.1 t.2.1 t.2.2
    change offer (entry j (encode (optimizationOverFlows_aux_join B A)))
    rw [optimizationOverFlows_aux_entry ha j]
    obtain ⟨ho,hm,_⟩ := (ha S).2.2.2.1 j
    by_cases hj : j ∈ B.tables
    · have he : ((A S).q j,(A S).h j) = (0,0) := by_contra fun hn ↦ (hm hn).1 hj
      obtain ⟨hq,hh⟩ := Prod.mk.inj he
      rw [hq,hh] at ho
      have hc := optimizationOverFlows_aux_cost_unique ho (hzero j)
      have he' : entry j (encode (A S)) = 0 := by simp [entry,encode,hq,hh,hc]
      rw [he',add_zero]
      exact bt j
    · obtain ⟨hq,hh,_⟩ := bj j hj
      have ho' := bt j
      rw [hq,hh] at ho'
      have hc := optimizationOverFlows_aux_cost_unique ho' (hzero j)
      have he : entry j (encode B.fixed) = 0 := by simp [entry,encode,hq,hh,hc]
      rw [he,zero_add]
      exact ho

theorem optimizationOverFlows_aux_reconstruct (hb : CellBranch T B)
    (hx : Chosen P X) (hp : Preserved T B X) :
    let F := fun S : optimizationOverFlows_aux_cells T B ↦ inCell P B S.val X
    encode X = encode B.fixed + ∑ S, encode (F S) := by
  intro F
  have ha (S) : LocalChoice P B S.val (F S) := (hp.1.2.2 S.val S.property).1
  obtain ⟨_,_,bt,ba,bj⟩ := hb.1
  have hz := (optimizationOverFlows_aux_zero T).2
  apply Prod.ext
  · funext i
    change X.x i = (optimizationOverFlows_aux_join B F).x i
    rw [optimizationOverFlows_aux_arc ha i]
    by_cases hi : i ∈ B.arcs
    · simp [F,inCell,hi,hp.1.1 i hi]
    · obtain ⟨he,U,hu,ht,hh⟩ := ba i hi
      let S : optimizationOverFlows_aux_cells T B := ⟨U,hu⟩
      rw [← (optimizationOverFlows_aux_member S _).mp ht,he,zero_add]
      simp [F,inCell,S,hi,ht,hh]
  · funext j
    change (X.q j, X.h j, X.c j) = entry j (encode (optimizationOverFlows_aux_join B F))
    rw [optimizationOverFlows_aux_entry ha j]
    by_cases hj : j ∈ B.tables
    · obtain ⟨hq,hh⟩ := hp.1.2.1 j hj
      have ho := hx.1.2.2.2 j
      rw [hq,hh] at ho
      have hc := optimizationOverFlows_aux_cost_unique ho (bt j)
      simp [entry,encode,F,inCell,hj,hq,hh,hc]
    · obtain ⟨hq,hh,_⟩ := bj j hj
      have ho := bt j
      rw [hq,hh] at ho
      have hc := optimizationOverFlows_aux_cost_unique ho (hz j)
      have hmem := (optimizationOverFlows_aux_member
        (optimizationOverFlows_aux_cell T B (B.owner j)) (B.owner j)).mpr rfl
      simp [entry,encode,F,inCell,hj,hq,hh,hc,hmem]

theorem optimizationOverFlows_aux_match (hb : CellBranch T B)
    (hx : Chosen P X) (hp : Preserved T B X)
    (ha : ∀ S, LocalChoice P B S.val (A S))
    (hg : ∀ S, totalLabel P (A S) = totalLabel P (inCell P B S.val X))
    (hc : ∀ S, P.cost (A S) ≤ P.cost (inCell P B S.val X)) :
    Labelled P (.inl 0) 0 (optimizationOverFlows_aux_join B A) ∧
      P.cost (optimizationOverFlows_aux_join B A) ≤ P.cost X := by
  refine ⟨⟨optimizationOverFlows_aux_feasible hb ha,?_⟩,?_⟩
  · rw [← hx.2.1]
    change label P (encode B.fixed + ∑ S, encode (A S)) = label P (encode X)
    rw [optimizationOverFlows_aux_reconstruct hb hx hp,map_add,map_add,map_sum,map_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun S _ ↦ hg S)
  · change price P (encode B.fixed + ∑ S, encode (A S)) ≤ price P (encode X)
    rw [optimizationOverFlows_aux_reconstruct hb hx hp,map_add,map_add,map_sum,map_sum]
    exact add_le_add le_rfl (sum_le_sum fun S _ ↦ hc S)

/-! ### Interpreting the two kinds of request in Claim 9.D

The tag dispatches a request to the ordinary solver or the supplied
inductive solver. The cost already charged for request and reply movement
covers the two projections up to a constant factor. -/

def optimizationOverFlows_aux_dispatch (ordinary sub : ICode) : ICode :=
  .branch (.rational (.prim .fst)) (.comp (.rational (.prim .snd)) sub)
    (.comp (.rational (.prim .snd)) ordinary)

def optimizationOverFlows_aux_cost (a b : Cost) :=
  a.time ≤ 8 * b.time ∧ a.bits ≤ b.bits

local notation "WithinCost" => optimizationOverFlows_aux_cost

theorem optimizationOverFlows_aux_joinCost {a b c d : Cost} (h : WithinCost a b)
    (k : WithinCost c d) : WithinCost (a.join c) (b.join d) :=
  ⟨by simp only [Cost.join]; have := h.1; have := k.1; omega,max_le_max h.2 k.2⟩

theorem optimizationOverFlows_aux_manyCost {a b : Fin n → Cost}
    (h : ∀ i, WithinCost (a i) (b i)) : WithinCost (.many a) (.many b) := by
  constructor
  · simp only [Cost.many,mul_add,mul_sum]
    exact add_le_add (sum_le_sum fun i _ ↦ (h i).1) (by omega)
  · simp only [Cost.many]
    exact sup_mono_fun fun i _ ↦ (h i).2

def optimizationOverFlows_aux_interprets (p : ICode) (r : RunSpec) :=
  ∀ x post, r x post → ∃ a b y, IExec p x a y ∧ WithinCost a b ∧ post b y

local notation "Implements" => optimizationOverFlows_aux_interprets

section
variable {p q r : ICode} {u v w : RunSpec}

theorem optimizationOverFlows_aux_pairRun (h : Implements p u) (k : Implements q v) :
    Implements (.pair p q) (.pair u v) := by
  intro x post hp
  obtain ⟨a,b,y,ha,hab,h'⟩ := h _ _ hp
  obtain ⟨c,d,z,hc,hcd,hz⟩ := k _ _ h'
  have he := optimizationOverFlows_aux_joinCost hab hcd
  exact ⟨_,_,_,.pair ha hc,⟨by simp only [Cost.pair]; have := he.1; omega,
    max_le_max he.2 le_rfl⟩,hz⟩

theorem optimizationOverFlows_aux_compRun (h : Implements p u) (k : Implements q v) :
    Implements (.comp p q) (.comp u v) := by
  intro x post hp
  obtain ⟨a,b,y,ha,hab,h'⟩ := h _ _ hp
  obtain ⟨c,d,z,hc,hcd,hz⟩ := k _ _ h'
  exact ⟨_,_,_,.comp ha hc,optimizationOverFlows_aux_joinCost hab hcd,hz⟩

theorem optimizationOverFlows_aux_branchRun (h : Implements p u) (k : Implements q v)
    (l : Implements r w) : Implements (.branch p q r) (.branch u v w) := by
  intro x post hp
  unfold RunSpec.branch at hp
  obtain ⟨a,b,y,ha,hab,h'⟩ := h _ _ hp
  split at h'
  · obtain ⟨c,d,z,hc,hcd,hz⟩ := k _ _ h'
    exact ⟨_,_,_,.branchT ha hc,optimizationOverFlows_aux_joinCost hab hcd,hz⟩
  · obtain ⟨c,d,z,hc,hcd,hz⟩ := l _ _ h'
    exact ⟨_,_,_,.branchF ha hc,optimizationOverFlows_aux_joinCost hab hcd,hz⟩
  · contradiction

theorem optimizationOverFlows_aux_tableRun (h : Implements p u) (k : Implements q v) :
    Implements (.tab p q) (.tab u v) := by
  intro x post hp
  unfold RunSpec.tab at hp
  obtain ⟨a,b,y,ha,hab,h'⟩ := h _ _ hp
  split at h'
  · next =>
      have aux (l) (f : (Fin l → Cost) → (Fin l → Value) → Prop) (hf : tabRuns v x l f) :
          ∃ (c d : Fin l → Cost) (z : Fin l → Value), (∀ i : Fin l, IExec q (.pair x (.idx i.val)) (c i) (z i)) ∧
            (∀ i, WithinCost (c i) (d i)) ∧ f d z := by
        induction l with
        | zero => exact ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,hf⟩
        | succ l ih =>
          rw [tabRuns] at hf
          obtain ⟨c,d,z,hc,hcd,hf'⟩ := ih _ hf
          obtain ⟨s,t,w,hs,hst,hw⟩ := k _ _ hf'
          refine ⟨Fin.snoc (α := fun _ ↦ Cost) c s,_,_,?_,?_,hw⟩
          · intro i
            induction i using Fin.lastCases with
            | last => simpa using hs
            | cast i => simpa using hc i
          · intro i
            induction i using Fin.lastCases with
            | last => simpa using hst
            | cast i => simpa using hcd i
      obtain ⟨c,d,z,hc,hcd,hz⟩ := aux _ _ h'
      exact ⟨_,_,_,.tab ha hc,optimizationOverFlows_aux_joinCost hab
        (optimizationOverFlows_aux_manyCost hcd),hz⟩
  · contradiction

theorem optimizationOverFlows_aux_loopRun (h : Implements p u) (k : Implements q v)
    (l : Implements r w) : Implements (.loop p q r) (.loop u v w) := by
  intro x post hp
  unfold RunSpec.loop at hp
  obtain ⟨a,b,y,ha,hab,h'⟩ := h _ _ hp
  split at h'
  · next =>
      obtain ⟨a',b',y,ha',hab',h'⟩ := k _ _ h'
      have aux (j) (f : (Fin j → Cost) → Value → Prop) (hf : loopRuns w x y j f) :
          ∃ (c d : Fin j → Cost) (z : ℕ → Value), z 0 = y ∧
            (∀ i : Fin j, IExec r (.pair x (.pair (.idx i.val) (z i.val))) (c i) (z (i.val+1))) ∧
            (∀ i, WithinCost (c i) (d i)) ∧ f d (z j) := by
        induction j with
        | zero => exact ⟨Fin.elim0,Fin.elim0,fun _ ↦ y,rfl,fun i ↦ i.elim0,fun i ↦ i.elim0,hf⟩
        | succ j ih =>
          rw [loopRuns] at hf
          obtain ⟨c,d,z,hz,hc,hcd,hf'⟩ := ih _ hf
          obtain ⟨s,t,z',hs,hst,hw⟩ := l _ _ hf'
          refine ⟨Fin.snoc (α := fun _ ↦ Cost) c s, Fin.snoc (α := fun _ ↦ Cost) d t,
            fun i ↦ if i = j+1 then z' else z i,by simp [hz],?_,?_,by simpa using hw⟩
          · intro i
            induction i using Fin.lastCases with
            | last => simpa using hs
            | cast i => simpa [show i.val ≠ j + 1 by omega,show i.val ≠ j by omega] using hc i
          · intro i
            induction i using Fin.lastCases with
            | last => simpa using hst
            | cast i => simpa using hcd i
      obtain ⟨c,d,z,h0,hc,hcd,hz⟩ := aux _ _ h'
      rw [← h0] at ha'
      exact ⟨_,_,_,.loop ha ha' hc,optimizationOverFlows_aux_joinCost hab
        (optimizationOverFlows_aux_joinCost hab' (optimizationOverFlows_aux_manyCost hcd)),hz⟩
  · contradiction

end

def optimizationOverFlows_aux_rational (s : ICode) : Code → ICode
  | .prim p => .rational (.prim p)
  | .ask => s
  | .pair p q => .pair (optimizationOverFlows_aux_rational s p) (optimizationOverFlows_aux_rational s q)
  | .comp p q => .comp (optimizationOverFlows_aux_rational s p) (optimizationOverFlows_aux_rational s q)
  | .branch p q r => .branch (optimizationOverFlows_aux_rational s p)
      (optimizationOverFlows_aux_rational s q) (optimizationOverFlows_aux_rational s r)
  | .loop p q r => .loop (optimizationOverFlows_aux_rational s p)
      (optimizationOverFlows_aux_rational s q) (optimizationOverFlows_aux_rational s r)
  | .tab p q => .tab (optimizationOverFlows_aux_rational s p) (optimizationOverFlows_aux_rational s q)

def optimizationOverFlows_aux_inline (s : ICode) : ICode → ICode
  | .rational p => optimizationOverFlows_aux_rational s p
  | .divide => .divide
  | .pair p q => .pair (optimizationOverFlows_aux_inline s p) (optimizationOverFlows_aux_inline s q)
  | .comp p q => .comp (optimizationOverFlows_aux_inline s p) (optimizationOverFlows_aux_inline s q)
  | .branch p q r => .branch (optimizationOverFlows_aux_inline s p)
      (optimizationOverFlows_aux_inline s q) (optimizationOverFlows_aux_inline s r)
  | .loop p q r => .loop (optimizationOverFlows_aux_inline s p)
      (optimizationOverFlows_aux_inline s q) (optimizationOverFlows_aux_inline s r)
  | .tab p q => .tab (optimizationOverFlows_aux_inline s p) (optimizationOverFlows_aux_inline s q)

theorem optimizationOverFlows_aux_compile (s : ICode) {call : Value → Cost → Value → Prop}
    (hc : ∀ x a y, call x a y → ∃ t, IExec s x t y ∧ WithinCost t a) (p : ICode) :
    Implements (optimizationOverFlows_aux_inline s p) (IWithRequests call p) := by
  have rat (q : Code) : Implements (optimizationOverFlows_aux_rational s q) (WithRequests call q) := by
    induction q with
    | prim op =>
      rintro x f ⟨a,y,he,hf⟩
      exact ⟨a,a,y,.rational he,⟨by omega,le_rfl⟩,hf⟩
    | ask =>
      rintro x f ⟨⟨a,y,he⟩,hf⟩
      obtain ⟨t,ht,hw⟩ := hc x a y he
      exact ⟨t,a,y,ht,hw,hf a y he⟩
    | pair _ _ h k => exact optimizationOverFlows_aux_pairRun h k
    | comp _ _ h k => exact optimizationOverFlows_aux_compRun h k
    | branch _ _ _ h k l => exact optimizationOverFlows_aux_branchRun h k l
    | tab _ _ h k => exact optimizationOverFlows_aux_tableRun h k
    | loop _ _ _ h k l => exact optimizationOverFlows_aux_loopRun h k l
  induction p with
  | rational q => exact rat q
  | divide =>
    rintro x f ⟨a,y,he,hf⟩
    exact ⟨a,a,y,he,⟨by omega,le_rfl⟩,hf⟩
  | pair _ _ h k => exact optimizationOverFlows_aux_pairRun h k
  | comp _ _ h k => exact optimizationOverFlows_aux_compRun h k
  | branch _ _ _ h k l => exact optimizationOverFlows_aux_branchRun h k l
  | tab _ _ h k => exact optimizationOverFlows_aux_tableRun h k
  | loop _ _ _ h k l => exact optimizationOverFlows_aux_loopRun h k l

theorem optimizationOverFlows_aux_dispatchRun (ordinary sub : ICode) (tag : Bool)
    (C N : ℕ) (g : Fin (Fintype.card G) ≃ G) (x : Value) (a : Cost) (y : Value)
    (h : chargedCall (if tag then sub else ordinary) (optimizationRequest g tag C N) x a y) :
    ∃ t, IExec (optimizationOverFlows_aux_dispatch ordinary sub) x t y ∧ WithinCost t a := by
  obtain ⟨z,t,⟨rfl,_⟩,ht,_,rfl⟩ := h
  let x := Value.pair (.bit tag) z
  have hb : IExec (.rational (.prim .fst)) x (.step x (.bit tag)) (.bit tag) :=
    .rational (.prim rfl)
  have hv : IExec (.rational (.prim .snd)) x (.step x z) z := .rational (.prim rfl)
  refine ⟨.join (.step x (.bit tag)) (.join (.step x z) t),?_,?_,?_⟩
  · cases tag
    · exact .branchF hb (.comp hv ht)
    · exact .branchT hb (.comp hv ht)
  · simp only [Cost.join,Cost.step,Cost.answer,x,Value.words]
    nlinarith [Nat.zero_le z.words,Nat.zero_le y.words]
  · simp only [Cost.join,Cost.step,Cost.answer,x,Value.width]; omega

theorem optimizationOverFlows_aux_cellRun {S : Finset (Fin n)} {q ordinary sub : ICode}
    {C d b coeff : ℕ} {g : Fin (Fintype.card G) ≃ G} {accept : Value → Prop}
    (h : CellOptimizations q ordinary sub C d b coeff g T B S accept)
    (u : Fin (Fintype.card T.L) ≃ T.L) :
    Runs (optimizationOverFlows_aux_inline (optimizationOverFlows_aux_dispatch ordinary sub) q)
      d b P.dimensions (packingInput m κ (cellInput g T B S u)) accept (8*coeff) := by
  have applyCall {call : Value → Cost → Value → Prop} {limit : ℕ}
      (he : CountedRuns q call limit d b P.dimensions
        (packingInput m κ (cellInput g T B S u)) accept coeff)
      (hc : ∀ x a y, call x a y → ∃ t,
        IExec (optimizationOverFlows_aux_dispatch ordinary sub) x t y ∧ WithinCost t a) :
      Runs (optimizationOverFlows_aux_inline (optimizationOverFlows_aux_dispatch ordinary sub) q)
        d b P.dimensions (packingInput m κ (cellInput g T B S u)) accept (8*coeff) := by
    obtain ⟨t,a,y,ht,⟨rt,rb⟩,_,ha,hw,ok⟩ := optimizationOverFlows_aux_compile _ hc q _ _ he
    exact ⟨_,_,ht,(Seed.Integral.noCalls ht).1,
      rt.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ha),
      rb.trans (hw.trans (Nat.mul_le_mul_right _ (by omega))),ok⟩
  rcases h u with hr|hr
  · exact applyCall hr (optimizationOverFlows_aux_dispatchRun ordinary sub false _ _ g)
  · exact applyCall hr (optimizationOverFlows_aux_dispatchRun ordinary sub true _ _ u)

/-! ### The list of candidates

A trial records the successful test, a branch from the partition list and one
entry of each of the returned local lists. Feasibility includes the final
check of the target. The auxiliary fraction representations, graph numbering
and ordering of the local lists are immaterial for the minimum. A list can
be supplied by the inlined caller or certified by its specification when
its requests are batched across cells. -/

def optimizationOverFlows_aux_trial (test part cell : ICode) (m κ : ℕ)
    (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k) (Y : TableAssignment G e k) :=
  Labelled P (.inl 0) 0 Y ∧
  ∃ T : Survivor P m κ,
    (∃ t, IExec test (packingInput m κ (estimateInput g P T.zHat T.reserved T.H T.D)) t
      (withResult (.pair (subgroupInput g T.L) (.fractions T.y)))) ∧
    ∃ branches : List (Branch G n e k),
      (∃ t, IExec part (packingInput m κ (T.input g)) t
        (.ofList (fun B ↦ B.input g) branches)) ∧
      ∃ B ∈ branches, CellBranch T B ∧
        ∃ xs : optimizationOverFlows_aux_cells T B → List (TableAssignment G e k),
          (∀ S, (xs S).length ≤ Fintype.card G ∧
            ((∃ (u : Fin (Fintype.card T.L) ≃ T.L) (t : Cost),
              IExec cell (packingInput m κ (cellInput g T B S.val u)) t
                (.ofList (fun A ↦ .pair (flowOutput g A)
                  (.pair (.groupIndex g (totalLabel P A)) (.rat (P.cost A)))) (xs S))) ∨
             CellAnswer g T B S.val (.ofList (fun A ↦ .pair (flowOutput g A)
               (.pair (.groupIndex g (totalLabel P A)) (.rat (P.cost A)))) (xs S)))) ∧
          ∃ A, (∀ S, A S ∈ xs S) ∧ Y = optimizationOverFlows_aux_join B A

/-! ### The grid of estimates (9.1)

Each arc and each retained row has a block of displayed fractions.
The leading bit marks precisely the positive prices. -/

def optimizationOverFlows_aux_doubled (c : Fractions e) (i : Fin e) (l : ℕ) : Fractions 1 :=
  ⟨fun _ ↦ 2^l * c.num i,fun _ ↦ c.den i,fun _ ↦ c.pos i⟩

def optimizationOverFlows_aux_scales (c : Fractions e) (N : ℕ) : Value :=
  .vec e fun i ↦ .pair (.bit (decide (0 < c.val i)))
    (.vec (Nat.clog 2 N + 1) fun j ↦ .fractions (optimizationOverFlows_aux_doubled c i j.val))

def optimizationOverFlows_aux_grid (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k) :=
  let N := 1 + Fintype.card G * e + k
  Value.pair (P.input g) (.pair (optimizationOverFlows_aux_scales P.price N)
    (.vec k fun j ↦ optimizationOverFlows_aux_scales (P.prices j) N))

theorem optimizationOverFlows_aux_doubledVal (c : Fractions e) (i : Fin e) (l : ℕ) :
    (optimizationOverFlows_aux_doubled c i l).val 0 = 2^l * c.val i := by
  simp [optimizationOverFlows_aux_doubled,Fractions.val,mul_div_assoc]

omit [AddCommGroup G] [Fintype G] in
theorem optimizationOverFlows_aux_gridEntry {z : ℚ} (h : Estimate P m z) :
    ∃ w : Fractions 1, w.val 0 = z ∧ ∃ l : Fin (Nat.clog 2 (1+m*e+k) + 1),
      (∃ i, 0 < P.price.val i ∧ w = optimizationOverFlows_aux_doubled P.price i l.val) ∨
      ∃ j i, 0 < (P.prices j).val i ∧ w = optimizationOverFlows_aux_doubled (P.prices j) i l.val := by
  obtain ⟨c,hc,hp,l,hl,rfl⟩ := h
  let t : Fin (Nat.clog 2 (1+m*e+k) + 1) := ⟨l,Nat.lt_succ_of_le hl⟩
  rcases hp with ⟨i,rfl⟩|⟨j,i,rfl⟩
  · exact ⟨_,optimizationOverFlows_aux_doubledVal P.price i l,t,.inl ⟨i,hc,rfl⟩⟩
  · exact ⟨_,(optimizationOverFlows_aux_doubledVal (P.prices j) i l).trans
      (congrArg (2^l * ·) (P.displayed j i)),t,
      .inr ⟨j,i,by rw [P.displayed]; exact hc,rfl⟩⟩

def optimizationOverFlows_aux_height :=
  Classical.choose (Classical.choose_spec confiningPackingGains.{0,0,0}).2.1

def optimizationOverFlows_aux_candidates (sub : ICode) (g : Fin (Fintype.card G) ≃ G)
    (P : TableGraph G n e k) :=
  let q := Classical.choose cellSubroutine
  let ordinary := Classical.choose (Classical.choose_spec cellSubroutine)
  optimizationOverFlows_aux_trial (Classical.choose testingCostEstimate)
    (Classical.choose partitionSubroutine)
    (optimizationOverFlows_aux_inline (optimizationOverFlows_aux_dispatch ordinary sub) q)
    (Fintype.card G) (Elementary.tower optimizationOverFlows_aux_height (Fintype.card G)) g P

theorem optimizationOverFlows_aux_completeness
    (g : Fin (Fintype.card G) ≃ G) {sub : ICode} {d b : ℕ}
    (ih : SmallerGroups sub (Fintype.card G) d b) (capped : Capped P (Fintype.card G))
    (hx : Chosen P X) :
    ∃ Y, optimizationOverFlows_aux_candidates sub g P Y ∧ P.cost Y ≤ P.cost X := by
  let bound := Elementary.tower optimizationOverFlows_aux_height
  have hbound (m) (hm : 2 ≤ m) : Wall.PackingGainsAfterDeletion.{0,0,0} m (bound m) := by
    have spec := Classical.choose_spec confiningPackingGains.{0,0,0}
    intro H _ _ hl hu V E _ _ D hD
    obtain ⟨S,L,hS,hL,hg⟩ := spec.2.2 m hm H hl hu V E D hD
    exact ⟨S,L,hS.trans (Classical.choose_spec spec.2.1 m),hL,hg⟩
  obtain ⟨_,_,_,_,ht⟩ := Classical.choose_spec testingCostEstimate
  obtain ⟨_,_,_,_,hp⟩ := Classical.choose_spec partitionSubroutine
  let q := Classical.choose cellSubroutine
  let ordinary := Classical.choose (Classical.choose_spec cellSubroutine)
  obtain ⟨_,_,_,_,_,_,hq⟩ := Classical.choose_spec (Classical.choose_spec cellSubroutine)
  let m := Fintype.card G
  let κ := bound m
  have hm : 2 ≤ m := by obtain ⟨_,h,_⟩ := capped; exact h.1
  obtain ⟨z,hz,lo,hi⟩ := optimizationOverFlows_aux_estimate capped hx
  obtain ⟨w,hw,_,_⟩ := optimizationOverFlows_aux_gridEntry hz
  obtain ⟨I,H,f,D,hr,hd⟩ := optimizationOverFlows_aux_testGraph P (w.val 0 / α m κ)
  have data : TestData P m κ (w.val 0) I H D :=
    ⟨capped,hbound m hm,hw.symm ▸ hz,hr,hd⟩
  obtain ⟨t,y,et,_,_,_,hy⟩ := ht m κ G g P w I H D data
  rcases hy with ⟨_,hn⟩|⟨L,v,hL,hpr,rfl,hc⟩
  · exact (hn X hx (by rw [hw]; exact ⟨lo,hi⟩)).elim
  let T : Survivor P m κ := ⟨f,D,w,I,H,L,v,data,hL,hpr,hc⟩
  obtain ⟨t',_,ep,_,_,_,bs,rfl,good,keep⟩ := hp m κ G g P T
  obtain ⟨B,hB,hpres⟩ := keep X hx (lo.trans_eq hw.symm) (hw.trans_le hi)
  let a : CellParameters := ⟨m,κ,d,b⟩
  obtain ⟨coeff,run⟩ := (hq a m le_rfl sub ih).2 G rfl
  let u := (Fintype.equivFin T.L).symm
  let cell := optimizationOverFlows_aux_inline (optimizationOverFlows_aux_dispatch ordinary sub) q
  have cells (S : optimizationOverFlows_aux_cells T B) :
      ∃ xs : List (TableAssignment G e k), xs.length ≤ Fintype.card G ∧
        (∃ t, IExec cell (packingInput m κ (cellInput g T B S.val u)) t
          (.ofList (fun A ↦ .pair (flowOutput g A)
            (.pair (.groupIndex g (totalLabel P A)) (.rat (P.cost A)))) xs)) ∧
        ∃ A ∈ xs, LocalChoice P B S.val A ∧ totalLabel P A = totalLabel P (inCell P B S.val X) ∧
          P.cost A ≤ P.cost (inCell P B S.val X) := by
    obtain ⟨s,_,exec,_,_,_,xs,len,rfl,ok,matchX⟩ :=
      optimizationOverFlows_aux_cellRun (run g P T B S.val (good B hB) S.property) u
    obtain ⟨A,hA,he,hcost⟩ := matchX X hx hpres
    exact ⟨xs,len,⟨s,exec⟩,A,hA,ok A hA,he,hcost⟩
  choose xs len exec A mem valid gain price using cells
  obtain ⟨feas,le⟩ := optimizationOverFlows_aux_match (good B hB) hx hpres valid gain price
  exact ⟨_,⟨feas,T,⟨t,et⟩,bs,⟨t',ep⟩,B,hB,good B hB,xs,
    fun S ↦ ⟨len S,.inl ⟨u,exec S⟩⟩,A,mem,rfl⟩,le⟩

omit [Fintype G] in
theorem optimizationOverFlows_aux_minimum {g : Fin m ≃ G}
    {F : TableAssignment G e k → Prop} {y : Value}
    (sound : ∀ Y, F Y → Labelled P (.inl 0) 0 Y)
    (complete : ∀ X, Chosen P X → ∃ Y, F Y ∧ P.cost Y ≤ P.cost X)
    (hy : MinimumFlow g P F y) : FlowOptimum g P 0 y := by
  have improves (Z) (hz : Labelled P (.inl 0) 0 Z) : ∃ Y, F Y ∧ P.cost Y ≤ P.cost Z := by
    obtain ⟨X,hx⟩ := optimizationOverFlows_aux_chosen hz
    obtain ⟨Y,hY,le⟩ := complete X hx
    exact ⟨Y,hY,le.trans (hx.2.2 Z hz.1 hz.2).1⟩
  rcases hy with ⟨rfl,hn⟩|⟨Y,rfl,hY,ho⟩
  · refine .inl ⟨rfl,fun Z hz ↦ ?_⟩
    obtain ⟨W,hw,_⟩ := improves Z hz
    exact hn _ hw
  · refine .inr ⟨Y,rfl,sound _ hY,fun Z hz ↦ ?_⟩
    obtain ⟨W,hw,le⟩ := improves Z hz
    exact (ho W hw).trans le

theorem optimizationOverFlows_aux_uncap {g : Fin (Fintype.card G) ≃ G} {y : Value}
    (h : Residual P m) (s : SameResidualData P Q')
    (u : Q'.hi = cappedUpper P.hi m) (r : ∀ j, TraceRestriction (P.table j) (Q'.table j) m)
    (hy : FlowOptimum g Q' 0 y) : FlowOptimum g P 0 y := by
  apply optimizationOverFlows_aux_minimum (F := Labelled Q' (.inl 0) 0)
  · intro Y hY
    obtain ⟨hd,_,hl,ht,hg⟩ := s
    refine ⟨⟨?_,hl ▸ hY.1.2.1,?_,fun j ↦ ((r j _ _ _).mp (hY.1.2.2.2 j)).1⟩,?_⟩
    · simpa only [Linked,FlowBalance,hd,ht] using hY.1.1
    · exact hY.1.2.2.1.trans (by rw [u]; exact fun _ ↦ min_le_left _ _)
    · simpa only [totalLabel,hd,hg] using hY.2
  · intro X hx
    have survive := optimizationOverFlows_aux_survives h s u r hx
    exact ⟨X,⟨survive.1,survive.2.1⟩,le_rfl⟩
  · simpa only [FlowOptimum,MinimumFlow,TableGraph.cost,s.2.1] using hy

/-! ### Reading the order and calling the ordinary flow routine

Empty intervals in the input to Lemma 4.6 still have an unused register.
Read a numerator from the same nonempty menu and subtract it from itself.
Thus even the case with no arcs and no tables needs no literal registers. -/

structure optimizationOverFlows_aux_input where
  G : Type
  [add : AddCommGroup G]
  [fin : Fintype G]
  n : ℕ
  e : ℕ
  k : ℕ
  g : Fin (Fintype.card G) ≃ G
  P : TableGraph G n e k
  b : Vec ℤ n

local notation "FlowData" => optimizationOverFlows_aux_input

attribute [local instance] optimizationOverFlows_aux_input.add optimizationOverFlows_aux_input.fin

def optimizationOverFlows_aux_src (i : FlowData) :=
  Value.pair (i.P.input i.g) (.integerVector i.b)

def optimizationOverFlows_aux_free : Bounds (Fin 3) := ⟨fun _ ↦ none,fun _ ↦ none⟩

local notation "freeTrace" => optimizationOverFlows_aux_free
local notation "sourceOf" => optimizationOverFlows_aux_src

open Certificates in
theorem optimizationOverFlows_aux_prepare :
    ∃ (test prep : ICode) (a b c d : ℕ), ∀ i : FlowData,
      Runs test a b (sourceOf i).words (sourceOf i)
        (fun y ↦ y = .bit (decide (Fintype.card i.G = 1))) ∧
      Runs prep c d (sourceOf i).words (sourceOf i)
        (fun y ↦ y = flowInput i.g i.P (fun _ ↦ freeTrace) i.b) := by
  let E := make (fun i ↦ (sourceOf i).words) sourceOf Small.base
  have h : Act E (fun i ↦ .pair (i.P.input i.g) (.integerVector i.b)) := Act.arg E rfl
  obtain ⟨_,tab⟩ := h.fst.snd.fst.fst
  obtain ⟨_,same⟩ := h
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun i ↦ Fintype.card_pos (α := i.G)) pad.out)
  have seed := (init.comp init.out.first).pair same
  have useSeed {z : FlowData → Value} (hz : Seed.SP E z) : Act E z := by
    obtain ⟨_,he⟩ := Seed.Integral.discrete (fun _ ↦ rfl) hz
    exact ⟨_,seed.comp he⟩
  have arg : Seed.SP E (fun i ↦ .pair (i.P.input i.g) (.integerVector i.b)) := Seed.Run.arg E
  have check : Act E (fun i ↦ .bit (decide (Fintype.card i.G = 1))) :=
    useSeed (arg.fst.snd.fst.fst.len.eq (Seed.Run.one E))
  have prep : Act E (fun i ↦ flowInput i.g i.P (fun _ ↦ freeTrace) i.b) := by
    apply useSeed
    refine arg.fst.both (Seed.Run.both (P := fun _ _ ↦ True) ?_ arg.snd)
    have rows := arg.fst.snd.snd.snd
    refine rows.len.vec fun D l hj ↦ ?_
    have prices := ((rows.pull l).get (i := fun u ↦ u.2) hj).snd.snd
    have num := prices.fst.get
      (i := fun u ↦ ⟨0,(u.1.P.table u.2).nonempty⟩) (Seed.Run.zero D)
    have zero : Seed.SP D (fun _ ↦ .rat 0) := (num.subQ num).congr fun _ ↦ by simp
    have endpoint : Seed.SP D (fun _ ↦ .endpoint none) :=
      ((Seed.Run.no D).both zero).congr fun _ ↦ by simp [Value.endpoint]
    have ends : Seed.SP D (fun _ ↦ .ends (n := 3) (fun _ ↦ none)) :=
      (Seed.Run.const D 3).vec fun _ l' _ ↦ endpoint.pull l'
    exact ends.both ends
  obtain ⟨test,a,b,ht⟩ := check.finish
    (accept := fun (i : FlowData) y ↦ y = .bit (decide (Fintype.card i.G = 1))) (fun _ ↦ rfl)
  obtain ⟨prep,c,d,hp⟩ := prep.finish
    (accept := fun (i : FlowData) y ↦ y = flowInput i.g i.P (fun _ ↦ freeTrace) i.b) (fun _ ↦ rfl)
  exact ⟨test,prep,a,b,c,d,fun i ↦ ⟨ht i,hp i⟩⟩

def optimizationOverFlows_aux_strip : ICode :=
  .pair (.rational (.prim .fst)) (.branch (.rational (.prim .fst))
    (.rational (.comp (.prim .snd) (.prim .fst))) (.rational (.prim .snd)))

theorem optimizationOverFlows_aux_singleton {g : Fin (Fintype.card G) ≃ G} {b : Vec ℤ n}
    (hG : Fintype.card G = 1) {y : Value} (hy : OrdinaryReply g P (.inl b)
      ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace) y) :
    ∃ t z, IExec optimizationOverFlows_aux_strip y t z ∧ t.time ≤ 100 * (y.words+2)^2 ∧
      t.bits ≤ y.width ∧ FlowOptimum g P b z := by
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hG
  have h (Y : TableAssignment G e k) :
      Restricted P (.inl b) ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace) 0 Y ↔
        Labelled P (.inl b) 0 Y := by
    simp [Restricted,Labelled,Bounds.holds,optimizationOverFlows_aux_free,RealIntervals,
      show totalLabel P Y = P.target from (ha _).trans (ha _).symm]
  rcases hy with ⟨rfl,hn⟩|⟨φ,X,c,u,v,hx,_,rfl,_,ho,_⟩
  · have first : IExec (.rational (.prim .fst)) noResult
        (.step noResult (.bit false)) (.bit false) := .rational (.prim rfl)
    have second : IExec (.rational (.prim .snd)) noResult
        (.step noResult (.bit false)) (.bit false) := .rational (.prim rfl)
    exact ⟨_,noResult,.pair first (.branchF first second),by decide,by decide,
      .inl ⟨rfl,fun X hx ↦ hn ⟨0,X,(h X).mpr hx⟩⟩⟩
  · have hφ : φ = 0 := hx.1.1.1
    subst φ
    let r := Value.pair (priceReply c) (priceReply u)
    let z := flowOutput g X
    let y := withResult (.pair z r)
    have first : IExec (.rational (.prim .fst)) y
        (.step y (.bit true)) (.bit true) := .rational (.prim rfl)
    have second : IExec (.rational (.comp (.prim .snd) (.prim .fst))) y
        (.join (.step y (.pair z r)) (.step (.pair z r) z)) z :=
      .rational (.comp (.prim rfl) (.prim rfl))
    refine ⟨_,withResult z,.pair first (.branchT first second),?_,?_,
      .inr ⟨X,rfl,(h _).mp hx,fun Y hy ↦ ho 0 Y ((h _).mpr hy)⟩⟩
    · change _ ≤ 100 * (y.words+2)^2
      simp only [Cost.pair,Cost.step,Cost.join,Cost.formPair,y,withResult,Value.words]
      generalize z.words = Z
      generalize r.words = R
      nlinarith only [Nat.zero_le Z,Nat.zero_le R,Nat.zero_le (Z*R)]
    · change _ ≤ y.width
      simp only [Cost.pair,Cost.step,Cost.join,Cost.formPair,y,withResult,Value.width,
        Nat.zero_max,Nat.max_zero,max_self]
      omega

/-! ### Composition of the outer calls

In one execution fix separate majorants U and V for all subroutine times
and widths. Polynomial overhead for pairs and projections is charged in U.
These operations only move registers, so V still suffices. -/

private def optimizationOverFlows_aux_fst := ICode.rational (.prim .fst)
private def optimizationOverFlows_aux_snd := ICode.rational (.prim .snd)
local notation "leftCode" => optimizationOverFlows_aux_fst
local notation "rightCode" => optimizationOverFlows_aux_snd

def optimizationOverFlows_aux_controller (test prep ordinary pre search post : ICode) :=
  let saved := ((leftCode).pair rightCode).pair pre
  let both := (rightCode).comp rightCode
  let recover := (leftCode).pair ((both.comp leftCode).pair ((both.comp rightCode).comp search))
  test.branch (prep.comp (ordinary.comp optimizationOverFlows_aux_strip))
    (saved.comp (((rightCode).comp leftCode).branch both (recover.comp post)))

section
variable {x y z : Value} {p q r : ICode} {U V a b : ℕ}

private def optimizationOverFlows_aux_exec (U V : ℕ) (p : ICode) (x y : Value) (d : ℕ) :=
  ∃ t, IExec p x t y ∧ t.time ≤ U^d ∧ t.bits ≤ V

local notation "StepBound" => optimizationOverFlows_aux_exec
open Seed.Euclidean

private theorem optimizationOverFlows_aux_comp (hu : 2 ≤ U)
    (hp : StepBound U V p x y a) (hq : StepBound U V q y z b) :
    StepBound U V (.comp p q) x z (a+b+2) := by
  obtain ⟨_,ht,hc,hw⟩ := hp
  obtain ⟨_,ht',hc',hw'⟩ := hq
  exact ⟨_,.comp ht ht',addOneCost hu hc hc',max_le hw hw'⟩

private theorem optimizationOverFlows_aux_pair (hu : 2 ≤ U)
    (hp : StepBound U V p x y a) (hq : StepBound U V q x z b) :
    StepBound U V (.pair p q) x (.pair y z) ((a+b+2)+((a+b+2)+(a+b+2)+2)*2+2) := by
  obtain ⟨s,ht,hc,hw⟩ := hp
  obtain ⟨t,ht',hc',hw'⟩ := hq
  obtain ⟨hy,hy'⟩ := (integer_sized ht).2.2.2
  obtain ⟨hz,hz'⟩ := (integer_sized ht').2.2.2
  have ha := addOneCost hu hc hc'
  have hb := addOneCost hu (hy.trans hc) (hz.trans hc')
  have le : (Cost.formPair y z).time ≤ U^(((a+b+2)+(a+b+2)+2)*2) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    simp only [Value.words]
    exact le_trans (by omega : 1+y.words+z.words+(y.words+z.words+1) ≤
      (y.words+z.words+1)+(y.words+z.words+1)+1) (addOneCost hu hb hb)
  exact ⟨_,.pair ht ht',(Nat.le_succ _).trans (addOneCost hu ha le),
    max_le (max_le hw hw') (max_le (hy'.trans hw) (hz'.trans hw'))⟩

private theorem optimizationOverFlows_aux_proj (hu : 2 ≤ U)
    (hx : (x.pair y).words ≤ U^a) (hw : (x.pair y).width ≤ V) :
    StepBound U V leftCode (.pair x y) x ((a+a+2)*2) ∧
      StepBound U V rightCode (.pair x y) y ((a+a+2)*2) := by
  have le := addOneCost hu hx hx
  simp only [Value.width,Value.words] at hx hw
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hw
  constructor
  · refine ⟨_,.rational (.prim rfl),?_,max_le hw h₁⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((show (x.pair y).words+x.words+1 ≤
      (x.pair y).words+(x.pair y).words+1 by simp only [Value.words]; omega).trans le) _
  · refine ⟨_,.rational (.prim rfl),?_,max_le hw h₂⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((show (x.pair y).words+y.words+1 ≤
      (x.pair y).words+(x.pair y).words+1 by simp only [Value.words]; omega).trans le) _

private theorem optimizationOverFlows_aux_next (hu : 2 ≤ U)
    (hp : StepBound U V p x (.pair y z) a) :
    StepBound U V leftCode (.pair y z) y ((a+a+2)*2) ∧
      StepBound U V rightCode (.pair y z) z ((a+a+2)*2) := by
  obtain ⟨_,ht,hc,hw⟩ := hp
  obtain ⟨hy,hz⟩ := (integer_sized ht).2.2.2
  exact optimizationOverFlows_aux_proj hu (hy.trans hc) (hz.trans hw)

private theorem optimizationOverFlows_aux_yes (hu : 2 ≤ U)
    (hp : StepBound U V p x (.bit true) a) (hq : StepBound U V q x z b) :
    StepBound U V (.branch p q r) x z (a+b+2) := by
  obtain ⟨_,ht,hc,hw⟩ := hp
  obtain ⟨_,ht',hc',hw'⟩ := hq
  exact ⟨_,.branchT ht ht',addOneCost hu hc hc',max_le hw hw'⟩

private theorem optimizationOverFlows_aux_no (hu : 2 ≤ U)
    (hp : StepBound U V p x (.bit false) a) (hr : StepBound U V r x z b) :
    StepBound U V (.branch p q r) x z (a+b+2) := by
  obtain ⟨_,ht,hc,hw⟩ := hp
  obtain ⟨_,ht',hc',hw'⟩ := hr
  exact ⟨_,.branchF ht ht',addOneCost hu hc hc',max_le hw hw'⟩

private theorem optimizationOverFlows_aux_step {t : Cost} (he : IExec p x t y)
    (ht : t.time ≤ U) (hw : t.bits ≤ V) : StepBound U V p x y 1 :=
  ⟨t,he,by rwa [pow_one],hw⟩

private theorem optimizationOverFlows_aux_steple (hu : 2 ≤ U)
    (hp : StepBound U V p x y a) (h : a ≤ b) : StepBound U V p x y b := by
  obtain ⟨t,he,ht,hw⟩ := hp
  exact ⟨t,he,ht.trans (Nat.pow_le_pow_right (by omega) h),hw⟩

end

/-! ### Polynomial majorants -/

def optimizationOverFlows_aux_scale (C d X : ℕ) := C * (32 * X)^d

local notation "scaleBy" => optimizationOverFlows_aux_scale

def optimizationOverFlows_aux_major (C d X : ℕ) := scaleBy C d (scaleBy C d (scaleBy C d X))

local notation "maj" => optimizationOverFlows_aux_major

private theorem optimizationOverFlows_aux_scale_ge {C d X : ℕ}
    (hc : 1 ≤ C) (hd : 1 ≤ d) : 32*X ≤ scaleBy C d X :=
  (Nat.le_self_pow (by omega : d ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hc)

private theorem optimizationOverFlows_aux_charge {C d X c a x : ℕ}
    (hx : 2 ≤ X) (hs : x ≤ 32*X) (hc : c ≤ C) (hd : a ≤ d) :
    c*x^a ≤ scaleBy C d X :=
  Nat.mul_le_mul hc ((Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by omega) hd))

/-- A common exponent for the three execution paths of the controller.
Each projection, pair and composition is charged by the bounds above. -/
private def optimizationOverFlows_aux_overhead : ℕ := 120000

local notation "overhead" => optimizationOverFlows_aux_overhead

private theorem optimizationOverFlows_aux_polynomial (C d X r : ℕ) :
    (maj C d X)^r =
      (maj C d 1)^r * X^(d*d*d*r) := by
  have he (Y Z) : scaleBy C d (Y*Z) = scaleBy C d Y * Z^d := by
    simp only [optimizationOverFlows_aux_scale,← mul_assoc,mul_pow]
  have ht : maj C d X = maj C d 1 * X^(d*d*d) := by
    unfold optimizationOverFlows_aux_major
    conv_lhs => enter [3,3,3]; rw [← one_mul X]
    rw [he,he,he,pow_mul,pow_mul]
  rw [ht,mul_pow,← pow_mul]

local notation "StepBound" => optimizationOverFlows_aux_exec

private theorem optimizationOverFlows_aux_baseCase
    {g : Fin (Fintype.card G) ≃ G} {b : Vec ℤ n}
    {test prep ordinary pre search post : ICode} {U V : ℕ}
    (hu : 2 ≤ U) (hg : Fintype.card G = 1)
    (check : StepBound U V test (.pair (P.input g) (.integerVector b)) (.bit true) 1)
    (input : StepBound U V prep (.pair (P.input g) (.integerVector b))
      (flowInput g P (fun _ ↦ freeTrace) b) 1)
    {y : Value} (run : StepBound U V ordinary (flowInput g P (fun _ ↦ freeTrace) b) y 1)
    (ok : OrdinaryReply g P (.inl b) ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace) y) :
    ∃ z, StepBound U V (optimizationOverFlows_aux_controller test prep ordinary pre search post)
      (.pair (P.input g) (.integerVector b)) z overhead ∧ FlowOptimum g P b z := by
  obtain ⟨t,z,he,ht,hw,hz⟩ := optimizationOverFlows_aux_singleton hg ok
  have strip : StepBound U V optimizationOverFlows_aux_strip y z 13 := by
    obtain ⟨a,ha,hat,haw⟩ := run
    obtain ⟨hy,hv⟩ := (Seed.Euclidean.integer_sized ha).2.2.2
    refine ⟨t,he,ht.trans ?_,hw.trans (hv.trans haw)⟩
    rw [show (13 : ℕ) = 7+3*2 by decide,pow_add,pow_mul]
    have hi := hy.trans hat
    rw [pow_one] at hi
    have le : y.words+2 ≤ U^3 := le_trans (by omega : y.words+2 ≤ U*2^2)
      (by rw [show (3 : ℕ) = 1+2 by decide,pow_add,pow_one]; gcongr)
    exact Nat.mul_le_mul (le_trans (by decide : 100 ≤ 2^7) (Nat.pow_le_pow_left hu _))
      (Nat.pow_le_pow_left le _)
  exact ⟨z,optimizationOverFlows_aux_steple hu
    (optimizationOverFlows_aux_yes hu check (optimizationOverFlows_aux_comp hu input
      (optimizationOverFlows_aux_comp hu run strip))) (by decide),hz⟩

private theorem optimizationOverFlows_aux_finish
    {test prep ordinary pre search post : ICode} {U V : ℕ} {x y z : Value}
    (hu : 2 ≤ U) (check : StepBound U V test (.pair x y) (.bit false) 1)
    (run : StepBound U V pre (.pair x y) (.pair (.bit true) z) 1) :
    StepBound U V (optimizationOverFlows_aux_controller test prep ordinary pre search post)
      (.pair x y) z overhead := by
  have pro := optimizationOverFlows_aux_next hu run
  have src : (x.pair y).words ≤ U^1 ∧ (x.pair y).width ≤ V := by
    obtain ⟨_,he,ht,hw⟩ := run
    have h := Seed.Euclidean.integer_sized he
    exact ⟨h.2.1.trans ht,h.2.2.1.trans hw⟩
  have xy := optimizationOverFlows_aux_proj hu src.1 src.2
  have save := optimizationOverFlows_aux_pair hu (optimizationOverFlows_aux_pair hu xy.1 xy.2) run
  have out := (optimizationOverFlows_aux_next hu save).2
  exact optimizationOverFlows_aux_steple hu (optimizationOverFlows_aux_no hu check
    (optimizationOverFlows_aux_comp hu save (optimizationOverFlows_aux_yes hu
      (optimizationOverFlows_aux_comp hu out pro.1)
      (optimizationOverFlows_aux_comp hu out pro.2)))) (by decide)

private theorem optimizationOverFlows_aux_recover
    {test prep ordinary pre search post : ICode} {U V : ℕ} {x y w data z res : Value}
    (hu : 2 ≤ U) (check : StepBound U V test (.pair x y) (.bit false) 1)
    (run : StepBound U V pre (.pair x y) (.pair (.bit false) (.pair w data)) 1)
    (trial : StepBound U V search data z 1)
    (decode : StepBound U V post (.pair (.pair x y) (.pair w z)) res 1) :
    StepBound U V (optimizationOverFlows_aux_controller test prep ordinary pre search post)
      (.pair x y) res overhead := by
  have pro := optimizationOverFlows_aux_next hu run
  have src : (x.pair y).words ≤ U^1 ∧ (x.pair y).width ≤ V := by
    obtain ⟨_,he,ht,hw⟩ := run
    have h := Seed.Euclidean.integer_sized he
    exact ⟨h.2.1.trans ht,h.2.2.1.trans hw⟩
  have xy := optimizationOverFlows_aux_proj hu src.1 src.2
  have save := optimizationOverFlows_aux_pair hu (optimizationOverFlows_aux_pair hu xy.1 xy.2) run
  have out := optimizationOverFlows_aux_next hu save
  have both := optimizationOverFlows_aux_comp hu out.2 pro.2
  have args := optimizationOverFlows_aux_next hu pro.2
  have req := optimizationOverFlows_aux_pair hu out.1 (optimizationOverFlows_aux_pair hu
    (optimizationOverFlows_aux_comp hu both args.1)
    (optimizationOverFlows_aux_comp hu (optimizationOverFlows_aux_comp hu both args.2) trial))
  exact optimizationOverFlows_aux_steple hu (optimizationOverFlows_aux_no hu check
    (optimizationOverFlows_aux_comp hu save (optimizationOverFlows_aux_no hu
      (optimizationOverFlows_aux_comp hu out.2 pro.1)
      (optimizationOverFlows_aux_comp hu req decode)))) (by decide)

private theorem optimizationOverFlows_aux_charge1 {K D X d C a : ℕ}
    (hx : 2 ≤ X) (hc : C ≤ K) (hd : d ≤ D) (ha : a ≤ C*X^d) :
    a ≤ scaleBy K D X :=
  ha.trans (optimizationOverFlows_aux_charge hx (by omega) hc hd)

private theorem optimizationOverFlows_aux_between {K D X : ℕ} (hk : 1 ≤ K)
    (hd : 1 ≤ D) (hx : 2 ≤ X) :
    2 ≤ scaleBy K D X ∧ X ≤ scaleBy K D X ∧ scaleBy K D X ≤ scaleBy K D (scaleBy K D X) ∧
      scaleBy K D (scaleBy K D X) ≤ maj K D X := by
  have a := optimizationOverFlows_aux_scale_ge (X := X) hk hd
  have b := optimizationOverFlows_aux_scale_ge (X := scaleBy K D X) hk hd
  have c := optimizationOverFlows_aux_scale_ge (X := scaleBy K D (scaleBy K D X)) hk hd
  unfold optimizationOverFlows_aux_major
  omega

private theorem optimizationOverFlows_aux_inputCharge {K D s : ℕ}
    {x : Value} (hk : 1 ≤ K) (hd : 1 ≤ D)
    (hw : x.words ≤ scaleBy K D (s+2)) {p : ICode} {a b : ℕ} {accept : Value → Prop}
    (ha : a ≤ D) (hb : b ≤ D) (run : Runs p a b x.words x accept) :
    ∃ y, StepBound (maj K D (s+2)) (maj K D (s+x.width+2)) p x y 1 ∧ accept y := by
  obtain ⟨t,y,he,_,ht,hb',hy⟩ := run
  have tm := optimizationOverFlows_aux_between hk hd (by omega : 2 ≤ s+2)
  have bm := optimizationOverFlows_aux_between hk hd (by omega : 2 ≤ s+x.width+2)
  have mono : scaleBy K D (s+2) ≤ scaleBy K D (s+x.width+2) := by
    unfold optimizationOverFlows_aux_scale
    gcongr
    omega
  exact ⟨_,optimizationOverFlows_aux_step he
    ((ht.trans (optimizationOverFlows_aux_charge tm.1 (by omega) hk ha)).trans tm.2.2.2)
    ((hb'.trans (optimizationOverFlows_aux_charge bm.1 (by omega) hk hb)).trans bm.2.2.2),hy⟩

private theorem optimizationOverFlows_aux_ordinary
    {K D : ℕ} {g : Fin (Fintype.card G) ≃ G} {b : Vec ℤ n}
    {test prep ordinary pre search post : ICode} {a b' c d dt db C : ℕ}
    (hg : Fintype.card G = 1) (hk : 1 ≤ K) (hd : 1 ≤ D)
    (hc : C ≤ K) (ht : dt ≤ D) (hw : db ≤ D)
    (ha : a ≤ D) (hb : b' ≤ D) (he : c ≤ D) (hf : d ≤ D)
    (call : Runs ordinary dt db P.dimensions (flowInput g P (fun _ ↦ freeTrace) b)
      (OrdinaryReply g P (.inl b) ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace)) C)
    (input : let x := Value.pair (P.input g) (.integerVector b)
             Runs test a b' x.words x (fun y ↦ y = .bit true) ∧
             Runs prep c d x.words x (fun y ↦ y = flowInput g P (fun _ ↦ freeTrace) b)) :
    let x := Value.pair (P.input g) (.integerVector b)
    ∃ z, StepBound (maj K D (P.dimensions+2)) (maj K D (P.dimensions+x.width+2))
      (optimizationOverFlows_aux_controller test prep ordinary pre search post) x z overhead ∧
      FlowOptimum g P b z := by
  let x := Value.pair (P.input g) (.integerVector b)
  let args := flowInput g P (fun _ ↦ freeTrace) b
  have word : x.words ≤ args.words := by
    simp only [x,args,flowInput,Value.words]
    omega
  have width : args.width ≤ x.width + 2 := by
    have ends : ((freeTrace).input).width ≤ 2 := by
      simp only [optimizationOverFlows_aux_free,Bounds.input,Value.ends,Value.width]
      apply max_le <;> exact Finset.sup_le fun _ _ ↦ by decide
    have hv : (Value.vec k fun _ ↦ (freeTrace).input).width ≤ 2 :=
      Finset.sup_le fun _ _ ↦ ends
    change max (P.input g).width (max (Value.vec k fun _ ↦ (freeTrace).input).width
      (Value.integerVector b).width) ≤ max (P.input g).width (Value.integerVector b).width + 2
    omega
  obtain ⟨t,y,exec,_,time,bits,ok⟩ := call
  have tm := optimizationOverFlows_aux_between hk hd (by omega : 2 ≤ P.dimensions+2)
  have bm := optimizationOverFlows_aux_between hk hd (by omega : 2 ≤ P.dimensions+x.width+2)
  have tt := optimizationOverFlows_aux_charge1 (by omega : 2 ≤ P.dimensions+2) hc ht time
  have ww := word.trans ((Seed.Euclidean.integer_sized exec).2.1.trans tt)
  obtain ⟨_,chk,rfl⟩ := optimizationOverFlows_aux_inputCharge hk hd ww ha hb input.1
  obtain ⟨_,pr,rfl⟩ := optimizationOverFlows_aux_inputCharge hk hd ww he hf input.2
  have tb : t.bits ≤ scaleBy K D (P.dimensions+x.width+2) :=
    bits.trans (optimizationOverFlows_aux_charge (by omega)
      (show P.dimensions + args.width + 2 ≤ 32*(P.dimensions+x.width+2) by omega) hc hw)
  exact optimizationOverFlows_aux_baseCase (tm.1.trans (tm.2.2.1.trans tm.2.2.2)) hg chk pr
    (optimizationOverFlows_aux_step exec (tt.trans (tm.2.2.1.trans tm.2.2.2))
      (tb.trans (bm.2.2.1.trans bm.2.2.2))) ok

private theorem optimizationOverFlows_aux_nontrivial
    {K D : ℕ} {g : Fin (Fintype.card G) ≃ G} {b : Vec ℤ n}
    {test prep ordinary pre search post : ICode} {a b' dt db rt rb C L F : ℕ}
    (hk : 1 ≤ K) (hd : 1 ≤ D) (hL : L ≤ K) (hF : F ≤ K)
    (hc : C ≤ K) (ht : dt ≤ D) (hw : db ≤ D) (hrt : rt ≤ D) (hrb : rb ≤ D)
    (ha : a ≤ D) (hb : b' ≤ D)
    (call : Runs pre dt db P.dimensions (.pair (P.input g) (.integerVector b))
      (fun y ↦ SolvedFlow g P b y ∨ ReducedFlow g P b (Fintype.card G) L post dt db C y) C)
    (input : let x := Value.pair (P.input g) (.integerVector b)
             Runs test a b' x.words x (fun y ↦ y = .bit false))
    (solve : ∀ {v i j} (R : TableGraph G v i j), Residual R (Fintype.card G) →
      Runs search rt rb (R.dimensions+(R.input g).words) (R.input g) (FlowOptimum g R 0) F) :
    let x := Value.pair (P.input g) (.integerVector b)
    ∃ z, StepBound (maj K D (P.dimensions+2)) (maj K D (P.dimensions+x.width+2))
      (optimizationOverFlows_aux_controller test prep ordinary pre search post) x z overhead ∧
      FlowOptimum g P b z := by
  let x := Value.pair (P.input g) (.integerVector b)
  let N := P.dimensions+2
  let W := P.dimensions+x.width+2
  have hn : 2 ≤ N := by unfold N; omega
  have hW : 2 ≤ W := by unfold W; omega
  have tm := optimizationOverFlows_aux_between hk hd hn
  have bm := optimizationOverFlows_aux_between hk hd hW
  have up := tm.1.trans (tm.2.2.1.trans tm.2.2.2)
  obtain ⟨t,y,exec,_,time,bits,ok⟩ := call
  have tt := optimizationOverFlows_aux_charge1 hn hc ht time
  have tb := optimizationOverFlows_aux_charge1 hW hc hw bits
  have size := Seed.Euclidean.integer_sized exec
  have wx : x.words ≤ scaleBy K D N := size.2.1.trans tt
  obtain ⟨_,chk,rfl⟩ := optimizationOverFlows_aux_inputCharge hk hd wx ha hb input
  have preRun := optimizationOverFlows_aux_step exec (tt.trans (tm.2.2.1.trans tm.2.2.2))
    (tb.trans (bm.2.2.1.trans bm.2.2.2))
  rcases ok with ⟨z,rfl,hz⟩|⟨v,i,j,R,memory,rfl,hR,dim,_,recover,_⟩
  · exact ⟨z,optimizationOverFlows_aux_finish up chk preRun,hz⟩
  rw [add_comm 2,add_comm 2] at dim
  have dimN : R.dimensions+2 ≤ scaleBy K D N :=
    dim.trans (by
      simpa only [pow_one] using optimizationOverFlows_aux_charge hn
        (show N ≤ 32*N by omega) hL hd)
  have dimW : R.dimensions+2 ≤ scaleBy K D W :=
    dimN.trans (by unfold optimizationOverFlows_aux_scale; gcongr; unfold N W; omega)
  have xR : (R.input g).words ≤ scaleBy K D N := by
    have h := size.2.2.2.1.trans tt
    simp only [Value.words] at h
    omega
  have xW : (R.input g).words ≤ scaleBy K D W := xR.trans (by
    unfold optimizationOverFlows_aux_scale
    gcongr
    unfold N W
    omega)
  have my : memory.words ≤ scaleBy K D N := by
    have h := size.2.2.2.1.trans tt
    simp only [Value.words] at h
    omega
  have bw : max memory.width (R.input g).width ≤ scaleBy K D W :=
    (le_max_right _ _).trans (size.2.2.2.2.trans tb)
  obtain ⟨s,z,es,_,st,sb,hs⟩ := solve R hR
  have st' := st.trans (optimizationOverFlows_aux_charge tm.1 (by omega) hF hrt)
  have sb' := sb.trans (optimizationOverFlows_aux_charge bm.1 (by omega) hF hrb)
  have trial := optimizationOverFlows_aux_step es (st'.trans tm.2.2.2) (sb'.trans bm.2.2.2)
  let data := x.pair (memory.pair z)
  have sz := Seed.Euclidean.integer_sized es
  have dw : data.words+2 ≤ 32*scaleBy K D (scaleBy K D N) := by
    have := sz.2.2.2.1.trans st'
    change x.words + (memory.words+z.words+1)+1+2 ≤ _
    omega
  have dw' : data.words+data.width+2 ≤ 32*scaleBy K D (scaleBy K D W) := by
    have mono : scaleBy K D N ≤ scaleBy K D W := by
      unfold optimizationOverFlows_aux_scale
      gcongr
      unfold N W
      omega
    have inner : scaleBy K D (scaleBy K D N) ≤ scaleBy K D (scaleBy K D W) := by
      unfold optimizationOverFlows_aux_scale at *
      gcongr
    have zw := sz.2.2.2.1.trans st'
    have zb := sz.2.2.2.2.trans sb'
    have xw : x.width ≤ W := by unfold W; omega
    change x.words+(memory.words+z.words+1)+1 + max x.width (max memory.width z.width) + 2 ≤ _
    omega
  obtain ⟨u,res,eu,_,ut,ub,hu⟩ := recover z hs
  have last := optimizationOverFlows_aux_step eu
    (ut.trans (optimizationOverFlows_aux_charge (tm.1.trans tm.2.2.1) dw hc ht))
    (ub.trans (optimizationOverFlows_aux_charge (bm.1.trans bm.2.2.1) dw' hc hw))
  exact ⟨res,optimizationOverFlows_aux_recover up chk preRun trial last,hu⟩

/-! ### Induction on the order -/

def optimizationOverFlows_aux_selection (sub : ICode) (g : Fin (Fintype.card G) ≃ G)
    (P : TableGraph G n e k) (y : Value) :=
  let m := Fintype.card G
  ∃ R : TableGraph G n e k, SameResidualData P R ∧ R.hi = cappedUpper P.hi m ∧
    (∀ j, TraceRestriction (P.table j) (R.table j) m) ∧
    MinimumFlow g R (optimizationOverFlows_aux_candidates sub g R) y

theorem optimizationOverFlows_aux_result {g : Fin (Fintype.card G) ≃ G}
    {sub : ICode} {d b : ℕ} {y : Value} (ih : SmallerGroups sub (Fintype.card G) d b)
    (h : Residual P (Fintype.card G)) (hy : optimizationOverFlows_aux_selection sub g P y) :
    FlowOptimum g P 0 y := by
  obtain ⟨R,s,u,r,ok⟩ := hy
  have hr : Capped R (Fintype.card G) := ⟨P,h,s,u,r⟩
  exact optimizationOverFlows_aux_uncap h s u r (optimizationOverFlows_aux_minimum
    (fun _ hc ↦ hc.1) (fun _ hx ↦ optimizationOverFlows_aux_completeness g ih hr hx) ok)

def optimizationOverFlows_aux_search (assemble : ICode → ICode) :=
  ∃ (search : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∃ d b, SmallerGroups (assemble search) (Fintype.card G) d b) → ∃ C : ℕ,
      ∀ {n e k} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k),
        Capped P (Fintype.card G) →
        Runs search (time (Fintype.card G)) (bits (Fintype.card G)) P.dimensions
          (optimizationOverFlows_aux_grid g P)
          (MinimumFlow g P (optimizationOverFlows_aux_candidates (assemble search) g P)) C

def optimizationOverFlows_aux_solves (p : ICode) (grade : ℕ → ℕ)
    (G : Type) [AddCommGroup G] [Fintype G] :=
  ∃ C : ℕ, ∀ {n e k} (g : Fin (Fintype.card G) ≃ G)
    (P : TableGraph G n e k) (b : Vec ℤ n), P.Valid →
      Runs p (grade (Fintype.card G)) (grade (Fintype.card G)) P.dimensions
        (.pair (P.input g) (.integerVector b)) (FlowOptimum g P b) C

theorem optimizationOverFlows_aux_induct {p : ICode} {grade : ℕ → ℕ}
    (step : ∀ (H : Type) [AddCommGroup H] [Fintype H], ∀ d,
      SmallerGroups p (Fintype.card H) d d → optimizationOverFlows_aux_solves p grade H) :
    ∀ (H : Type) [AddCommGroup H] [Fintype H], optimizationOverFlows_aux_solves p grade H := by
  suffices complete : ∀ m (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H = m →
      optimizationOverFlows_aux_solves p grade H from fun H _ _ ↦ complete _ H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H _ _ hm
    apply step H ((range m).sup grade)
    intro A _ _ ha
    have h : Fintype.card A < m := ha.trans_eq hm
    have le := le_sup (f := grade) (mem_range.mpr h)
    obtain ⟨C,solve⟩ := ih _ h A rfl
    refine ⟨C,?_⟩
    intro n e k g R b hr
    obtain ⟨t,y,exec,hc,ht,hb,hy⟩ := solve g R b hr
    exact ⟨t,y,exec,hc,ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) le)),
      hb.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) le)),hy⟩

section
variable {Ω : Type*} {E : Env Ω} {N r : Ω → ℕ}

private theorem optimizationOverFlows_aux_clog (hn : SP E (fun u ↦ .idx (N u))) :
    SP E (fun u ↦ .idx (Nat.clog 2 (N u))) := by
  let R := fun u (i : Fin (N u + 1)) ↦ i.val = Nat.clog 2 (N u)
  have h (u) : ∃ i, R u i :=
    ⟨⟨_,Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N u)).le)⟩,rfl⟩
  refine ((hn.add (Run.one E)).selectIndex (R := R) h ?_).congr fun u ↦ ?_
  · intro D l hi
    have two : SP D (fun _ ↦ .rat 2) := ((Run.oneQ D).addQ (Run.oneQ D)).congr fun _ ↦ by norm_num
    have a := (hn.pull l).castQ
    have large := a.leQ (two.powQ hi)
    have small := (hi.eq (Run.zero D)).disj ((two.powQ (hi.sub (Run.one D))).ltQ a)
    refine (large.conj small).iff fun u ↦ ?_
    norm_cast
    rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2),
      ← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    simp only [R,Fin.ext_iff,Fin.val_zero]
    omega
  · exact congrArg Value.idx (show (pick (h u)).val = _ from pick_spec (h u))

private theorem optimizationOverFlows_aux_scalesSP {c : ∀ u, Fractions (r u)}
    (h : SP E (fun u ↦ .fractions (c u))) (hn : SP E (fun u ↦ .idx (N u))) :
    SP E (fun u ↦ optimizationOverFlows_aux_scales (c u) (N u)) := by
  have len := (optimizationOverFlows_aux_clog hn).add (Run.one E)
  refine h.fst.len.vec fun D l hi ↦ ?_
  have num := (h.fst.pull l).get (i := fun u ↦ u.2) hi
  have den := (h.snd.pull l).get (i := fun u ↦ u.2) hi
  have pos : SP D (fun u ↦ .bit (decide (0 < (c u.1).val u.2))) :=
    ((Run.zeroQ D).ltQ num).iff fun u ↦ by
      have hp : 0 < ((c u.1).den u.2 : ℚ) := by exact_mod_cast (c u.1).pos _
      rw [Fractions.val,lt_div_iff₀ hp,zero_mul]
  refine pos.both (Run.vec (len.pull l) ?_)
  intro F l' hj
  have two : SP F (fun _ ↦ .rat 2) := ((Run.oneQ F).addQ (Run.oneQ F)).congr fun _ ↦ by norm_num
  have w := (two.powQ hj).mulQ (num.pull l')
  have v := den.pull l'
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ((Run.one F).vec ?_) ((Run.one F).vec ?_)
  · intro _ l'' _
    exact (w.pull l'').congr fun _ ↦ by simp [optimizationOverFlows_aux_doubled]
  · exact fun _ l'' _ ↦ v.pull l''

private theorem optimizationOverFlows_aux_gridSP {I : Ω → FlowData}
    {P : ∀ u, TableGraph (I u).G (I u).n (I u).e (I u).k}
    (h : SP E (fun u ↦ (P u).input (I u).g)) :
    SP E (fun u ↦ optimizationOverFlows_aux_grid (I u).g (P u)) := by
  have tables := h.snd.snd.snd
  have N := ((Run.one E).add (h.snd.fst.fst.len.mul h.snd.snd.fst.fst.len)).add tables.len
  refine h.both ((optimizationOverFlows_aux_scalesSP h.snd.snd.fst.snd.snd N).both
    (tables.len.vec fun _ l hj ↦ ?_))
  exact optimizationOverFlows_aux_scalesSP ((tables.pull l).get (i := fun u ↦ u.2) hj).snd.snd
    (N.pull l)

end

/-! ### Forming the capped input -/

private theorem optimizationOverFlows_aux_rank (S : Finset (Fin n)) (i : Fin S.card)
    (x : Fin n) :
    x = S.orderEmbOfFin rfl i ↔ x ∈ S ∧ (S.filter fun a ↦ a < x).card = i.val := by
  let f := S.orderEmbOfFin rfl
  have get {a} (h : a ∈ S) : ∃ j, f j = a := by
    change a ∈ Set.range (S.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact h
  have rank (j : Fin S.card) : (S.filter fun a ↦ a < f j).card = j.val := by
    have eq : S.filter (fun a ↦ a < f j) = (Iio j).map f.toEmbedding := by
      ext a
      constructor
      · intro h
        obtain ⟨ha,hi⟩ := mem_filter.mp h
        obtain ⟨u,rfl⟩ := get ha
        exact mem_map.mpr ⟨u,mem_Iio.mpr (f.lt_iff_lt.mp hi),rfl⟩
      · intro h
        obtain ⟨u,hu,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl u,f.strictMono (mem_Iio.mp hu)⟩
    rw [eq,card_map,Fin.card_Iio]
  constructor
  · rintro rfl
    exact ⟨S.orderEmbOfFin_mem rfl i,rank i⟩
  · rintro ⟨ha,h⟩
    obtain ⟨j,rfl⟩ := get ha
    rw [rank] at h
    exact congrArg f (Fin.ext h)

section

variable {Ω : Type*} {E : Env Ω}

private theorem optimizationOverFlows_aux_select {s : Ω → ℕ}
    {S : ∀ u, Finset (Fin (s u))} {i : ∀ u, Fin (S u).card}
    (hs : SP E (fun u ↦ .mask (S u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .idx ((S u).orderEmbOfFin rfl (i u))) := by
  let R := fun u (a : Fin (s u)) ↦ a = (S u).orderEmbOfFin rfl (i u)
  have h (u) : ∃ a, R u a := ⟨_,rfl⟩
  refine (hs.len.selectIndex (R := R) h ?_).congr fun u ↦ ?_
  · intro D l ha
    have hk : SP D (fun u ↦ .mask ((S u.1).filter fun b ↦ b < u.2)) := by
      refine (hs.pull l).len.mask fun _ l' hb ↦ ?_
      exact ((((hs.pull l).pull l').mem hb).conj (hb.lt (ha.pull l'))).iff
        fun _ ↦ by rw [mem_filter]; rfl
    exact (((hs.pull l).mem ha).conj (hk.card.eq (hi.pull l))).iff
      fun _ ↦ (optimizationOverFlows_aux_rank _ _ _).symm
  · exact congrArg (fun j : Fin (s u) ↦ Value.idx j.val) (pick_spec (h u))

private theorem optimizationOverFlows_aux_mask {s : Ω → ℕ}
    {r : ∀ u, Fin (s u) → Triple} {w : ∀ u, Fin (s u) → Value} {a : Ω → ℕ}
    (h : SP E (fun u ↦ .vec (s u) fun i ↦ .pair (.integerVector (r u i)) (w u i)))
    (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .mask (univ.filter fun i : Fin (s u) ↦ ∀ j, ((r u i) j).natAbs ≤ a u)) := by
  refine h.len.mask fun D l hi ↦ ?_
  have row := ((h.pull l).get (i := fun u ↦ u.2) hi).fst
  have good := (Run.const D 3).all (R := fun u j ↦ (r u.1 u.2 j).natAbs ≤ a u.1) ?_
  · exact good.iff fun _ ↦ by simp
  · intro _ l' hj
    have x := (row.pull l').get (i := fun u ↦ u.2) hj
    have y := (ha.pull l).pull l'
    refine ((y.negQ.leQ x).conj (x.leQ y)).iff fun _ ↦ ?_
    rw [← abs_le]
    exact (show ∀ (z : ℤ) (b : ℕ), |(z : ℚ)| ≤ (b : ℚ) ↔ z.natAbs ≤ b from
      fun z b ↦ by rw [← Int.cast_abs,← Int.natCast_natAbs]; norm_cast) _ _

private theorem optimizationOverFlows_aux_filter {s : Ω → ℕ}
    {S : ∀ u, Finset (Fin (s u))} {w : ∀ u, Fin (s u) → Value}
    (hs : SP E (fun u ↦ .mask (S u))) (v : SP E (fun u ↦ .vec (s u) (w u))) :
    SP E (fun u ↦ .vec (S u).card fun i ↦ w u ((S u).orderEmbOfFin rfl i)) :=
  hs.card.vec fun _ l hi ↦
    (v.pull l).get (i := fun u ↦ (S u.1).orderEmbOfFin rfl u.2)
      (optimizationOverFlows_aux_select (i := fun u ↦ u.2) (hs.pull l) hi)

variable {I : Ω → FlowData}

private theorem optimizationOverFlows_aux_capSP
    (h : SP E (fun u ↦ (I u).P.input (I u).g))
    (hr : ∀ u, Residual (I u).P (Fintype.card (I u).G)) :
    SP E (fun u ↦ (optimizationOverFlows_aux_trim (hr u)).input (I u).g) := by
  have cap := (h.snd.fst.fst.len.sub (Run.one E)).castQ
  have arcs := h.snd.snd.fst
  have bounds := arcs.snd.fst
  have upper : SP E (fun u ↦ .integerVector
      (cappedUpper (I u).P.hi (Fintype.card (I u).G))) := by
    refine bounds.snd.len.vec fun _ l hi ↦ ?_
    have x := (bounds.snd.pull l).get (i := fun u ↦ u.2) hi
    exact (x.minQ (cap.pull l)).congr fun _ ↦ by simp [cappedUpper]
  have tables := h.snd.snd.snd
  have kept : SP E (fun u ↦ .vec (I u).k fun j ↦
      (optimizationOverFlows_aux_trim (hr u)).tableInput (I u).g j) := by
    refine tables.len.vec fun D l hj ↦ ?_
    have t := (tables.pull l).get (i := fun u ↦ u.2) hj
    have mask := optimizationOverFlows_aux_mask t.snd.fst (cap.pull l)
    exact t.fst.both ((optimizationOverFlows_aux_filter mask t.snd.fst).both
      ((optimizationOverFlows_aux_filter mask t.snd.snd.fst).both
        (optimizationOverFlows_aux_filter mask t.snd.snd.snd)))
  exact h.fst.both (h.snd.fst.both
    ((arcs.fst.both ((bounds.fst.both upper).both arcs.snd.snd)).both kept))

end

open Certificates in
private theorem optimizationOverFlows_aux_capAct {Ω : Type 1} (E : Env Ω) (I : Ω → FlowData)
    (he : E.src = fun u ↦ (I u).P.input (I u).g)
    (hs : ∀ u, E.oracle u = silent)
    (hr : ∀ u, Residual (I u).P (Fintype.card (I u).G)) :
    Act E (fun u ↦ optimizationOverFlows_aux_grid (I u).g (optimizationOverFlows_aux_trim (hr u))) := by
  have arg {U : Type 1} (D : Env U) (j : U → Ω)
      (eq : D.src = fun u ↦ (I (j u)).P.input (I (j u)).g) :
      Act D (fun u ↦ (I (j u)).P.input (I (j u)).g) := Act.arg D eq
  have reads {U : Type 1} (D : Env U) (j : U → Ω)
      (eq : D.src = fun u ↦ (I (j u)).P.input (I (j u)).g) :
      SP D (fun u ↦ optimizationOverFlows_aux_grid (I (j u)).g
        (optimizationOverFlows_aux_trim (hr (j u)))) :=
    optimizationOverFlows_aux_gridSP (I := I ∘ j) (P := fun u ↦ optimizationOverFlows_aux_trim (hr (j u)))
      (optimizationOverFlows_aux_capSP (I := I ∘ j) (eq ▸ Run.arg D) (fun u ↦ hr (j u)))
  have h := arg E id he
  apply h.snd.snd.fst.fst.len.byZero
  · let D := E.on fun u ↦ (I u).e = 0
    have he' : D.src = fun u ↦ (I u.val).P.input (I u.val).g := funext fun u ↦ congrFun he u.val
    have h' := arg D Subtype.val he'
    apply h'.snd.snd.snd.len.byZero
    · let Z := D.on fun u ↦ (I u.val).k = 0
      have he'' : Z.src = fun u ↦ (I u.val.val).P.input (I u.val.val).g :=
        funext fun u ↦ congrFun he u.val.val
      have h'' := arg Z (fun u ↦ u.val.val) he''
      suffices eq : (fun u : {u : {x // (I x).e = 0} // (I u.val).k = 0} ↦
          optimizationOverFlows_aux_grid (I u.val.val).g (optimizationOverFlows_aux_trim (hr u.val.val))) =
          (fun u ↦ Value.pair ((I u.val.val).P.input (I u.val.val).g)
            (.pair (.vec (I u.val.val).e fun i ↦ .endpoints
              ((I u.val.val).P.D.tail i,(I u.val.val).P.D.head i))
              (.vec (I u.val.val).k ((I u.val.val).P.tableInput (I u.val.val).g)))) by
        rw [eq]
        exact h''.pair (h''.snd.snd.fst.fst.pair h''.snd.snd.snd)
      funext u
      have ep : ∀ i : Fin (I u.val.val).e, False := fun i ↦ Nat.not_lt_zero i.val (i.isLt.trans_eq u.val.property)
      have kp : ∀ i : Fin (I u.val.val).k, False := fun i ↦ Nat.not_lt_zero i.val (i.isLt.trans_eq u.property)
      have upper : cappedUpper (I u.val.val).P.hi (Fintype.card (I u.val.val).G) =
          (I u.val.val).P.hi := funext fun i ↦ (ep i).elim
      have tables : (optimizationOverFlows_aux_trim (hr u.val.val)).tableInput (I u.val.val).g =
          (I u.val.val).P.tableInput (I u.val.val).g := funext fun i ↦ (kp i).elim
      unfold optimizationOverFlows_aux_grid
      refine congrArg₂ Value.pair ?_ (congrArg₂ Value.pair ?_ ?_)
      · unfold TableGraph.input
        rw [tables]
        simp only [optimizationOverFlows_aux_trim,upper]
      · exact congrArg (Value.vec _) (funext fun i ↦ (ep i).elim)
      · exact congrArg (Value.vec _) (funext fun i ↦ (kp i).elim)
    · let Z := D.on fun u ↦ ¬(I u.val).k = 0
      let j := fun u : {u : {x // (I x).e = 0} // ¬(I u.val).k = 0} ↦ u.val.val
      have hj : Z.src = fun u ↦ (I (j u)).P.input (I (j u)).g := funext fun u ↦ congrFun he (j u)
      have h'' := arg Z j hj
      let first := fun u ↦ (⟨0,Nat.pos_of_ne_zero u.property⟩ : Fin (I (j u)).k)
      have zero : Act Z (fun _ ↦ .idx 0) := (h''.fst.pair h''.fst).reg .sub .sub
        (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval])
      have row : Act Z (fun u ↦ (I (j u)).P.tableInput (I (j u)).g (first u)) :=
        (h''.snd.snd.snd.pair zero).reg .get .get
          (fun u ↦ by simp [WithLiterals.Prim.eval,first]; exact Nat.pos_of_ne_zero u.property)
          (fun u ↦ by simp [Prim.eval,first]; exact Nat.pos_of_ne_zero u.property)
      exact Act.begin (fun u ↦ hs (j u)) (hj.symm ▸ h'') row.snd.snd
        (fun u ↦ ((I (j u)).P.table (first u)).nonempty) (reads Z j hj)
  · let D := E.on fun u ↦ ¬(I u).e = 0
    have he' : D.src = fun u ↦ (I u.val).P.input (I u.val).g := funext fun u ↦ congrFun he u.val
    have h' := arg D Subtype.val he'
    exact Act.begin (fun u ↦ hs u.val) (he'.symm ▸ h') h'.snd.snd.fst.snd.snd
      (fun u ↦ Nat.pos_of_ne_zero u.property) (reads D Subtype.val he')

open Certificates in
theorem optimizationOverFlows_aux_capProgram :
    ∃ (p : ICode) (a b : ℕ), ∀ (G : Type) [AddCommGroup G] [Fintype G] {n e k : ℕ}
      (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k) (h : Residual P (Fintype.card G)),
      Runs p a b (P.input g).words (P.input g)
        (fun out ↦ out = optimizationOverFlows_aux_grid g (optimizationOverFlows_aux_trim h)) := by
  let Ω := {i : FlowData // Residual i.P (Fintype.card i.G)}
  let src := fun i : Ω ↦ i.val.P.input i.val.g
  let E := make (fun u ↦ (src u).words) src Small.base
  have h := optimizationOverFlows_aux_capAct E (fun u ↦ u.val) rfl (fun _ ↦ rfl) (fun u ↦ u.property)
  obtain ⟨p,a,b,hp⟩ := h.finish
    (accept := fun (i : Ω) y ↦ y = optimizationOverFlows_aux_grid i.val.g (optimizationOverFlows_aux_trim i.property))
    (fun _ ↦ rfl)
  refine ⟨p,a,b,?_⟩
  intro G _ _ n e k g P hr
  exact hp ⟨⟨G,n,e,k,g,P,0⟩,hr⟩

theorem optimizationOverFlows_aux_dimensions (h : Residual P m) :
    (optimizationOverFlows_aux_trim h).dimensions ≤ P.dimensions := by
  unfold TableGraph.dimensions
  refine Nat.add_le_add_left (sum_le_sum fun j _ ↦ card_le_card ?_) _
  intro q hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact mem_image.mpr ⟨_,mem_univ ((optimizationOverFlows_aux_keep P m j).orderEmbOfFin rfl i),rfl⟩

private theorem optimizationOverFlows_aux_runCapped
    {cap scan sub : ICode} {a b d f coeff l : ℕ} {g : Fin (Fintype.card G) ≃ G}
    (hr : Residual P (Fintype.card G)) (ih : SmallerGroups sub (Fintype.card G) l l)
    (hcap : Runs cap a b (P.input g).words (P.input g)
      (fun out ↦ out = optimizationOverFlows_aux_grid g (optimizationOverFlows_aux_trim hr)))
    (hscan : let R := optimizationOverFlows_aux_trim hr
             Runs scan d f R.dimensions (optimizationOverFlows_aux_grid g R)
               (MinimumFlow g R (optimizationOverFlows_aux_candidates sub g R)) coeff) :
    Runs (.comp cap scan) (a+d+1) (b+(b+2)*f) (P.dimensions+(P.input g).words)
      (P.input g) (FlowOptimum g P 0) (coeff+2) := by
  let x := P.input g
  let R := optimizationOverFlows_aux_trim hr
  let N := P.dimensions+x.words+2
  let W := P.dimensions+x.words+x.width+2
  obtain ⟨t,_,ht,_,tt,tb,rfl⟩ := hcap
  obtain ⟨s,y,hs,_,st,sb,ok⟩ := hscan
  obtain ⟨hR,hd,hu,hj⟩ := optimizationOverFlows_aux_cap hr
  have hn : R.dimensions ≤ P.dimensions := optimizationOverFlows_aux_dimensions hr
  have hmin := optimizationOverFlows_aux_result ih hr
    (show optimizationOverFlows_aux_selection sub g P y from ⟨R,hd,hu,hj,ok⟩)
  have run := IExec.comp ht hs
  refine ⟨_,_,run,(Seed.Integral.noCalls run).1,?_,?_,hmin⟩
  · have np : 0 < N := by unfold N; omega
    have h₁ : t.time ≤ N^(a+d+1) := tt.trans (by
      rw [one_mul]
      exact (Nat.pow_le_pow_left (by unfold N x; omega) a).trans (Nat.pow_le_pow_right np (by omega)))
    have h₂ : s.time ≤ coeff * N^(a+d+1) := st.trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by change R.dimensions+2 ≤ N; unfold N; omega) d).trans
        (Nat.pow_le_pow_right np (by omega))))
    have := Nat.one_le_pow (a+d+1) N np
    change t.time + s.time + 1 ≤ (coeff+2)*N^(a+d+1)
    rw [add_mul]
    omega
  · have wp : 2 ≤ W := by unfold W; omega
    have h₁ : t.bits ≤ W^b := tb.trans (by rw [one_mul]; apply Nat.pow_le_pow_left; unfold W x; omega)
    have h₂ : R.dimensions+(optimizationOverFlows_aux_grid g R).width+2 ≤ W^(b+2) := by
      have one : 1 ≤ W^b := Nat.one_le_pow _ _ (by omega)
      have le : W ≤ W^b * W := Nat.le_mul_of_pos_left _ one
      have le' : W^b ≤ W^b * W := Nat.le_mul_of_pos_right _ (by omega)
      have lim : (optimizationOverFlows_aux_grid g R).width ≤ W^b := (Seed.Euclidean.integer_sized ht).2.2.2.2.trans h₁
      have head : R.dimensions+2 ≤ W := by unfold W; omega
      rw [pow_add,pow_two,← mul_assoc]
      exact le_trans (by omega : _ ≤ W^b * W * 2) (Nat.mul_le_mul_left _ wp)
    apply max_le
    · exact h₁.trans (le_trans (Nat.pow_le_pow_right (by omega : 0 < W)
        (Nat.le_add_right b ((b+2)*f))) (Nat.le_mul_of_pos_left _ (by omega)))
    · exact sb.trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left h₂ f).trans
        (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega : 0 < W) (Nat.le_add_left _ _))))

/-! ### Choosing a cheapest verified candidate -/

structure optimizationOverFlows_aux_batch where
  m : ℕ
  pos : 0 < m
  rows : Fin m → Value
  r : ℕ
  val : Fin r → Value
  fee : Fin r → ℚ

local notation "BatchData" => optimizationOverFlows_aux_batch

def optimizationOverFlows_aux_records (s : BatchData) :=
  Value.pair (.vec s.m s.rows) (.vec s.r fun i ↦ .pair (s.val i) (.rat (s.fee i)))

def optimizationOverFlows_aux_least (s : BatchData) (z : Value) :=
  (s.r = 0 ∧ z = noResult) ∨
    ∃ i, z = withResult (s.val i) ∧ ∀ j, s.fee i ≤ s.fee j

open Certificates in
theorem optimizationOverFlows_aux_pickProgram :
    ∃ (p : ICode) (a b : ℕ), ∀ s,
      let x := optimizationOverFlows_aux_records s
      Runs p a b x.words x (optimizationOverFlows_aux_least s) := by
  let src := optimizationOverFlows_aux_records
  let E := make (fun s ↦ (src s).words) src Small.base
  have input : Act E (fun s ↦ optimizationOverFlows_aux_records s) := Act.arg E rfl
  obtain ⟨_,table⟩ := input.fst
  obtain ⟨_,same⟩ := input
  have pad := same.pair (table.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ u.pos) pad.out)
  let best := fun (s : BatchData) (i : Fin s.r) ↦ ∀ j, s.fee i ≤ s.fee j
  have find (s : BatchData) (h : ¬s.r = 0) : ∃ i, best s i := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ s.fee ⟨⟨0,Nat.pos_of_ne_zero h⟩,mem_univ _⟩
    exact ⟨i,fun j ↦ hi _ (mem_univ j)⟩
  let answer := fun (s : BatchData) ↦
    if h : s.r = 0 then noResult else withResult (s.val (pick (find s h)))
  have a : Seed.SP E (fun s ↦ optimizationOverFlows_aux_records s) := Seed.Run.arg E
  have value : Seed.SP E answer := by
    refine (a.snd.len.eq (Seed.Run.zero E)).branch ?_ ?_
    · let D := E.on fun s ↦ s.r = 0
      exact ((Seed.Run.no D).both (Seed.Run.no D)).congr fun i ↦ by
        simp only [answer,dite_eq_left i.property,noResult]
    · let U := {s : BatchData // ¬s.r = 0}
      let D := E.on fun s ↦ ¬s.r = 0
      have data := a.snd.pull (Seed.liftOn E fun s ↦ ¬s.r = 0)
      have idx := data.len.selectIndex (R := fun (i : U) ↦ best i.val) (fun (i : U) ↦ find i.val i.property) ?_
      · exact ((Seed.Run.yes D).both
          ((data.get (i := fun u ↦ pick (find u.val u.property)) idx).fst)).congr fun i ↦ by
          simp only [answer,dite_eq_right i.property,withResult]
      · intro F l' hi
        have f := (data.pull l')
        have cost := (f.get (i := fun u ↦ u.2) hi).snd
        refine f.len.all (R := fun u j ↦ u.1.val.fee u.2 ≤ u.1.val.fee j) ?_
        intro _ l'' hj
        exact (cost.pull l'').leQ (((f.pull l'').get (i := fun u ↦ u.2) hj).snd)
  obtain ⟨p,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) value
  have ans : Act E answer := ⟨_,((init.comp init.out.first).pair same).comp run⟩
  refine ans.finish (accept := optimizationOverFlows_aux_least) ?_
  intro s
  unfold answer
  split
  · next h => exact .inl ⟨h,rfl⟩
  · next h => exact .inr ⟨_,rfl,pick_spec (find s h)⟩

def optimizationOverFlows_aux_batchOf (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    {r : ℕ} (A : Fin r → TableAssignment G e k) : BatchData :=
  ⟨Fintype.card G,Fintype.card_pos,
    fun i ↦ .vec (Fintype.card G) fun j ↦ .groupIndex g (g i + g j),
    r,fun i ↦ flowOutput g (A i),fun i ↦ P.cost (A i)⟩

/-- The list may omit duplicates and dominated candidates. The first condition
on its entries supplies soundness. The second makes taking a minimum over
the list equivalent to taking a minimum over the successful trials. -/
def optimizationOverFlows_aux_enumerated (sub : ICode) (g : Fin (Fintype.card G) ≃ G)
    (P : TableGraph G n e k) (out : Value) :=
  ∃ (r : ℕ) (A : Fin r → TableAssignment G e k),
    out = optimizationOverFlows_aux_records (optimizationOverFlows_aux_batchOf g P A) ∧
    (∀ i, optimizationOverFlows_aux_candidates sub g P (A i)) ∧
    ∀ X, optimizationOverFlows_aux_candidates sub g P X → ∃ i, P.cost (A i) ≤ P.cost X

private theorem optimizationOverFlows_aux_pickCorrect {g : Fin (Fintype.card G) ≃ G}
    {r : ℕ} {A : Fin r → TableAssignment G e k} {sub : ICode} {y : Value}
    (good : ∀ i, optimizationOverFlows_aux_candidates sub g P (A i))
    (covers : ∀ X, optimizationOverFlows_aux_candidates sub g P X →
      ∃ i, P.cost (A i) ≤ P.cost X)
    (least : optimizationOverFlows_aux_least (optimizationOverFlows_aux_batchOf g P A) y) :
    MinimumFlow g P (optimizationOverFlows_aux_candidates sub g P) y := by
  rcases least with ⟨empty,eq⟩|⟨i,eq,lo⟩
  · refine .inl ⟨eq,fun X hx ↦ ?_⟩
    obtain ⟨i,_⟩ := covers X hx
    exact Nat.not_lt_zero _ (i.isLt.trans_eq empty)
  · refine .inr ⟨A i,eq,good i,fun X hx ↦ ?_⟩
    obtain ⟨j,hj⟩ := covers X hx
    exact (lo j).trans hj

private theorem optimizationOverFlows_aux_post {p q : ICode}
    {pre post : Value → Prop} {s d b a f C : ℕ} {x : Value}
    (hp : Runs p d b s x pre C)
    (hq : ∀ y, pre y → Runs q a f y.words y post) :
    let D := 1+a+f+d+b
    let r := D*D*D*4
    Runs (.comp p q) r r s x post ((maj (C+1) D 1)^4) := by
  intro D r
  obtain ⟨t,y,ht,_,st,sb,hy⟩ := hp
  obtain ⟨u,z,hu,_,ut,ub,hz⟩ := hq y hy
  let K := C+1
  let N := s+2
  let W := s+x.width+2
  have hk : 1 ≤ K := Nat.succ_pos _
  have hd : 1 ≤ D := by unfold D; omega
  have hn : 2 ≤ N := by unfold N; omega
  have hw : 2 ≤ W := by unfold W; omega
  have tm := optimizationOverFlows_aux_between hk hd hn
  have bm := optimizationOverFlows_aux_between hk hd hw
  have tt := optimizationOverFlows_aux_charge1 hn (show C ≤ K from Nat.le_succ C) (show d ≤ D by unfold D; omega) st
  have tb := optimizationOverFlows_aux_charge1 hw (show C ≤ K from Nat.le_succ C) (show b ≤ D by unfold D; omega) sb
  obtain ⟨yw,yb⟩ := (Seed.Euclidean.integer_sized ht).2.2.2
  have mono : scaleBy K D N ≤ scaleBy K D W := by
    unfold optimizationOverFlows_aux_scale
    gcongr
    unfold N W
    omega
  have u₁ := ut.trans (optimizationOverFlows_aux_charge tm.1 (by omega) hk
    (show a ≤ D by unfold D; omega))
  have u₂ := ub.trans (optimizationOverFlows_aux_charge bm.1 (by omega) hk
    (show f ≤ D by unfold D; omega))
  have h := optimizationOverFlows_aux_comp (tm.1.trans (tm.2.2.1.trans tm.2.2.2))
    (optimizationOverFlows_aux_step ht (tt.trans (tm.2.2.1.trans tm.2.2.2))
      (tb.trans (bm.2.2.1.trans bm.2.2.2)))
    (optimizationOverFlows_aux_step hu (u₁.trans tm.2.2.2) (u₂.trans bm.2.2.2))
  obtain ⟨v,hv,vt,vb⟩ := h
  have vt' : v.time ≤ (maj K D N)^4 := vt
  have vb' := vb.trans (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _)
  rw [optimizationOverFlows_aux_polynomial] at vt' vb'
  exact ⟨v,z,hv,(Seed.Integral.noCalls hv).1,vt',vb',hz⟩

/-- The enumeration receives a capped graph and its blocks of estimates.
The program `assemble scan` includes the ordinary case, residual reduction,
capping, the scan, minimum selection and recovery. It specifies the replies
to subgroup requests on strictly smaller orders. The degrees are independent
of the current group numbering and of the bounds used for those replies. -/
def optimizationOverFlows_aux_enumerate (assemble : ICode → ICode) :=
  ∃ (scan : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∃ d b, SmallerGroups (assemble scan) (Fintype.card G) d b) → ∃ C : ℕ,
      ∀ {n e k} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k),
        Capped P (Fintype.card G) →
        Runs scan (time (Fintype.card G)) (bits (Fintype.card G)) P.dimensions
          (optimizationOverFlows_aux_grid g P)
          (optimizationOverFlows_aux_enumerated (assemble scan) g P) C

private theorem optimizationOverFlows_aux_fromEnumeration {assemble : ICode → ICode}
    {p : ICode} {a b : ℕ}
    (hp : ∀ s, let x := optimizationOverFlows_aux_records s
               Runs p a b x.words x (optimizationOverFlows_aux_least s))
    (h : optimizationOverFlows_aux_enumerate (fun scan ↦ assemble (scan.comp p))) :
    optimizationOverFlows_aux_search assemble := by
  obtain ⟨scan,time,bits,ht,hb,run⟩ := h
  let D := fun m ↦ 1+a+b+time m+bits m
  have hD : Computable D := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const _) ht) hb
  let grade := fun m ↦ D m * D m * D m * 4
  have hg : Computable grade := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp hD hD) hD) (Computable.const _)
  refine ⟨scan.comp p,grade,grade,hg,hg,?_⟩
  intro G _ _ ih
  obtain ⟨C,hC⟩ := run G ih
  refine ⟨(maj (C+1) (D (Fintype.card G)) 1)^4,?_⟩
  intro n e k g P capped
  apply optimizationOverFlows_aux_post (q := p) (a := a) (f := b) (hC g P capped)
  rintro _ ⟨r,A,rfl,good,covers⟩
  obtain ⟨t,y,exec,calls,st,sb,least⟩ := hp (optimizationOverFlows_aux_batchOf g P A)
  exact ⟨_,_,exec,calls,st,sb,optimizationOverFlows_aux_pickCorrect good covers least⟩

/-! ### Bounds for a family of pending requests

The first coordinate bounds the order. The second bounds the coefficients
of all the ordinary and residual routines in the subgroup lattice. Neither
coordinate is an extra argument of the program. -/

open private residualProblem_aux_group residualProblem_aux_same cellSubroutine_aux_write
  cellSubroutine_aux_pre cellSubroutine_aux_post cellSubroutine_aux_src cellSubroutine_aux_req
  cellSubroutine_aux_ready cellSubroutine_aux_base cellSubroutine_aux_sizeParam
  cellSubroutine_aux_solver cellSubroutine_aux_Input cellSubroutine_aux_Input.mk
  partitionSubroutine_aux_Input partitionSubroutine_aux_Input.mk
  partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
  partitionSubroutine_aux_sameRun partitionSubroutine_aux_prepare partitionSubroutine_aux_distEq
  coverByPairsOfBalls_aux_lists coverByPairsOfBalls_aux_member coverByPairsOfBalls_aux_listsRun
  residualProblem_aux_boundMax residualProblem_aux_input residualProblem_aux_input.mk
  residualProblem_aux_words cellSubroutine_aux_select
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

section
local notation "Tag" => ℕ × ℕ

private def optimizationOverFlows_aux_Bound {Ω : Type*} (m : Ω → Tag) (N z : Ω → ℕ) :=
  ∃ (d : ℕ → ℕ) (C : Tag → ℕ), Computable d ∧ ∀ u, z u ≤ C (m u) * (N u + 2) ^ d (m u).1

local notation "PB" => optimizationOverFlows_aux_Bound

namespace optimizationOverFlows_aux_Bound

variable {Ω Δ : Type*} {m : Ω → Tag} {N x y z : Ω → ℕ}

private theorem mono (h : PB m N y) (le : ∀ u, x u ≤ y u) : PB m N x := by
  obtain ⟨d,C,hd,h⟩ := h
  exact ⟨d,C,hd,fun u ↦ (le u).trans (h u)⟩

private theorem enlarge (h : PB m N x) (le : ∀ u, N u ≤ y u) : PB m y x := by
  obtain ⟨d,C,hd,h⟩ := h
  exact ⟨d,C,hd,fun u ↦ (h u).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (le u) _) _))⟩

private theorem pull (h : PB m N x) (f : Δ → Ω) :
    PB (fun i ↦ m (f i)) (fun i ↦ N (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨d,C,hd,h⟩ := h
  exact ⟨d,C,hd,fun i ↦ h (f i)⟩

private theorem base : PB m N N :=
  ⟨fun _ ↦ 1,fun _ ↦ 1,.const _,fun _ ↦ by simp⟩

private theorem param (f : Tag → ℕ) : PB m N (fun u ↦ f (m u)) :=
  ⟨fun _ ↦ 0,f,.const _,fun _ ↦ by simp⟩

private theorem const (k : ℕ) : PB m N (fun _ ↦ k) := param (fun _ ↦ k)

private theorem add (h : PB m N x) (k : PB m N y) : PB m N (fun u ↦ x u + y u) := by
  obtain ⟨d,A,hd,h⟩ := h
  obtain ⟨e,B,he,k⟩ := k
  refine ⟨fun i ↦ d i + e i,fun i ↦ A i + B i,Primrec.nat_add.to_comp.comp hd he,fun u ↦ ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))))
    ((k u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))))

private theorem mul (h : PB m N x) (k : PB m N y) : PB m N (fun u ↦ x u * y u) := by
  obtain ⟨d,A,hd,h⟩ := h
  obtain ⟨e,B,he,k⟩ := k
  refine ⟨fun i ↦ d i + e i,fun i ↦ A i * B i,Primrec.nat_add.to_comp.comp hd he,fun u ↦ ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h u) (k u)

private theorem powB (h : PB m N x) (d : ℕ) : PB m N (fun u ↦ x u ^ d) := by
  induction d with
  | zero => simpa using (const (m := m) (N := N) 1)
  | succ d ih => simpa only [pow_succ] using ih.mul h

private theorem maxB (h : PB m N x) (k : PB m N y) : PB m N (fun u ↦ max (x u) (y u)) :=
  (h.add k).mono fun _ ↦ by omega

private theorem comp (h : PB m N x) (k : PB m x y) : PB m N y := by
  obtain ⟨d,A,hd,h⟩ := h.add (.const 2)
  obtain ⟨e,B,he,k⟩ := k
  refine ⟨fun i ↦ d i * e i,fun i ↦ B i * A i ^ e i.1,
    Primrec.nat_mul.to_comp.comp hd he,fun u ↦ ?_⟩
  rw [pow_mul,mul_assoc,← mul_pow]
  exact (k u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h u) _))

private theorem ofTime (h : Time N x) : PB m N x := by
  obtain ⟨d,hd⟩ := h.bound
  exact ⟨fun _ ↦ d,fun _ ↦ 1,.const _,fun u ↦ by simpa using hd u⟩

private theorem casesB {P : Ω → Prop}
    (a : PB (fun u : {i // P i} ↦ m u.1) (fun u ↦ N u.1) (fun u ↦ z u.1))
    (b : PB (fun u : {i // ¬ P i} ↦ m u.1) (fun u ↦ N u.1) (fun u ↦ z u.1)) :
    PB m N z := by
  obtain ⟨d,A,hd,h⟩ := a
  obtain ⟨e,B,he,k⟩ := b
  refine ⟨fun i ↦ d i + e i,fun i ↦ A i + B i,Primrec.nat_add.to_comp.comp hd he,fun u ↦ ?_⟩
  by_cases hu : P u
  · exact (h ⟨u,hu⟩).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))
  exact (k ⟨u,hu⟩).trans (Nat.mul_le_mul (Nat.le_add_left ..)
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)))

end optimizationOverFlows_aux_Bound

private def optimizationOverFlows_aux_Fast {Ω : Type*} (m : Ω → Tag) (x y : Ω → Value) :=
  ∃ (p : WithLiterals.ICode) (t : Ω → Cost), (∀ u, WithLiterals.IExec p (x u) (t u) (y u)) ∧
    PB m (fun u ↦ (x u).words) (fun u ↦ (t u).time) ∧
    PB m (fun u ↦ (x u).words + (x u).width) (fun u ↦ (t u).bits)

local notation "Fast" => optimizationOverFlows_aux_Fast

private def optimizationOverFlows_aux_env {Ω : Type*} (x : Ω → Value) :=
  Certificates.make (fun u ↦ (x u).words) x Small.base

local notation "envOf" => optimizationOverFlows_aux_env

namespace optimizationOverFlows_aux_Fast

open optimizationOverFlows_aux_Bound

variable {Ω Δ : Type*} {m : Ω → Tag} {x y z : Ω → Value}

private theorem ofISP (h : ISP (envOf x) y) : Fast m x y := by
  obtain ⟨p,t,h,ht,e,hb⟩ := h
  exact ⟨p,t,h,ofTime ht,fun _ ↦ e,fun _ ↦ 1,.const _,fun u ↦
    by rw [one_mul]; exact hb u (x u).width le_rfl⟩

private theorem ofSP (h : SP (envOf x) y) : Fast m x y := ofISP (h.integer (fun _ ↦ rfl))

private theorem arg : Fast m x x := ofSP (Run.arg _)

private theorem pull (h : Fast m x y) (f : Δ → Ω) :
    Fast (fun u ↦ m (f u)) (fun u ↦ x (f u)) (fun u ↦ y (f u)) := by
  obtain ⟨p,t,h,ht,hb⟩ := h
  exact ⟨p,t ∘ f,fun u ↦ h (f u),ht.pull f,hb.pull f⟩

private theorem congr (h : Fast m x y) (e : ∀ u, y u = z u) : Fast m x z := funext e ▸ h

private theorem pair (h : Fast m x y) (k : Fast m x z) :
    Fast m x (fun u ↦ .pair (y u) (z u)) := by
  obtain ⟨p,t,h,ht,hb⟩ := h
  obtain ⟨q,r,k,kt,kb⟩ := k
  exact ⟨.pair p q,fun u ↦ (t u).join (r u),fun u ↦ .pair (h u) (k u),
    (ht.add kt).add (.const 1),hb.maxB kb⟩

private theorem comp (h : Fast m x y) (k : Fast m y z) : Fast m x z := by
  obtain ⟨p,t,h,ht,hb⟩ := h
  obtain ⟨q,r,k,kt,kb⟩ := k
  have w := ht.mono fun i ↦ (h i).sized.2.2.2.1
  have b := hb.mono fun i ↦ (h i).sized.2.2.2.2
  exact ⟨.comp p q,fun u ↦ (t u).join (r u),fun u ↦ .comp (h u) (k u),
    (ht.add (w.comp kt)).add (.const 1),
    hb.maxB (((w.enlarge fun _ ↦ Nat.le_add_right ..).add b).comp kb)⟩

private theorem post (h : Fast m x y) (k : SP (envOf y) z) : Fast m x z := h.comp (ofSP k)

private theorem fst (h : Fast m x (fun i ↦ .pair (y i) (z i))) : Fast m x y :=
  h.post (Run.arg _).fst

private theorem snd (h : Fast m x (fun i ↦ .pair (y i) (z i))) : Fast m x z :=
  h.post (Run.arg _).snd

private theorem branch {P : Ω → Prop} [DecidablePred P]
    (h : Fast m x (fun u ↦ .bit (decide (P u))))
    (yes : Fast (fun u : {i // P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1))
    (no : Fast (fun u : {i // ¬ P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1)) :
    Fast m x y := by
  obtain ⟨p,s,hs,ht,hb⟩ := h
  obtain ⟨q,b,hf,bt,bw⟩ := yes
  obtain ⟨r,c,hg,ct,cw⟩ := no
  let d := fun u ↦ if t : P u then b ⟨u,t⟩ else c ⟨u,t⟩
  have db : (fun u : {u // P u} ↦ d u.1) = b := by funext u; simp [d,u.2]
  have dc : (fun u : {u // ¬ P u} ↦ d u.1) = c := by funext u; simp [d,u.2]
  refine ⟨.branch p q r,fun u ↦ (s u).join (d u),?_,
    (ht.add (y := fun u ↦ (d u).time) (casesB (P := P) ?_ ?_)).add (.const 1),
    hb.maxB (y := fun u ↦ (d u).bits) (casesB (P := P) ?_ ?_)⟩
  · intro u
    dsimp only
    have hh := hs u
    dsimp only at hh
    by_cases hu : P u
    · rw [decide_eq_true hu] at hh
      rw [show d u = _ from congrFun db ⟨u,hu⟩]
      exact .branchT hh (hf ⟨u,hu⟩)
    rw [decide_eq_false hu] at hh
    rw [show d u = _ from congrFun dc ⟨u,hu⟩]
    exact .branchF hh (hg ⟨u,hu⟩)
  · rw [← db] at bt; exact bt
  · rw [← dc] at ct; exact ct
  · rw [← db] at bw; exact bw
  · rw [← dc] at cw; exact cw

end optimizationOverFlows_aux_Fast

namespace optimizationOverFlows_aux_Fast
open optimizationOverFlows_aux_Bound
variable {Ω Δ : Type*} {m l : Ω → Tag} {x y z : Ω → Value} {N n : Ω → ℕ}

private theorem rebase (h : Fast m x y) (le : ∀ u, (m u).1 ≤ (l u).1)
    (eq : ∀ u, (m u).2 ≤ (l u).2) : Fast l x y := by
  have up {v s} (a : PB m s v) : PB l s v := by
    obtain ⟨d,C,hd,b⟩ := a
    obtain ⟨D,hD,e⟩ := residualProblem_aux_boundMax d hd
    refine ⟨D,fun t ↦ ((range (t.1+1)) ×ˢ (range (t.2+1))).sup C,hD,fun u ↦
      (b u).trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) (e _ _ (le u))))⟩
    exact le_sup (f := C) (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le u)),
      mem_range.mpr (Nat.lt_succ_of_le (eq u))⟩)
  obtain ⟨p,t,a,b,c⟩ := h
  exact ⟨p,t,a,up b,up c⟩

private theorem call {p : ICode} {d e : ℕ → ℕ} {C : Ω → ℕ} {P : Ω → Value → Prop}
    (hd : Computable d) (he : Computable e)
    (hc : PB m (fun u ↦ (x u).words) C)
    (size : PB m (fun u ↦ (x u).words) N)
    (h : ∀ u, Runs p (d (m u).1) (e (m u).1) (N u) (x u) (P u) (C u)) :
    ∃ y, Fast m x y ∧ ∀ u, P u (y u) := by
  choose t y run _ ht hb ok using h
  choose a ha ta ba using fun u ↦ LiteralLift.ofZ (run u)
  have w : PB m (fun u ↦ (x u).words + (x u).width) (fun u ↦ N u + (x u).width) :=
    (size.enlarge fun _ ↦ Nat.le_add_right ..).add
      (base.mono fun _ ↦ Nat.le_add_left ..)
  have tt := hc.mul (size.comp (y := fun u ↦ (N u+2)^d (m u).1)
    ⟨d,fun _ ↦ 1,hd,fun _ ↦ by simp⟩)
  have bb := (hc.enlarge (fun _ ↦ Nat.le_add_right ..)).mul
    (w.comp (y := fun u ↦ (N u+(x u).width+2)^e (m u).1) ⟨e,fun _ ↦ 1,he,fun _ ↦ by simp⟩)
  exact ⟨y,⟨_,a,ha,tt.mono (fun i ↦ (ta i).trans (ht i)),
    bb.mono (fun i ↦ (ba i).trans (hb i))⟩,ok⟩

private theorem applyCode {p : ICode} {d b : ℕ}
    (size : PB m (fun u ↦ (x u).words) N)
    (h : ∀ u, Runs p d b (N u) (x u) (· = y u)) : Fast m x y := by
  obtain ⟨_,run,e⟩ := call (.const d) (.const b) (.const 1) size h
  exact run.congr e

private theorem padded {P : Ω → ℕ} (size : PB m (fun u ↦ (x u).words) P)
    (h : SP (Certificates.make (fun u ↦ (x u).words + P u) x
      (Small.base.mono fun _ ↦ Nat.le_add_right ..)) y) : Fast m x y := by
  obtain ⟨p,t,ht,hw,e,hb⟩ := h.integer (fun _ ↦ rfl)
  have dim := base.add size
  have bits := (dim.enlarge (fun _ ↦ Nat.le_add_right ..)).add
    (base.mono (x := fun u ↦ (x u).width) fun _ ↦ Nat.le_add_left ..)
  exact ⟨p,t,ht,dim.comp (ofTime hw),bits.comp
    ⟨fun _ ↦ e,fun _ ↦ 1,.const _,fun u ↦ by rw [one_mul]; exact hb u (x u).width le_rfl⟩⟩

private theorem many {c : Steps n → Cost} {W : Ω → ℕ}
    (hn : PB m N n)
    (ht : PB (fun i : Steps n ↦ m i.1) (fun i ↦ N i.1) (fun i ↦ (c i).time))
    (hb : PB (fun i : Steps n ↦ m i.1) (fun i ↦ W i.1) (fun i ↦ (c i).bits)) :
    PB m N (fun u ↦ (Cost.many (fun j ↦ c ⟨u,j⟩)).time) ∧
    PB m W (fun u ↦ (Cost.many (fun j ↦ c ⟨u,j⟩)).bits) := by
  constructor
  · obtain ⟨d,C,hd,h⟩ := ht
    have hw : PB m N (fun u ↦ C (m u) * (N u + 2)^d (m u).1) :=
      ⟨d,C,hd,fun _ ↦ le_rfl⟩
    refine ((hn.mul hw).mono (x := fun u ↦ ∑ i, (c ⟨u,i⟩).time) (fun u ↦ ?_)).add
      ((hn.add (.const 1)).powB 2)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) fun i : Fin (n u) ↦ fun _ ↦ h ⟨u,i⟩
  obtain ⟨e,C,he,h⟩ := hb
  exact ⟨e,C,he,fun u ↦ Finset.sup_le (s := univ) fun i _ ↦ h ⟨u,i⟩⟩

private theorem tab {f : ∀ u, Fin (n u) → Value}
    (h : Fast m x (fun u ↦ .idx (n u)))
    (k : Fast (fun i : Steps n ↦ m i.1) (fun i ↦ .pair (x i.1) (.idx i.2.val))
      (fun i ↦ f i.1 i.2)) : Fast m x (fun u ↦ .vec _ (f u)) := by
  obtain ⟨p,a,ha,t,w⟩ := h
  obtain ⟨q,c,hc,ct,cw⟩ := k
  let R := fun i : Steps n ↦ Value.pair (x i.1) (.idx i.2.val)
  have hn := t.mono (x := n) fun i ↦ (Nat.le_succ _).trans (ha i).sized.2.2.2.1
  have r := (((base.add hn).add (.const 2)).pull (Sigma.fst : Steps n → Ω)).mono
    (x := fun i ↦ (R i).words) fun i ↦ by simp only [R,Value.words]; have := i.2.isLt; omega
  have b := ((r.enlarge (y := fun i ↦ (x i.1).words + (x i.1).width) (fun _ ↦ Nat.le_add_right ..)).add
    (base.mono (x := fun i ↦ (R i).width) fun _ ↦ by simp [R,Value.width]))
  obtain ⟨tt,bb⟩ := many (W := fun u ↦ (x u).words + (x u).width) hn (r.comp ct) (b.comp cw)
  exact ⟨.tab p q,_,fun u ↦ .tab (ha u) (fun i ↦ hc ⟨u,i⟩),
    (t.add tt).add (.const 1),w.maxB bb⟩

private theorem map {f g : ∀ u, Fin (n u) → Value}
    (k : Fast (fun i : Steps n ↦ m i.1) (fun i ↦ f i.1 i.2) (fun i ↦ g i.1 i.2)) :
    Fast m (fun u ↦ .vec _ (f u)) (fun u ↦ .vec _ (g u)) :=
  tab (ofSP (Run.arg _).len) ((ofSP ((Run.arg _).fst.get (i := fun i ↦ i.2)
    (Run.arg _).snd)).comp k)

private theorem byCases {C : Ω → Prop} [DecidablePred C] {P : Ω → Value → Prop}
    (h : Fast m x (fun u ↦ .bit (decide (C u))))
    (yes : ∃ z, Fast (fun u : Subtype C ↦ m u.1) (fun u ↦ x u.1) z ∧ ∀ u, P u.1 (z u))
    (no : ∃ z, Fast (fun u : {u // ¬C u} ↦ m u.1) (fun u ↦ x u.1) z ∧ ∀ u, P u.1 (z u)) :
    ∃ z, Fast m x z ∧ ∀ u, P u (z u) := by
  obtain ⟨a,ha,va⟩ := yes
  obtain ⟨b,hb,vb⟩ := no
  refine ⟨fun i ↦ if hi : C i then a ⟨i,hi⟩ else b ⟨i,hi⟩,h.branch ?_ ?_,?_⟩
  · exact ha.congr fun i ↦ by simp only [dite_eq_left i.2]
  · exact hb.congr fun i ↦ by simp only [dite_eq_right i.2]
  intro i
  dsimp only
  split
  · exact va ⟨i,by assumption⟩
  exact vb ⟨i,by assumption⟩

end optimizationOverFlows_aux_Fast

local notation "FP" => optimizationOverFlows_aux_Fast
local notation "BP" => optimizationOverFlows_aux_Bound

/-! ### Batches of calls and their return sites -/

private structure optimizationOverFlows_aux_frame where
  save : Value
  children : List FlowData

local notation "Frame" => optimizationOverFlows_aux_frame

namespace optimizationOverFlows_aux_frame

def send (f : Frame) := f.save.pair (.list sourceOf f.children)
def recv (f : Frame) (y : FlowData → Value) := f.save.pair (.list y f.children)
def pack {r : ℕ} (f : Fin r → Frame) : Frame :=
  ⟨.vec r (fun i ↦ (f i).send),(List.ofFn fun i ↦ (f i).children).flatten⟩

private theorem offset {r : ℕ} (v : Fin r → List FlowData) {j : ℕ} (hj : j ≤ r) :
    upto (fun i ↦ (v i).length) j = ((List.ofFn v).take j).flatten.length := by
  induction j with
  | zero => simp [upto_zero]
  | succ j ih =>
    rw [upto_step _ (⟨j,hj⟩ : Fin r),ih (by omega),
      List.take_succ_eq_append_getElem (by simpa using hj)]
    simp

private theorem position {r : ℕ} (v : Fin r → List FlowData) (i : Fin r) (j : Fin (v i).length) :
    ∃ a : Fin (List.ofFn v).flatten.length, a.val = upto (fun i ↦ (v i).length) i.val + j.val ∧
      (List.ofFn v).flatten.get a = (v i).get j := by
  have eq : (List.ofFn v).flatten =
      ((List.ofFn v).take i.val).flatten ++ (v i ++ ((List.ofFn v).drop (i.val+1)).flatten) := by
    conv => lhs; rw [← List.take_append_drop (i.val+1) (List.ofFn v)]
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  rw [offset _ i.isLt.le]
  generalize ((List.ofFn v).take i.val).flatten = l at *
  generalize ((List.ofFn v).drop (i.val+1)).flatten = u at *
  generalize (List.ofFn v).flatten = a at *
  subst a
  refine ⟨⟨_,by simp; omega⟩,rfl,?_⟩
  simp only [List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right ..)]
  simp

variable {Ω : Type*} {E : Env Ω} {r : Ω → ℕ} {f : ∀ u, Fin (r u) → Frame}
  {y : Ω → FlowData → Value}

private theorem vector {A : Ω → Type*} {v : ∀ u, Fin (r u) → A u} {enc : ∀ u, A u → Value}
    (h : SP E (fun u ↦ .vec _ fun i ↦ enc u (v u i))) :
    SP E (fun u ↦ .list (enc u) (List.ofFn (v u))) :=
  h.congr fun _ ↦ Value.vec_eq List.length_ofFn.symm fun i j he ↦ by simp [← he]

private theorem push (h : SP E (fun u ↦ .vec _ fun i ↦ (f u i).send)) :
    SP E (fun u ↦ (pack (f u)).send) := by
  have c : SP E (fun u ↦ .vec _ fun i ↦ .list sourceOf (f u i).children) :=
    h.len.vec fun _ l hi ↦ ((h.pull l).get (i := fun i ↦ i.2) hi).snd
  exact h.both (vector (v := fun u i ↦ (f u i).children)
    (enc := fun _ ↦ .list sourceOf) c).flattenList

private theorem pop (h : SP E (fun u ↦ (pack (f u)).recv (y u))) :
    SP E (fun u ↦ .vec _ fun i ↦ (f u i).recv (y u)) := by
  refine h.fst.len.vec fun D l hi ↦ ?_
  have t := (h.fst.pull l).get (i := fun i ↦ i.2) hi
  let n := fun u i ↦ (f u i).children.length
  have off : SP D (fun i ↦ .idx (upto (n i.1) i.2.val)) := by
    refine (h.fst.len.pull l).sumIdx fun F k hj ↦ ?_
    have len := ((h.fst.pull (k.trans l)).get (i := fun i ↦ i.2) hj).snd.len
    exact ((hj.lt (hi.pull k)).ite len (Run.zero F)).congr fun _ ↦ by split <;> rfl
  refine t.fst.both (t.snd.len.vec fun F k hj ↦ ?_)
  let a := fun j : Steps (fun i : Steps r ↦ (f i.1 i.2).children.length) ↦
    position (fun i ↦ (f j.1.1 i).children) j.1.2 j.2
  have ix := ((off.pull k).add hj).congr (y := fun j ↦ .idx (a j).choose.val)
    fun j ↦ congrArg Value.idx (a j).choose_spec.1.symm
  exact ((h.snd.pull (k.trans l)).listGet (i := fun j ↦ (a j).choose) ix).congr fun j ↦
    congrArg (y j.1.1) (a j).choose_spec.2

end optimizationOverFlows_aux_frame

private def optimizationOverFlows_aux_reply (i : FlowData) := FlowOptimum i.g i.P i.b

local notation "ReplyOf" => optimizationOverFlows_aux_reply

/-- A computation interrupted at a batch of independent child requests. -/
private def optimizationOverFlows_aux_stage {Ω : Type 1} (m : Ω → Tag)
    (child : Ω → FlowData → Prop) (x : Ω → Value) (P : Ω → Value → Prop) :=
  ∃ f : Ω → Frame, Fast m x (fun u ↦ (f u).send) ∧
    (∀ u a, a ∈ (f u).children → child u a) ∧
    ∀ {Δ : Type 1} (j : Δ → Ω) (z : Δ → FlowData → Value),
      (∀ i a, a ∈ (f (j i)).children → ReplyOf a (z i a)) →
      ∃ y, Fast (fun i ↦ m (j i)) (fun i ↦ (f (j i)).recv (z i)) y ∧
        ∀ i, P (j i) (y i)

local notation "StageF" => optimizationOverFlows_aux_stage

namespace optimizationOverFlows_aux_stage
open optimizationOverFlows_aux_Fast
variable {Ω Δ : Type 1} {m : Ω → Tag} {x y : Ω → Value}
  {child : Ω → FlowData → Prop} {P Q : Ω → Value → Prop}

private theorem start (a : Fast m x y) (h : StageF m child y P) : StageF m child x P := by
  obtain ⟨f,r,g,k⟩ := h
  exact ⟨f,a.comp r,g,k⟩

private theorem finish (h : StageF m child x P)
    (b : ∀ {U : Type 1} (j : U → Ω) (v : U → Value), (∀ u, P (j u) (v u)) →
      ∃ y, Fast (fun i ↦ m (j i)) v y ∧ ∀ i, Q (j i) (y i)) : StageF m child x Q := by
  obtain ⟨f,r,g,k⟩ := h
  refine ⟨f,r,g,?_⟩
  intro U j z hz
  obtain ⟨v,hv,ok⟩ := k j z hz
  obtain ⟨w,hw,ok'⟩ := b j v ok
  exact ⟨w,hv.comp hw,ok'⟩

private theorem leaf (a : Fast m x y) (ok : ∀ i, P i (y i)) : StageF m child x P := by
  refine ⟨fun i ↦ ⟨y i,[]⟩,a.pair (ofSP (Run.nil _ (fun _ ↦ sourceOf))),by simp,?_⟩
  intro U j z _
  exact ⟨_,ofSP (Run.arg _).fst,fun i ↦ ok (j i)⟩

private theorem request {a : Ω → FlowData} (ok : ∀ i, child i (a i)) :
    StageF m child (fun i ↦ sourceOf (a i)) (fun i ↦ ReplyOf (a i)) := by
  refine ⟨fun i ↦ ⟨.bit true,[a i]⟩,ofSP ((Run.yes _).both
    (Run.singleton (e := fun _ ↦ sourceOf) (a := a) (Run.arg _))),by simpa using ok,?_⟩
  intro U j z hz
  let v := fun i ↦ Value.pair (.bit true) (.list (z i) [a (j i)])
  have arg' : SP (envOf v) v := Run.arg _
  exact ⟨fun i ↦ z i (a (j i)),ofSP (arg'.snd.listGet (i := fun _ ↦ (0 : Fin 1))
    (Run.zero _)),fun i ↦ hz _ _ List.mem_cons_self⟩

private theorem save {w : Ω → Value} (hw : Fast m x w) (h : StageF m child x P) :
    StageF m child x (fun i y ↦ ∃ v, y = .pair (w i) v ∧ P i v) := by
  obtain ⟨f,r,g,k⟩ := h
  refine ⟨fun i ↦ ⟨.pair (w i) (f i).save,(f i).children⟩,
    (hw.pair r.fst).pair r.snd,g,?_⟩
  intro U j z hz
  obtain ⟨v,hv,ok⟩ := k j z hz
  let s := fun i ↦ Value.pair (.pair (w (j i)) (f (j i)).save) (.list (z i) (f (j i)).children)
  have a : Fast (fun i ↦ m (j i)) s s := arg
  exact ⟨_,a.fst.fst.pair ((a.fst.snd.pair a.snd).comp hv),fun i ↦ ⟨_,rfl,ok i⟩⟩

private theorem branch {C : Ω → Prop} [DecidablePred C]
    (a : Fast m x (fun i ↦ .bit (decide (C i))))
    (yes : StageF (fun i : Subtype C ↦ m i.val) (fun i ↦ child i.val)
      (fun i ↦ x i.val) (fun i ↦ P i.val))
    (no : StageF (fun i : {j // ¬C j} ↦ m i.val) (fun i ↦ child i.val)
      (fun i ↦ x i.val) (fun i ↦ P i.val)) : StageF m child x P := by
  obtain ⟨f,hf,gf,kf⟩ := yes
  obtain ⟨b,hb,gb,kb⟩ := no
  let w := fun i ↦ if hi : C i then f ⟨i,hi⟩ else b ⟨i,hi⟩
  let r := fun i ↦ (⟨.pair (.bit (decide (C i))) (w i).save,(w i).children⟩ : Frame)
  have hw : Fast m x (fun i ↦ (w i).send) :=
    a.branch (hf.congr fun i ↦ by simp [w,i.2]) (hb.congr fun i ↦ by simp [w,i.2])
  refine ⟨r,(a.pair hw.fst).pair hw.snd,?_,?_⟩
  · intro i
    change ∀ t, t ∈ (w i).children → _
    unfold w
    split
    · exact gf _
    · exact gb _
  intro U j z hz
  have h : Fast (fun i ↦ m (j i)) (fun i ↦ (r (j i)).recv (z i))
      (fun i ↦ (r (j i)).recv (z i)) := arg
  refine byCases (C := fun i ↦ C (j i)) h.fst.fst ?_ ?_
  · let l := fun i : {i // C (j i)} ↦ (⟨j i.1,i.2⟩ : Subtype C)
    have e (i) : w (j i.val) = f (l i) := dite_eq_left i.property
    obtain ⟨y,hy,ok⟩ := kf l (fun i ↦ z i.1) (fun i t ht ↦
      hz i.1 t (by change t ∈ (w _).children; rw [e i]; exact ht))
    exact ⟨y,(((h.fst.snd.pair h.snd).pull Subtype.val).congr (fun i ↦
      congrArg (fun a : Frame ↦ a.recv (z i.1)) (e i))).comp hy,ok⟩
  · let l := fun i : {i // ¬C (j i)} ↦ (⟨j i.1,i.2⟩ : {i // ¬C i})
    have e (i) : w (j i.val) = b (l i) := dite_eq_right i.property
    obtain ⟨y,hy,ok⟩ := kb l (fun i ↦ z i.1) (fun i t ht ↦
      hz i.1 t (by change t ∈ (w _).children; rw [e i]; exact ht))
    exact ⟨y,(((h.fst.snd.pair h.snd).pull Subtype.val).congr (fun i ↦
      congrArg (fun a : Frame ↦ a.recv (z i.1)) (e i))).comp hy,ok⟩

private theorem map {r : Ω → ℕ} {v : ∀ i, Fin (r i) → Value} {A : ∀ i, Fin (r i) → Value → Prop}
    (h : StageF (fun i : Steps r ↦ m i.1) (fun i ↦ child i.1)
      (fun i ↦ v i.1 i.2) (fun i ↦ A i.1 i.2)) :
    StageF m child (fun i ↦ .vec _ (v i))
      (fun i y ↦ ∃ w : Fin (r i) → Value, y = .vec _ w ∧ ∀ j, A i j (w j)) := by
  obtain ⟨f,hf,gf,kf⟩ := h
  let b := fun i j ↦ f ⟨i,j⟩
  have mem (i) (t) : t ∈ (optimizationOverFlows_aux_frame.pack (b i)).children ↔
      ∃ j, t ∈ (b i j).children := by simp [optimizationOverFlows_aux_frame.pack]
  refine ⟨fun i ↦ optimizationOverFlows_aux_frame.pack (b i),
    (optimizationOverFlows_aux_Fast.map (g := fun i j ↦ (b i j).send) hf).post
      (optimizationOverFlows_aux_frame.push (f := b) (Run.arg _)),?_,?_⟩
  · intro i t ht
    obtain ⟨j,hj⟩ := (mem i t).mp ht
    exact gf ⟨i,j⟩ t hj
  intro U j z hz
  let d := fun i : Steps (fun u ↦ r (j u)) ↦ (⟨j i.1,i.2⟩ : Steps r)
  obtain ⟨y,hy,ok⟩ := kf d (fun i ↦ z i.1)
    (fun i t ht ↦ hz i.1 t ((mem _ _).mpr ⟨i.2,ht⟩))
  exact ⟨fun i ↦ .vec _ fun a ↦ y ⟨i,a⟩,
    (ofSP (optimizationOverFlows_aux_frame.pop (f := fun i ↦ b (j i)) (y := z) (Run.arg _))).comp
      (optimizationOverFlows_aux_Fast.map hy),fun i ↦ ⟨_,rfl,fun a ↦ ok ⟨i,a⟩⟩⟩

end optimizationOverFlows_aux_stage

private theorem optimizationOverFlows_aux_pow {α : Type*} [Primcodable α]
    {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun x ↦ f x ^ g x) := by
  let F := fun (x : α) (p : ℕ × ℕ) ↦ p.2 * f x
  have h := Computable.nat_rec (h := F) hg (.const 1)
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp .snd) (hf.comp .fst)).to₂
  convert h using 1
  funext x
  induction g x with
  | zero => rfl
  | succ i ih => rw [pow_succ,ih]

namespace optimizationOverFlows_aux_Fast
open optimizationOverFlows_aux_Bound
variable {Ω : Type*} {m : Ω → Tag} {N n : Ω → ℕ} {x : Ω → Value}

/-- With a bounded number of rounds the composition of the round bounds
is still a polynomial, with computable exponent. -/
private theorem iterateBound (hn : ∀ i, n i = (m i).1) (s : Ω → ℕ → ℕ)
    (init : PB m N (fun i ↦ s i 0))
    (step : PB (fun i : Steps n ↦ m i.1) (fun i ↦ s i.1 i.2.val)
      (fun i ↦ s i.1 (i.2.val+1))) :
    PB (fun i : Steps n ↦ m i.1) (fun i ↦ N i.1) (fun i ↦ s i.1 i.2.val) := by
  obtain ⟨d,C,hd,h⟩ := step
  let L := fun t : Tag ↦ C t + 2
  let D := fun k ↦ d k + 1
  let A := fun i ↦ L (m i) * (s i 0+2)
  have ha := ((param L).mul (init.add (.const 2))).pull (Sigma.fst : Steps n → Ω)
  refine ha.comp ⟨fun k ↦ D k ^ k,fun _ ↦ 1,optimizationOverFlows_aux_pow
    (Primrec.nat_add.to_comp.comp hd (.const 1)) .id,?_⟩
  rintro ⟨i,j,hj⟩
  have hA : L (m i) ≤ A i + 2 := (Nat.le_mul_of_pos_right _ (by omega : 0 < s i 0 + 2)).trans
    (Nat.le_add_right ..)
  have bound (k) (hk : k ≤ n i) : s i k + 2 ≤ (A i + 2) ^ (D (m i).1 ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero,pow_one]
      exact (Nat.le_mul_of_pos_left _ (show 0 < L (m i) by unfold L; omega)).trans
        (Nat.le_add_right ..)
    | succ k ih =>
      have a : s i (k+1) ≤ C (m i) * (s i k+2)^d (m i).1 := h ⟨i,k,hk⟩
      have b := ih (by omega)
      have c := Nat.one_le_pow (d (m i).1) (s i k+2) (by omega)
      rw [pow_succ (D _),pow_mul,show D (m i).1 = d (m i).1 + 1 from rfl,pow_succ',mul_comm]
      apply le_trans (b := (s i k+2)^d (m i).1 * L (m i))
      · unfold L; rw [mul_comm,add_mul]; omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_left b _) (hA.trans (Nat.le_self_pow
        (by unfold D; positivity : D (m i).1 ^ k ≠ 0) _))
  rw [one_mul]
  exact (Nat.le_add_right _ 2).trans ((bound j hj.le).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by unfold D; omega)
      (hj.le.trans_eq (hn i)))))

private theorem rounds (hn : ∀ i, n i = (m i).1)
    (s : Ω → ℕ → Value)
    (count : Fast m x (fun i ↦ .idx (n i))) (init : Fast m x (fun i ↦ s i 0))
    (step : Fast (fun i : Steps n ↦ m i.1) (fun i ↦ s i.1 i.2.val)
      (fun i ↦ s i.1 (i.2.val+1))) :
    Fast m x (fun i ↦ s i (n i)) := by
  obtain ⟨p,a,ha,ta,ba⟩ := count
  obtain ⟨q,b,hb,tb,bb⟩ := init
  let W := fun i ↦ (x i).words + (x i).width
  let v := fun i : Steps n ↦ Value.pair (x i.1) (.pair (.idx i.2.val) (s i.1 i.2.val))
  have len := ta.mono (x := n) fun i ↦ (Nat.le_succ _).trans (ha i).sized.2.2.2.1
  have tw : PB (fun i : Steps n ↦ m i.1) (fun i ↦ (x i.1).words)
      (fun i ↦ (s i.1 i.2.val).words) ∧
      PB (fun i : Steps n ↦ m i.1) (fun i ↦ W i.1)
      (fun i ↦ (s i.1 i.2.val).words + (s i.1 i.2.val).width) := by
    obtain ⟨_,_,he,t,w⟩ := step
    have ts := t.mono (x := fun i ↦ (s i.1 (i.2.val+1)).words) fun i ↦ (he i).sized.2.2.2.1
    have ti := tb.mono (x := fun i ↦ (s i 0).words) fun i ↦ (hb i).sized.2.2.2.1
    exact ⟨iterateBound hn (fun i j ↦ (s i j).words) ti ts,
      iterateBound hn (fun i j ↦ (s i j).words + (s i j).width)
        ((ti.enlarge fun _ ↦ Nat.le_add_right ..).add
          (bb.mono fun i ↦ (hb i).sized.2.2.2.2))
        ((ts.enlarge fun _ ↦ Nat.le_add_right ..).add
          (w.mono fun i ↦ (he i).sized.2.2.2.2))⟩
  have vt := (((base.add len).pull (Sigma.fst : Steps n → Ω)).add tw.1).add (.const 3)
  have vb := (((base (N := W)).add (len.enlarge (fun _ ↦ Nat.le_add_right ..))).pull
    (Sigma.fst : Steps n → Ω)).add tw.2
  have body : Fast (fun i : Steps n ↦ m i.1) v (fun i ↦ s i.1 (i.2.val+1)) :=
    (ofSP (Run.arg _).snd.snd).comp step
  obtain ⟨r,c,hc,tc,bc⟩ := body
  obtain ⟨at',ab⟩ := many (W := W) len
    ((vt.mono (x := fun i ↦ (v i).words) fun i ↦ by
      simp only [v,Value.words]; have := i.2.isLt; omega).comp tc)
    (((vb.add (.const 3)).mono (x := fun i ↦ (v i).words+(v i).width) fun i ↦ by
      simp only [v,W,Value.words,Value.width]; have := i.2.isLt; omega).comp bc)
  exact ⟨.loop p q r,_,fun i ↦ .loop (y := s i) (ha i) (hb i) (fun j ↦ hc ⟨i,j⟩),
    (ta.add ((tb.add at').add (.const 1))).add (.const 1),ba.maxB (bb.maxB ab)⟩

end optimizationOverFlows_aux_Fast

private abbrev optimizationOverFlows_aux_valid := {i : FlowData // i.P.Valid}
local notation "Job" => optimizationOverFlows_aux_valid

private def optimizationOverFlows_aux_smaller (t : FlowData → Tag) (i a : FlowData) :=
  a.P.Valid ∧ (t a).1 < (t i).1 ∧ (t a).2 ≤ (t i).2

local notation "Child" => optimizationOverFlows_aux_smaller

private theorem optimizationOverFlows_aux_fix {t : FlowData → Tag}
    (h : StageF (fun i : Job ↦ t i.1) (fun i ↦ Child t i.1)
      (fun i ↦ sourceOf i.1) (fun i ↦ ReplyOf i.1)) :
    ∃ (f : FlowData → Frame) (y : FlowData → Value),
      (∀ i : Job, ReplyOf i.1 (y i.1)) ∧
      (∀ (i : Job) a, a ∈ (f i.1).children → Child t i.1 a) ∧
      Fast (fun i : Job ↦ t i.1) (fun i ↦ sourceOf i.1) (fun i ↦ (f i.1).send) ∧
      Fast (fun i : Job ↦ t i.1) (fun i ↦ (f i.1).recv y) (fun i ↦ y i.1) := by
  obtain ⟨g,down,sub,up⟩ := h
  let f := fun i : FlowData ↦ if hv : i.P.Valid then g ⟨i,hv⟩ else (⟨.bit false,[]⟩ : Frame)
  have ef (i : Job) : f i.1 = g i := dite_eq_left i.2
  let Site := Σ i : Job, {z : FlowData → Value // ∀ a, a ∈ (g i).children → ReplyOf a (z a)}
  obtain ⟨run,hr,ok⟩ := up (Sigma.fst : Site → Job) (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  let order := fun i : Job ↦ (t i.1).1
  let R := fun i j : Job ↦ order i < order j
  have wf : WellFounded R := (measure order).wf
  let Ans := fun i : Job ↦ {v // ReplyOf i.1 v}
  let site := fun (i : Job) (r : ∀ j, R j i → Ans j) ↦
    (⟨i,fun a ↦ if ha : a ∈ (g i).children then
      (r ⟨a,(sub i a ha).1⟩ (sub i a ha).2.1).1 else .bit false,
      fun a ha ↦ by dsimp only; rw [dite_eq_left ha]; exact Subtype.property _⟩ : Site)
  let advance := fun i r ↦ (⟨run (site i r),ok (site i r)⟩ : Ans i)
  let answer := wf.fix (C := Ans) advance
  let y := fun i : FlowData ↦ if hv : i.P.Valid then (answer ⟨i,hv⟩).1 else .bit false
  let k := fun i ↦ site i (fun j _ ↦ answer j)
  have ey (i : Job) : y i.1 = (answer i).1 := dite_eq_left i.2
  refine ⟨f,y,fun i ↦ (ey i).symm ▸ (answer i).2,fun i ↦ by rw [ef]; exact sub i,
    down.congr fun i ↦ by rw [ef],?_⟩
  have eq (i : Job) : (f i.1).recv y = (g i).recv (k i).2.1 := by
    rw [ef]
    refine congrArg (Value.pair _) (congrArg (Value.vec _) (funext fun j ↦ ?_))
    have hj := (g i).children.get_mem j
    rw [ey ⟨_,(sub i _ hj).1⟩]
    simp only [k,site,dite_eq_left hj]
  exact (optimizationOverFlows_aux_Fast.arg.congr eq).comp ((hr.pull k).congr fun i ↦ by
    rw [ey,show answer i = advance i (fun j _ ↦ answer j) from WellFounded.fix_eq wf advance i])

private def optimizationOverFlows_aux_layer (f : FlowData → Frame) (l : List FlowData) :=
  optimizationOverFlows_aux_frame.pack fun i ↦ f (l.get i)

local notation "layerF" => optimizationOverFlows_aux_layer

private def optimizationOverFlows_aux_rows (f : FlowData → Frame) (a : FlowData) :
    ℕ → List FlowData
  | 0 => [a]
  | i+1 => (layerF f (optimizationOverFlows_aux_rows f a i)).children

private def optimizationOverFlows_aux_stack (f : FlowData → Frame) (a : FlowData) :
    ℕ → Value
  | 0 => .bit false
  | i+1 => .pair (layerF f (optimizationOverFlows_aux_rows f a i)).save
      (optimizationOverFlows_aux_stack f a i)

private theorem optimizationOverFlows_aux_recur {t : FlowData → Tag}
    (card : ∀ i, (t i).1 = Fintype.card i.G)
    (h : StageF (fun i : Job ↦ t i.1) (fun i ↦ Child t i.1)
      (fun i ↦ sourceOf i.1) (fun i ↦ ReplyOf i.1)) :
    ∃ y : FlowData → Value, (∀ i : Job, ReplyOf i.1 (y i.1)) ∧
      Fast (fun i : Job ↦ t i.1) (fun i ↦ sourceOf i.1) (fun i ↦ y i.1) := by
  obtain ⟨f,y,ok,sub,down,up⟩ := optimizationOverFlows_aux_fix h
  let m := fun i : Job ↦ t i.1
  let n := fun i ↦ (m i).1
  let x := fun i : Job ↦ sourceOf i.1
  let rows := fun i : Job ↦ optimizationOverFlows_aux_rows f i.1
  let stack := fun i : Job ↦ optimizationOverFlows_aux_stack f i.1
  have bounds (i : Job) (k) (a) (ha : a ∈ rows i k) :
      a.P.Valid ∧ (t a).1 + k ≤ n i ∧ (t a).2 ≤ (m i).2 := by
    induction k generalizing a with
    | zero =>
      simp only [rows,optimizationOverFlows_aux_rows,List.mem_singleton] at ha
      subst a
      exact ⟨i.2,le_rfl,le_rfl⟩
    | succ k ih =>
      change a ∈ (List.ofFn (fun j ↦ (f ((rows i k).get j)).children)).flatten at ha
      obtain ⟨u,h₁,h₂⟩ := List.mem_flatten.mp ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h₁
      obtain ⟨v,hk,hb⟩ := ih _ ((rows i k).get_mem j)
      obtain ⟨va,hlt,hb'⟩ := sub ⟨_,v⟩ a h₂
      change (t a).1 < (t ((rows i k).get j)).1 at hlt
      exact ⟨va,by omega,hb'.trans hb⟩
  have done (i : Job) : rows i (n i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have h := (bounds _ _ _ ha).2.1
    rw [card] at h
    have : 0 < Fintype.card a.G := Fintype.card_pos
    omega
  have layers (j : Steps n → ℕ) :
      Fast (fun i : Steps n ↦ m i.1)
        (fun i ↦ .list sourceOf (rows i.1 (j i))) (fun i ↦ (layerF f (rows i.1 (j i))).send) ∧
      Fast (fun i : Steps n ↦ m i.1)
        (fun i ↦ (layerF f (rows i.1 (j i))).recv y) (fun i ↦ .list y (rows i.1 (j i))) := by
    let r := fun i : Steps n ↦ (rows i.1 (j i)).length
    let L := fun i : Steps n ↦ rows i.1 (j i)
    have bg := fun i : Steps r ↦ bounds i.1.1 (j i.1) _ ((L i.1).get_mem i.2)
    let a := fun i : Steps r ↦ (⟨(L i.1).get i.2,(bg i).1⟩ : Job)
    let b := fun i : Steps n ↦ fun k : Fin (r i) ↦ f ((L i).get k)
    have lo (i : Steps r) : (t (a i).1).1 ≤ (m i.1.1).1 :=
      (Nat.le_add_right ..).trans (bg i).2.1
    have le (i : Steps r) := (bg i).2.2
    constructor
    · apply optimizationOverFlows_aux_Fast.post (y := fun i ↦ .vec (r i) fun k ↦ (b i k).send)
      · exact optimizationOverFlows_aux_Fast.map ((down.pull a).rebase lo le)
      exact optimizationOverFlows_aux_frame.push (f := b) (Run.arg _)
    · apply optimizationOverFlows_aux_Fast.comp (y := fun i ↦ .vec (r i) fun k ↦ (b i k).recv y)
      · exact optimizationOverFlows_aux_Fast.ofSP (optimizationOverFlows_aux_frame.pop (f := b)
          (y := fun _ ↦ y) (Run.arg _))
      exact optimizationOverFlows_aux_Fast.map ((up.pull a).rebase lo le)
  let send := fun i k ↦ Value.pair (.list sourceOf (rows i k)) (stack i k)
  let recv := fun i k ↦ Value.pair (.list y (rows i (n i-k))) (stack i (n i-k))
  have count : Fast m x (fun i ↦ .idx (n i)) := by
    have arg : SP (envOf x) x := Run.arg _
    exact optimizationOverFlows_aux_Fast.ofSP
      (arg.fst.snd.fst.fst.len.congr fun i ↦ congrArg Value.idx (card _).symm)
  have start : Fast m x (fun i ↦ send i 0) := by
    have arg : SP (envOf x) x := Run.arg _
    exact optimizationOverFlows_aux_Fast.ofSP ((arg.singleton (a := fun i : Job ↦ i.1)
      (e := fun _ ↦ sourceOf)).both (Run.no _))
  have descend : Fast m x (fun i ↦ send i (n i)) := by
    refine optimizationOverFlows_aux_Fast.rounds (fun _ ↦ rfl) send count start ?_
    have a : Fast (fun i : Steps n ↦ m i.1)
        (fun i ↦ send i.1 i.2.val) (fun i ↦ send i.1 i.2.val) := optimizationOverFlows_aux_Fast.arg
    have z := a.fst.comp (layers (fun i ↦ i.2.val)).1
    exact z.snd.pair (z.fst.pair a.snd)
  have bottom : Fast m x (fun i ↦ recv i 0) := descend.congr fun i ↦ by
    simp only [recv,send,Nat.sub_zero,done]
    exact congrArg (fun v ↦ Value.pair v _) (congrArg (Value.vec 0) (Subsingleton.elim _ _))
  have ascend : Fast m x (fun i ↦ recv i (n i)) := by
    refine optimizationOverFlows_aux_Fast.rounds (fun _ ↦ rfl) recv count bottom ?_
    let j := fun i : Steps n ↦ n i.1 - (i.2.val+1)
    have a : Fast (fun i : Steps n ↦ m i.1) (fun i ↦ recv i.1 i.2.val)
        (fun i ↦ .pair (.list y (layerF f (rows i.1 (j i))).children)
          (.pair (layerF f (rows i.1 (j i))).save (stack i.1 (j i)))) := by
      refine optimizationOverFlows_aux_Fast.arg.congr fun i ↦ ?_
      unfold recv
      rw [show n i.1-i.2.val = j i+1 by unfold j; have := i.2.isLt; omega]
      rfl
    exact ((a.snd.fst.pair a.fst).comp (layers j).2).pair a.snd.snd
  have top : Fast m x (fun i ↦ .list y [i.1]) :=
    ascend.fst.congr fun i ↦ by simp only [Nat.sub_self,rows,optimizationOverFlows_aux_rows]
  refine ⟨y,ok,top.post ?_⟩
  have v : SP (envOf (fun i : Job ↦ .list y [i.1])) (fun i ↦ .list y [i.1]) := Run.arg _
  exact v.listGet (i := fun _ ↦ (0 : Fin 1)) (Run.zero _)

open private partitionSubroutine_aux_powerRun
  cellSubroutine_aux_yes cellSubroutine_aux_covered cellSubroutine_aux_witness
  cellSubroutine_aux_sub cellSubroutine_aux_subValid cellSubroutine_aux_balance
  cellSubroutine_aux_local cellSubroutine_aux_valid cellSubroutine_aux_reply
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

omit [Fintype G] in
private theorem optimizationOverFlows_aux_size {m : ℕ} (g : Fin m ≃ G)
    (P : TableGraph G n e k) : P.dimensions ≤ (P.input g).words := by
  have hb : ∑ j, (P.table j).domain.card ≤ (Value.vec k (P.tableInput g)).words := by
    rw [Value.words]
    refine le_trans ?_ ((Nat.le_add_right _ k).trans (Nat.le_add_right _ 1))
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h : (P.table j).domain.card ≤ (P.table j).size :=
      Finset.card_image_le.trans (by simp)
    simp only [TableGraph.tableInput,menu,Value.words]
    omega
  unfold TableGraph.dimensions TableGraph.input
  simp only [Value.words] at hb ⊢
  omega

/-! ### Computing the test graph -/

private def optimizationOverFlows_aux_prefix (k l : ℕ) :=
  univ.filter fun i : Fin k ↦ i.val < l

local notation "prefF" => optimizationOverFlows_aux_prefix

omit [Fintype G] in
private theorem optimizationOverFlows_aux_extend (P : TableGraph G n e k) (a : ℚ) (j : Fin k)
    (g : G) :
    g ∈ corrections P a (prefF k (j.val+1)) ↔
      ∃ i, ((P.table j).row i).q = 0 ∧ (P.prices j).val i < 3*a ∧
        g - ((P.table j).row i).h ∈ corrections P a (prefF k j.val) := by
  have hj : j ∉ prefF k j.val := by simp [optimizationOverFlows_aux_prefix]
  rw [show prefF k (j.val+1) = insert j (prefF k j.val) by
    ext i; simp [optimizationOverFlows_aux_prefix,Fin.ext_iff]; omega]
  constructor
  · rintro ⟨f,h,ok⟩
    obtain ⟨c,⟨i,hi⟩,lt⟩ := ok _ (mem_insert_self ..)
    rw [sum_insert hj] at h
    refine ⟨i,by rw [hi],by rw [P.displayed,hi]; exact lt,f,?_,
      fun t ht ↦ ok _ (mem_insert_of_mem ht)⟩
    simp [hi,h]
  rintro ⟨i,hq,hc,f,he,ok⟩
  let w := (P.table j).row i
  let u := Function.update f j w.h
  have hu : ∑ i ∈ prefF k j.val, u i = ∑ i ∈ prefF k j.val, f i :=
    sum_congr rfl fun i hi ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _
  refine ⟨u,?_,?_⟩
  · rw [sum_insert hj,hu,← he]; simp [u,w]
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · rw [P.displayed] at hc
    refine ⟨_,⟨i,?_⟩,hc⟩
    simp [u,w,← hq]
  rw [show u t = f t from Function.update_of_ne (by rintro rfl; contradiction) _ _]
  exact ok t ht

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → FlowData} {a : Ω → ℚ}
  {l : Ω → ℕ}

private theorem optimizationOverFlows_aux_sumset
    (hp : SP E (fun i ↦ (I i).P.input (I i).g)) (ha : SP E (fun i ↦ .rat (a i)))
    (hl : SP E (fun i ↦ .idx (l i))) (le : ∀ i, l i ≤ (I i).k) :
    SP E (fun i ↦ .vec (Fintype.card (I i).G) fun j ↦ .bit (decide
      ((I i).g j ∈ corrections (I i).P (a i) (prefF (I i).k (l i))))) := by
  let s := fun i k ↦ Value.vec (Fintype.card (I i).G) fun j ↦ .bit (decide
    ((I i).g j ∈ corrections (I i).P (a i) (prefF (I i).k k)))
  have hg := residualProblem_aux_group hp.snd.fst.fst
  refine hl.fold (s := s) ?_ ⟨?_,?_⟩ ?_
  · refine hg.snd.len.vec fun _ r hi ↦ ?_
    refine (hi.eq (hg.fst.pull r)).iff fun _ ↦ ?_
    simp [optimizationOverFlows_aux_prefix,corrections,← Fin.ext_iff,
      Equiv.eq_symm_apply]
  · exact (((hg.snd.len.idx_time.add hg.snd.len.idx_time).add (.const 1)).pull
      Sigma.fst).mono fun i ↦ by simp [s,Value.words]
  · exact (Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  intro D r hi prev
  let j := fun i : Steps l ↦ (⟨i.2.val,i.2.isLt.trans_le (le _)⟩ : Fin (I i.1).k)
  have menu := ((hp.snd.snd.snd.pull r).get (i := j) hi).snd
  have cost := menu.snd.fractionValues
  have price := (((Run.const D 3).castQ).mulQ (ha.pull r))
  have z : SP D (fun _ ↦ .integerVector (0 : Triple)) :=
    ((Run.const D 3).vector (x := fun _ _ ↦ 0) fun F _ _ ↦ Run.zeroQ F).congr
      fun _ ↦ by simp [Value.integerVector]
  refine (hg.snd.len.pull r).vec fun F r' hx ↦ ?_
  let R := fun (u : Steps (fun i : Steps l ↦ Fintype.card (I i.1).G)) t ↦
    let w := ((I u.1.1).P.table (j u.1)).row t
    w.q = 0 ∧ ((I u.1.1).P.prices (j u.1)).val t < 3 * a u.1.1 ∧
    (I u.1.1).g u.2 - w.h ∈ corrections (I u.1.1).P (a u.1.1) (prefF (I u.1.1).k u.1.2.val)
  refine ((menu.fst.len.pull r').any (R := R) ?_).iff fun u ↦
    (optimizationOverFlows_aux_extend _ _ (j u.1) _).symm
  intro J w ht
  have entry := (menu.fst.pull (w.trans r')).get (i := fun i ↦ i.2) ht
  have q := residualProblem_aux_same entry.fst (z.pull (w.trans r'))
  have c := ((cost.pull (w.trans r')).entry ht).ltQ (price.pull (w.trans r'))
  have el : SP F (fun i ↦ .element (I i.1.1).g ((I i.1.1).g i.2)) :=
    hx.congr fun _ ↦ by simp [Value.element]
  have diff := (hg.pull ((w.trans r').trans r)).groupSub (el.pull w) entry.snd
  have mem := (prev.pull (w.trans r')).get (i := fun i ↦ (I i.1.1.1).g.symm
    ((I i.1.1.1).g i.1.2 - (((I i.1.1.1).P.table (j i.1.1)).row i.2).h)) diff
  exact (q.conj (c.conj mem)).iff fun _ ↦ by simp [R]

private theorem optimizationOverFlows_aux_reserve
    {J : ∀ i, Finset (Fin (I i).k)} {H : ∀ i, AddSubgroup (I i).G}
    (hp : SP E (fun i ↦ (I i).P.input (I i).g)) (ha : SP E (fun i ↦ .rat (a i)))
    (hr : ∀ i, Reserved (I i).P (a i) (J i) (H i)) :
    SP E (fun i ↦ .mask (J i)) ∧ SP E (fun i ↦ subgroupInput (I i).g (H i)) := by
  have hk := hp.snd.snd.snd.len
  have hg := hp.snd.fst.fst
  constructor
  · refine hk.mask fun D r hj ↦ ?_
    have b := optimizationOverFlows_aux_sumset (E := D) (I := fun i : Steps (fun u ↦ (I u).k) ↦ I i.1) (hp.pull r) (ha.pull r)
      hj (fun i ↦ i.2.isLt.le)
    have c := optimizationOverFlows_aux_sumset (E := D) (I := fun i : Steps (fun u ↦ (I u).k) ↦ I i.1) (hp.pull r) (ha.pull r)
      (hj.add (.one D)) (fun i ↦ i.2.isLt)
    let R := fun (i : Steps (fun u ↦ (I u).k)) x ↦
      (I i.1).g x ∈ corrections (I i.1).P (a i.1) (Iio i.2) ↔
      (I i.1).g x ∈ corrections (I i.1).P (a i.1) (Iic i.2)
    refine ((b.len.all (R := R) ?_).neg).iff fun i ↦ ?_
    · intro _ s ht
      have x := (b.pull s).get (i := fun u ↦ u.2) ht
      have y := (c.pull s).get (i := fun u ↦ u.2) ht
      refine ((x.imp y).conj (y.imp x)).iff fun u ↦ ?_
      have l (j : Fin (I u.1.1).k) : prefF _ j.val = Iio j := by
        ext; simp [optimizationOverFlows_aux_prefix]
      have p (j : Fin (I u.1.1).k) : prefF _ (j.val+1) = Iic j := by
        ext; simp [optimizationOverFlows_aux_prefix]
      rw [l,p]; exact iff_iff_implies_and_implies.symm
    rw [(hr _).1]
    exact not_congr (by
      rw [Set.ext_iff]
      constructor
      · intro h x
        obtain ⟨j,rfl⟩ := (I i.1).g.surjective x
        exact h j
      · exact fun h j ↦ h _)
  have seen := optimizationOverFlows_aux_sumset (I := I) hp ha hk (fun _ ↦ le_rfl)
  refine hg.len.mask fun D r hx ↦ ?_
  let R := fun (i : Steps (fun u ↦ Fintype.card (I u).G)) j ↦
    let Y := corrections (I i.1).P (a i.1) univ
    (I i.1).g j ∈ Y ↔ (I i.1).g j + (I i.1).g i.2 ∈ Y
  refine ((hg.len.pull r).all (R := R) ?_).iff fun i ↦ ?_
  · intro _ s hj
    have plus := ((hg.pull (s.trans r)).get (i := fun i ↦ i.2) hj).get
      (i := fun i ↦ i.1.2) (hx.pull s)
    have x := (seen.pull (s.trans r)).get (i := fun i ↦ i.2) hj
    have y := (seen.pull (s.trans r)).get (i := fun i ↦ (I i.1.1).g.symm
        ((I i.1.1).g i.2 + (I i.1.1).g i.1.2)) plus
    exact ((x.imp y).conj (y.imp x)).iff fun _ ↦ by
      simp [R,optimizationOverFlows_aux_prefix,iff_iff_implies_and_implies]
  simp only [Toll.mask,mem_filter,mem_univ,true_and,(hr _).2]
  constructor
  · intro h x
    obtain ⟨j,rfl⟩ := (I i.1).g.surjective x
    exact h j
  · exact fun h j ↦ h _

end

private structure optimizationOverFlows_aux_edge (G : Type) (n : ℕ) where
  u : Fin n
  v : Fin n
  h : G
  x : ℤ
  y : ℕ
  pos : 0 < y

local notation "EdgeF" => optimizationOverFlows_aux_edge
private def optimizationOverFlows_aux_edge.read (b : EdgeF G n) : TestArc G n :=
  ⟨b.u,b.v,b.h,b.x / (b.y : ℚ)⟩

private def optimizationOverFlows_aux_edge.code (g : Fin m ≃ G) (b : EdgeF G n) :=
  Value.pair (.endpoints (b.u,b.v)) (.pair (.groupIndex g b.h) (.pair (.rat b.x) (.rat b.y)))

private def optimizationOverFlows_aux_baseEdges (P : TableGraph G n e k) :=
  ((List.finRange e).filter fun i ↦ decide (0 < P.hi i)).map fun i ↦
    (⟨P.D.tail i,P.D.head i,P.D.gain i,P.price.num i,P.price.den i,P.price.pos i⟩ : EdgeF G n)

private def optimizationOverFlows_aux_extra (P : TableGraph G n e k) (a : ℚ)
    (j : Fin k) (i : Fin (P.table j).size) :=
  let w := (P.table j).row i
  (((List.finRange 3) ×ˢ (List.finRange 3)).filter fun t ↦ decide
    (w.c < a ∧ t.1 ≠ t.2 ∧ w.q = transfer t.1 t.2)).map fun t ↦
    (⟨P.terminals j t.1,P.terminals j t.2,w.h,(P.prices j).num i,
      (P.prices j).den i,(P.prices j).pos i⟩ : EdgeF G n)

private def optimizationOverFlows_aux_edges (P : TableGraph G n e k) (a : ℚ)
    (J : Finset (Fin k)) :=
  optimizationOverFlows_aux_baseEdges P ++
    ((List.finRange k).filter fun j ↦ decide (j ∉ J)).flatMap fun j ↦
      (List.finRange (P.table j).size).flatMap (optimizationOverFlows_aux_extra P a j)

private def optimizationOverFlows_aux_network (l : List (EdgeF G n)) :
    NetworkOpt.PricedGraph G n l.length :=
  { D := {tail := fun i ↦ (l.get i).u,head := fun i ↦ (l.get i).v,
          gain := fun i ↦ (l.get i).h}
    price := ⟨fun i ↦ (l.get i).x,fun i ↦ (l.get i).y,fun i ↦ (l.get i).pos⟩ }

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationOverFlows_aux_networkEq (P : TableGraph G n e k) (a : ℚ)
    (J : Finset (Fin k)) :
    TestGraph P a J (optimizationOverFlows_aux_network (optimizationOverFlows_aux_edges P a J)) := by
  let read := @optimizationOverFlows_aux_edge.read G n
  have eq (l : List (EdgeF G n)) :
      univ.val.map (testArc (optimizationOverFlows_aux_network l)) = ↑(l.map read) := by
    rw [Fin.univ_val_map,show testArc (optimizationOverFlows_aux_network l) =
      (fun i ↦ read (l.get i)) from rfl,List.ofFn_comp',List.ofFn_get]
  have step (j) : eligibleTransfers P a j =
      ↑(((List.finRange (P.table j).size).flatMap (optimizationOverFlows_aux_extra P a j)).map read) := by
    rw [List.map_flatMap,← Multiset.coe_bind,eligibleTransfers]
    refine congrArg (Multiset.bind (univ : Finset (Fin (P.table j).size)).val) (funext fun i ↦ ?_)
    simp only [optimizationOverFlows_aux_extra,← univ_product_univ,filter_val,product_val,
      val_univ_fin,Multiset.coe_product,Multiset.filter_coe,Multiset.map_coe,List.map_map]
    have h : (P.prices j).num i / ((P.prices j).den i : ℚ) = ((P.table j).row i).c :=
      P.displayed j i
    simp [Function.comp_def,read,optimizationOverFlows_aux_edge.read,h]
  unfold TestGraph
  dsimp only
  rw [eq,optimizationOverFlows_aux_edges,List.map_append,← Multiset.coe_add]
  congr 1
  · rw [filter_val,val_univ_fin,Multiset.filter_coe,Multiset.map_coe,
      optimizationOverFlows_aux_baseEdges,List.map_map]
    rfl
  rw [show Jᶜ = univ.filter fun j ↦ j ∉ J by ext; simp,filter_val,val_univ_fin,
    Multiset.filter_coe,List.map_flatMap,← Multiset.coe_bind]
  exact congrArg _ (funext fun j ↦ (step j).symm)

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → FlowData} {a : Ω → ℚ}

private theorem optimizationOverFlows_aux_filterList {A : Ω → Type*}
    {x : ∀ u, List (A u)} {enc : ∀ u, A u → Value} {p : ∀ u, A u → Bool}
    (hx : SP E (fun u ↦ .list (enc u) (x u)))
    (test : ∀ D : Env (Scan x), Lift D E Sigma.fst →
      SP D (fun i ↦ enc i.1 ((x i.1).get i.2)) →
        SP D (fun i ↦ .bit (p i.1 ((x i.1).get i.2)))) :
    SP E (fun u ↦ .list (enc u) ((x u).filter (p u))) := by
  let f := fun u a ↦ if p u a then [a] else []
  have h (u) (l) : List.flatMap (f u) l = l.filter (p u) := by
    induction l with
    | nil => rfl
    | cons a l ih => cases hp : p u a <;> simp [ih,hp,f]
  refine (hx.flatList (f := f) (enc := enc) ?_).congr fun u ↦ by rw [h]
  intro D r hv
  have b := test D r hv
  exact (b.holds.ite (hv.singleton (e := fun i : Scan x ↦ enc i.1))
    (Run.nil D (fun i ↦ enc i.1))).congr fun i ↦ by unfold f; split <;> rfl

private theorem optimizationOverFlows_aux_transfer {i j : Ω → Fin 3}
    (hi : SP E (fun u ↦ .idx (i u))) (hj : SP E (fun u ↦ .idx (j u))) :
    SP E (fun u ↦ .integerVector (transfer (i u) (j u))) := by
  refine (Run.const E 3).vector fun D r hk ↦ ?_
  have t := (hi.pull r).eq hk
  have v := (hj.pull r).eq hk
  exact ((t.iteQ (.oneQ D) (.zeroQ D)).subQ (v.iteQ (.oneQ D) (.zeroQ D))).congr
    fun _ ↦ by simp [transfer,Fin.ext_iff]

local notation "edgeCode" => optimizationOverFlows_aux_edge.code

private theorem optimizationOverFlows_aux_extraSP {j : ∀ u, Fin (I u).k}
    {i : ∀ u, Fin ((I u).P.table (j u)).size}
    (t : SP E (fun u ↦ (I u).P.tableInput (I u).g (j u))) (ha : SP E (fun u ↦ .rat (a u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .list (edgeCode (I u).g)
      (optimizationOverFlows_aux_extra (I u).P (a u) (j u) (i u))) := by
  have row := t.snd.fst.get (i := i) hi
  have price := t.snd.snd.fractionValues.entry (j := i) hi
  let l := (List.finRange 3) ×ˢ (List.finRange 3)
  let p := fun u (b : Fin 3 × Fin 3) ↦
    let w := ((I u).P.table (j u)).row (i u)
    decide (w.c < a u ∧ b.1 ≠ b.2 ∧ w.q = transfer b.1 b.2)
  have t₃ := (Run.const E 3).finRange
  have ts := optimizationOverFlows_aux_filterList (p := p) (t₃.product t₃) ?_
  · refine ts.listMap ?_
    intro _ r v
    have ends := ((t.fst.pull r).get v.fst).both ((t.fst.pull r).get v.snd)
    exact ends.both ((row.snd.pull r).both (((t.snd.snd.fst.get hi).pull r).both
      ((t.snd.snd.snd.get hi).pull r)))
  · intro D r b
    have good := (price.ltQ ha).pull r
    have ne := (b.fst.eq b.snd).neg
    have test := residualProblem_aux_same (row.fst.pull r) (optimizationOverFlows_aux_transfer b.fst b.snd)
    exact (good.conj (ne.conj test)).iff fun _ ↦ by simp [TableGraph.displayed,Fin.ext_iff]

private theorem optimizationOverFlows_aux_graphSP {J : ∀ i, Finset (Fin (I i).k)}
    (hp : SP E (fun i ↦ (I i).P.input (I i).g)) (ha : SP E (fun i ↦ .rat (a i)))
    (hr : SP E (fun i ↦ .mask (J i))) :
    SP E (fun u ↦ .pricedGraph (I u).g (optimizationOverFlows_aux_network
      (optimizationOverFlows_aux_edges (I u).P (a u) (J u)))) := by
  let enc := fun u (b : EdgeF (I u).G (I u).n) ↦ edgeCode (I u).g b
  have arcs : SP E (fun u ↦ .list (enc u) (optimizationOverFlows_aux_baseEdges (I u).P)) := by
    have x := hp.snd.snd.fst
    have pos := x.snd.fst.snd
    have ts := cellSubroutine_aux_select (p := fun u i ↦ decide (0 < (I u).P.hi i)) pos.len ?_
    · refine ts.listMap ?_
      intro _ r hi
      exact ((x.fst.pull r).get hi).both (((hp.snd.fst.snd.fst.pull r).get hi).both
        (((x.snd.snd.fst.pull r).get hi).both ((x.snd.snd.snd.pull r).get hi)))
    exact pos.len.vec fun D r hi ↦
      ((Run.zeroQ D).ltQ ((pos.pull r).entry hi)).iff fun _ ↦ by simp
  have sel := cellSubroutine_aux_select (p := fun u j ↦ decide (j ∉ J u)) hr.len
    (hr.len.vec fun _ r hj ↦ ((hr.pull r).mem hj).neg)
  let f := fun u (j : Fin (I u).k) ↦ (List.finRange ((I u).P.table j).size).flatMap
    (optimizationOverFlows_aux_extra (I u).P (a u) j)
  have other : SP E (fun u ↦ .list (enc u)
      (((List.finRange (I u).k).filter fun j ↦ decide (j ∉ J u)).flatMap (f u))) := by
    refine sel.flatList fun D r hj ↦ ?_
    have t := (hp.snd.snd.snd.pull r).get hj
    refine t.snd.fst.len.finRange.flatList fun _ s hi ↦ ?_
    exact optimizationOverFlows_aux_extraSP (I := fun i ↦ I i.1.1) (t.pull s)
      (ha.pull (s.trans r)) hi
  have l := arcs.append other
  exact hp.fst.both (((l.len.vec fun _ r hi ↦ ((l.pull r).listGet (i := fun i ↦ i.2) hi).fst.fst).both
    (l.len.vec fun _ r hi ↦ ((l.pull r).listGet (i := fun i ↦ i.2) hi).fst.snd)).both
      (((l.len.vec fun _ r hi ↦ ((l.pull r).listGet (i := fun i ↦ i.2) hi).snd.snd.fst).both
        (l.len.vec fun _ r hi ↦ ((l.pull r).listGet (i := fun i ↦ i.2) hi).snd.snd.snd)).both
          (hp.snd.fst.fst.both
            (l.len.vec fun _ r hi ↦ ((l.pull r).listGet (i := fun i ↦ i.2) hi).snd.fst))))
end

/-! ### The interruption point in the cell algorithm -/

private structure optimizationOverFlows_aux_group where
  G : Type
  [add : AddCommGroup G]
  [fin : Fintype G]

attribute [local instance] optimizationOverFlows_aux_group.add optimizationOverFlows_aux_group.fin

local notation "GrpF" => optimizationOverFlows_aux_group

private theorem optimizationOverFlows_aux_lt (L : AddSubgroup G) (h : L ≠ ⊤) :
    Fintype.card L < Fintype.card G := by
  apply Fintype.card_lt_of_injective_not_surjective (fun x : L ↦ x.val) Subtype.val_injective
  intro hs
  apply h
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hs x
  exact y.property

private theorem optimizationOverFlows_aux_budget (c : GrpF → ℕ) :
    ∃ K : GrpF → ℕ, (∀ i, c i ≤ K i) ∧
      ∀ (i : GrpF) (L : AddSubgroup i.G), L ≠ ⊤ → K ⟨L⟩ ≤ K i := by
  let R := fun i j : GrpF ↦ Fintype.card i.G < Fintype.card j.G
  have wf : WellFounded R := (measure fun i : GrpF ↦ Fintype.card i.G).wf
  let (i : GrpF) : Fintype (AddSubgroup i.G) := Fintype.ofFinite _
  let F := fun i (k : ∀ j, R j i → ℕ) ↦ c i + univ.sup fun L : AddSubgroup i.G ↦
    if h : L ≠ ⊤ then k ⟨L⟩ (optimizationOverFlows_aux_lt L h) else 0
  refine ⟨wf.fix F,fun i ↦ ?_,fun i L h ↦ ?_⟩
  · rw [WellFounded.fix_eq]; exact Nat.le_add_right ..
  rw [WellFounded.fix_eq wf F i]
  refine le_trans ?_ (Nat.le_add_left ..)
  refine le_trans ?_ (le_sup (mem_univ L))
  dsimp only
  rw [dite_eq_left h]

private def optimizationOverFlows_aux_tag (K : GrpF → ℕ) (a : FlowData) : Tag :=
  (Fintype.card a.G,K ⟨a.G⟩)

local notation "tagF" => optimizationOverFlows_aux_tag
local notation "boundF" => Elementary.tower optimizationOverFlows_aux_height
local notation "ordF" => Fintype.card
local notation "TaskF" => cellSubroutine_aux_Input
local notation "reqF" => cellSubroutine_aux_req
local notation "srcF" => cellSubroutine_aux_src
local notation "readyF" => cellSubroutine_aux_ready
local notation "padF" => cellSubroutine_aux_sizeParam

attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin

private def optimizationOverFlows_aux_plainReply (a : FlowData) :=
  OrdinaryFlowOptimum a.g a.P a.b

private def optimizationOverFlows_aux_requestCode (q : FlowData × Bool) :=
  Value.pair (.bit q.2) (sourceOf q.1)

private def optimizationOverFlows_aux_answer (q : FlowData × Bool) :=
  if q.2 then ReplyOf q.1 else optimizationOverFlows_aux_plainReply q.1

private def optimizationOverFlows_aux_legal (K : GrpF → ℕ) (i : FlowData) (q : FlowData × Bool) :=
  if q.2 then Child (tagF K) i q.1 else q.1.P.Valid ∧ tagF K q.1 = tagF K i

local notation "ordAns" => optimizationOverFlows_aux_plainReply
local notation "sendF" => optimizationOverFlows_aux_requestCode
local notation "legalF" => optimizationOverFlows_aux_legal
local notation "answerF" => optimizationOverFlows_aux_answer

private structure optimizationOverFlows_aux_config (K : GrpF → ℕ) : Prop where
  sub : ∀ (i : GrpF) (L : AddSubgroup i.G), L ≠ ⊤ → K ⟨L⟩ ≤ K i
  ordinary : ∀ {Ω : Type 1} (i : Ω → FlowData), (∀ u, (i u).P.Valid) →
    ∃ y, Fast (fun u ↦ tagF K (i u)) (fun u ↦ sourceOf (i u)) y ∧ ∀ u, ordAns (i u) (y u)

local notation "ConfigF" => optimizationOverFlows_aux_config

private abbrev optimizationOverFlows_aux_survivor (i : FlowData) :=
  Survivor i.P (ordF i.G) (boundF (ordF i.G))

private abbrev optimizationOverFlows_aux_branchData (i : FlowData) :=
  Branch i.G i.n i.e i.k

local notation "survF" => optimizationOverFlows_aux_survivor
local notation "brF" => optimizationOverFlows_aux_branchData
local notation "cellsF" => optimizationOverFlows_aux_cells

private def optimizationOverFlows_aux_survTask (i : FlowData) (T : survF i) :
    partitionSubroutine_aux_Input := partitionSubroutine_aux_Input.mk i.G i.g i.n i.e i.k _ _ i.P T

private def optimizationOverFlows_aux_task (i : FlowData) (T : survF i) (B : brF i)
    (S : cellsF T B) (w : Fin (ordF T.L) ≃ T.L) (hb : CellBranch T B) : TaskF :=
  cellSubroutine_aux_Input.mk (optimizationOverFlows_aux_survTask i T) B S.val w hb S.property

private theorem optimizationOverFlows_aux_requests {K : GrpF → ℕ} (hK : ConfigF K)
    (a : FlowData) (T : survF a) (B : brF a) (S : cellsF T B)
    (w : Fin (ordF T.L) ≃ T.L) (hb : CellBranch T B) :
    let u := optimizationOverFlows_aux_task a T B S w hb
    ∃ (r : ℕ) (q : Fin r → FlowData × Bool), reqF u = .vec r (fun i ↦ sendF (q i)) ∧
      (∀ i, legalF K a (q i)) ∧ ∀ v : Fin r → Value,
      (∀ i, answerF (q i) (v i)) → readyF u (.vec r v) := by
  intro u
  let b := cellSubroutine_aux_balance a.P B S.val
  by_cases h : cellSubroutine_aux_yes u
  · let Q := fun i ↦ cellSubroutine_aux_sub hb S.property (cellSubroutine_aux_witness h) (w i)
    refine ⟨ordF T.L,fun i ↦ (⟨_,_,_,_,w,Q i,b⟩,true),?_,?_,?_⟩
    · rw [cellSubroutine_aux_req,dite_eq_left h]; rfl
    · intro i
      exact ⟨cellSubroutine_aux_subValid hb S.property (cellSubroutine_aux_witness h) _,
        (optimizationOverFlows_aux_lt T.L T.proper),
        (hK.sub ⟨a.G⟩ T.L T.proper)⟩
    intro v hv
    choose z he hz using fun i ↦ cellSubroutine_aux_reply
      (show FlowOptimum w (Q i) b (v i) from hv i)
    exact ⟨fun _ ↦ ⟨z,congrArg (Value.vec _) (funext he),hz⟩,fun hn ↦ (hn h).elim⟩
  let Q := cellSubroutine_aux_local T B S.val false
  by_cases cov : cellSubroutine_aux_covered u
  · refine ⟨1,fun _ ↦ (⟨_,_,_,_,a.g,Q,b⟩,false),?_,fun _ ↦
      ⟨cellSubroutine_aux_valid _ _ _ _,rfl⟩,?_⟩
    · rw [cellSubroutine_aux_req,dite_eq_right h,ite_eq_left cov]; rfl
    intro v hv
    obtain ⟨z,he,hz⟩ := cellSubroutine_aux_reply
      (show OrdinaryFlowOptimum a.g Q b (v 0) from hv 0)
    exact ⟨fun ht ↦ (h ht).elim,fun _ _ ↦ ⟨z,congrArg (Value.vec _) (funext fun i ↦
      by rw [Fin.eq_zero i]; exact he),hz⟩⟩
  refine ⟨0,Fin.elim0,?_,fun i ↦ Fin.elim0 i,fun _ _ ↦
    ⟨fun ht ↦ (h ht).elim,fun _ ht ↦ (cov ht).elim⟩⟩
  rw [cellSubroutine_aux_req,dite_eq_right h,ite_eq_right cov]
  exact congrArg (Value.vec _) (funext fun i ↦ Fin.elim0 i)

open optimizationOverFlows_aux_Bound optimizationOverFlows_aux_Fast

private theorem optimizationOverFlows_aux_stage.mono {Ω : Type 1} {m : Ω → Tag}
    {child : Ω → FlowData → Prop} {x : Ω → Value} {P Q : Ω → Value → Prop}
    (h : StageF m child x P) (k : ∀ i y, P i y → Q i y) : StageF m child x Q :=
  h.finish fun _ v hv ↦ ⟨v,arg,fun i ↦ k _ _ (hv i)⟩

section
variable {Ω : Type 1} {K : GrpF → ℕ} (hK : ConfigF K)
  (I : Ω → FlowData)
include hK

private theorem optimizationOverFlows_aux_send (q : Ω → FlowData × Bool)
    (ok : ∀ i, legalF K (I i) (q i)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ sendF (q i)) (fun i ↦ answerF (q i)) := by
  refine .branch (C := fun i ↦ (q i).2 = true) (arg.fst.congr fun _ ↦ by simp) ?_ ?_
  · refine .start arg.snd (.mono (.request (a := fun i : {j // (q j).2 = true} ↦ (q i.val).1) ?_) ?_)
    · intro i; simpa [optimizationOverFlows_aux_legal,i.property] using ok i.val
    intro i y hy; simpa [optimizationOverFlows_aux_answer,i.property] using hy
  have good (i : {j // ¬(q j).2 = true}) :
      (q i.1).1.P.Valid ∧ tagF K (q i.1).1 = tagF K (I i.1) := by
    simpa [optimizationOverFlows_aux_legal,i.property] using ok i.1
  obtain ⟨v,hv,h⟩ := hK.ordinary (fun i : {j // ¬(q j).2 = true} ↦ (q i.1).1) fun i ↦ (good i).1
  rw [show (fun i : {j // ¬(q j).2 = true} ↦ tagF K (q i.val).1) = (fun i ↦ tagF K (I i.val)) from
    funext fun i ↦ (good i).2] at hv
  exact .start arg.snd (.leaf hv fun i ↦ by
    simpa [optimizationOverFlows_aux_answer,i.property] using h i)

end

private theorem optimizationOverFlows_aux_cellSize (a : FlowData) (T : survF a) (B : brF a)
    (S : cellsF T B) (w : Fin (ordF T.L) ≃ T.L) (hb : CellBranch T B) :
    a.P.dimensions ≤ (srcF (optimizationOverFlows_aux_task a T B S w hb)).words := by
  have h := optimizationOverFlows_aux_size a.g a.P
  change _ ≤ (packingInput (ordF a.G) (boundF (ordF a.G)) (cellInput a.g T B S.val w)).words
  unfold packingInput cellInput Survivor.input estimateInput
  simp only [Value.words]
  omega

private theorem optimizationOverFlows_aux_cellStage {Ω : Type 1} {K : GrpF → ℕ}
    (hK : ConfigF K) (I : Ω → FlowData) (T : ∀ i, survF (I i))
    (B : ∀ i, brF (I i)) (S : ∀ i, cellsF (T i) (B i))
    (h : ∀ i, Fin (ordF (T i).L) ≃ (T i).L) (hb : ∀ i, CellBranch (T i) (B i)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ packingInput (ordF (I i).G) (boundF (ordF (I i).G))
        (cellInput (I i).g (T i) (B i) (S i).1 (h i)))
      (fun i ↦ CellAnswer (I i).g (T i) (B i) (S i).1) := by
  let u := fun i ↦ optimizationOverFlows_aux_task (I i) (T i) (B i) (S i) (h i) (hb i)
  let m := fun i ↦ tagF K (I i)
  have size : PB m (fun i ↦ (srcF (u i)).words) (fun i ↦ cellSubroutine_aux_base (u i)) :=
    (base.mono fun i ↦ optimizationOverFlows_aux_cellSize _ _ _ (S i) (h i) (hb i)).add
      (param fun t ↦ padF t.1 (boundF t.1))
  obtain ⟨pre,d,b,hp⟩ := cellSubroutine_aux_pre
  obtain ⟨post,f,g,hf⟩ := cellSubroutine_aux_post
  choose r q eq ok ans using fun i ↦ optimizationOverFlows_aux_requests hK (I i) (T i) (B i) (S i) (h i) (hb i)
  have down := (applyCode size (fun i ↦ hp (u i))).congr eq
  have sends := optimizationOverFlows_aux_send hK (fun i : Steps r ↦ I i.1)
    (fun i ↦ q i.1 i.2) (fun i ↦ ok i.1 i.2)
  have mid := optimizationOverFlows_aux_stage.map (m := m)
    (child := fun i ↦ Child (tagF K) (I i)) (r := r) (v := fun i j ↦ sendF (q i j))
    (A := fun i j ↦ answerF (q i j)) sends
  refine .finish (.save arg (.start down mid)) ?_
  intro U j w hw
  choose y ey hy using hw
  have good (i) : readyF (u (j i)) (y i) := by
    obtain ⟨v,e,ok'⟩ := hy i
    rw [e]; exact ans _ _ ok'
  have card : PB (fun i ↦ m (j i)) (fun i ↦ (Value.pair (srcF (u (j i))) (y i)).words)
      (fun i ↦ cellSubroutine_aux_base (u (j i)) + (y i).words) :=
    ((size.pull j).enlarge fun _ ↦ by simp only [Value.words]; omega).add (base.mono fun _ ↦ by
      simp only [Value.words]; omega)
  obtain ⟨v,run,hv⟩ := call (.const f) (.const g) (.const 1) card
    (fun i ↦ hf _ _ (good i))
  exact ⟨v,(arg.congr ey).comp run,hv⟩

/-! ### Ordering the cells and numbering the subgroup -/

private def optimizationOverFlows_aux_reps (T : Survivor P m κ) (B : Branch G n e k) :=
  univ.filter fun i : Fin n ↦ ∀ j, j ∈ (optimizationOverFlows_aux_cell T B i).val → i ≤ j

local notation "repsF" => optimizationOverFlows_aux_reps
local notation "cellF" => optimizationOverFlows_aux_cell

private def optimizationOverFlows_aux_order (T : Survivor P m κ) (B : Branch G n e k) :
    Fin (repsF T B).card ≃ cellsF T B := by
  let R := repsF T B
  let f := R.orderEmbOfFin rfl
  have h (i) := (mem_filter.mp (R.orderEmbOfFin_mem rfl i)).2
  refine Equiv.ofBijective (fun i ↦ cellF T B (f i)) ⟨?_,?_⟩
  · intro i j eq
    exact f.injective (le_antisymm (h i _ ((optimizationOverFlows_aux_member _ _).mpr eq))
      (h j _ ((optimizationOverFlows_aux_member _ _).mpr eq.symm)))
  intro S
  have ne : S.val.Nonempty := ⟨_,S.property.choose_spec.1⟩
  let x := S.val.min' ne
  have hx : S = cellF T B x := (optimizationOverFlows_aux_member _ _).mp (min'_mem _ _)
  have hr : x ∈ R := mem_filter.mpr ⟨mem_univ _,fun y hy ↦ min'_le _ _ (hx.symm ▸ hy)⟩
  have im : x ∈ Set.range f := by rw [show f = R.orderEmbOfFin rfl from rfl,range_orderEmbOfFin]; exact hr
  obtain ⟨i,hi⟩ := im
  exact ⟨i,(congrArg (cellF T B) hi).trans hx.symm⟩

local notation "orderF" => optimizationOverFlows_aux_order

private theorem optimizationOverFlows_aux_number (g : Fin m ≃ G) (L : AddSubgroup G) :
    ∃ h : Fin (ordF L) ≃ L, (Value.vec (ordF L) fun i ↦ .groupIndex g (h i).val) =
      .vec (Toll.mask g L).card fun i ↦ .idx ((Toll.mask g L).orderEmbOfFin rfl i).val := by
  let R := Toll.mask g L
  let f := R.orderEmbOfFin rfl
  let p := fun i ↦ (⟨g (f i),(mem_filter.mp (R.orderEmbOfFin_mem rfl i)).2⟩ : L)
  have bij : Function.Bijective p := by
    refine ⟨fun _ _ h ↦ f.injective (g.injective (congrArg Subtype.val h)),?_⟩
    intro x
    have hr : g.symm x.val ∈ R := by simp [R,Toll.mask,x.property]
    have im : g.symm x.val ∈ Set.range f := by
      rw [show f = R.orderEmbOfFin rfl from rfl,range_orderEmbOfFin]; exact hr
    obtain ⟨i,hi⟩ := im
    exact ⟨i,Subtype.ext ((congrArg g hi).trans (g.apply_symm_apply _))⟩
  let e := Equiv.ofBijective p bij
  have eq : R.card = ordF L := by simpa using Fintype.card_congr e
  have cast (a b : ℕ) (he : a = b) (E : Fin a ≃ L) :
      ∃ h : Fin b ≃ L, (Value.vec b fun i ↦ .groupIndex g (h i).val) =
        .vec a fun i ↦ .groupIndex g (E i).val := by subst b; exact ⟨E,rfl⟩
  obtain ⟨h,hh⟩ := cast _ _ eq e
  refine ⟨h,hh.trans (congrArg (Value.vec _) (funext fun i ↦ ?_))⟩
  exact congrArg (fun j : Fin m ↦ Value.idx j.val) (g.symm_apply_apply (f i))

open Graphic

private def optimizationOverFlows_aux_branchInput (i : FlowData) (T : survF i) (B : brF i) :=
  packingInput (ordF i.G) (boundF (ordF i.G)) (.pair (T.input i.g) (B.input i.g))

local notation "brIn" => optimizationOverFlows_aux_branchInput

section
variable {Ω : Type 1} {I : Ω → FlowData} {T : ∀ i, survF (I i)} {B : ∀ i, brF (I i)}

private theorem optimizationOverFlows_aux_masks {E : Env Ω}
    (a : SP E (fun i ↦ brIn (I i) (T i) (B i)))
    (hb : ∀ i, CellBranch (T i) (B i))
    (hm : Time E.N fun i ↦ 2^ordF (I i).G)
    (hz : Time E.N fun i ↦ 2^(Z (ordF (I i).G)+1)) :
    SP E (fun i ↦ .vec (repsF (T i) (B i)).card fun j ↦ .mask (orderF (T i) (B i) j).val) := by
  let t := fun i ↦ optimizationOverFlows_aux_survTask (I i) (T i)
  obtain ⟨req,_⟩ := partitionSubroutine_aux_prepare (r := t) (a.fst.both a.snd.fst) hm hz
  have hd : SP E (fun i ↦ .rats (T i).dist) :=
    req.snd.snd.snd.fractionValues.congr fun i ↦ by rw [partitionSubroutine_aux_distEq]; rfl
  have n : SP E (fun i ↦ .idx (I i).n) := a.snd.fst.fst.fst.fst
  have w : SP E (fun i ↦ .vec (I i).n fun j ↦ .mask (cellF (T i) (B i) j).val) := by
    refine n.vec fun _ r hj ↦ (n.pull r).mask fun D s hl ↦ ?_
    have run := partitionSubroutine_aux_sameRun (E := D) (r := fun i ↦ t i.1.1)
      (x := fun i ↦ i.2) (y := fun i ↦ i.1.2) (ps := fun i ↦ (B i.1.1).pairs)
      (n.pull (s.trans r)) (req.snd.snd.fst.pull (s.trans r)) (hd.pull (s.trans r))
      (a.snd.snd.fst.pull (s.trans r)) (fun i ↦ (hb i.1.1).2.1) hl (hj.pull s)
    exact run.iff fun _ ↦ by
      simp only [optimizationOverFlows_aux_cell,mem_filter,mem_univ,true_and]
      exact optimizationOverFlows_aux_signature_eq.symm
  have rep : SP E (fun i ↦ .mask (repsF (T i) (B i))) := by
    refine n.mask fun _ r hj ↦ ?_
    have z := (w.pull r).get (i := fun i ↦ i.2) hj
    refine ((n.pull r).all (R := fun (i : Steps (fun z ↦ (I z).n)) (j : Fin (I i.1).n) ↦ j ∈ (cellF (T i.1) (B i.1) i.2).val → i.2 ≤ j)
      ?_).iff fun _ ↦ by simp [optimizationOverFlows_aux_reps]
    exact fun _ s hl ↦ ((z.pull s).mem hl).imp ((hj.pull s).le hl)
  exact optimizationOverFlows_aux_filter rep w

private theorem optimizationOverFlows_aux_cellInputs (K : GrpF → ℕ)
    (hb : ∀ i, CellBranch (T i) (B i)) :
    ∃ h : ∀ i, Fin (ordF (T i).L) ≃ (T i).L,
      Fast (fun i ↦ tagF K (I i)) (fun i ↦ brIn (I i) (T i) (B i))
        (fun i ↦ .vec (repsF (T i) (B i)).card fun j ↦
          packingInput (ordF (I i).G) (boundF (ordF (I i).G))
            (cellInput (I i).g (T i) (B i) (orderF (T i) (B i) j).val (h i))) := by
  choose h he using fun i ↦ optimizationOverFlows_aux_number (I i).g (T i).L
  let x := fun i ↦ brIn (I i) (T i) (B i)
  let p := fun t : Tag ↦ 2^t.1 + 2^(Z t.1+1)
  let E := Certificates.make (fun i ↦ (x i).words + p (tagF K (I i))) x
    (Small.base.mono fun _ ↦ Nat.le_add_right ..)
  have a : SP E x := Run.arg E
  have masks := optimizationOverFlows_aux_masks a hb
    (Small.base.mono fun _ ↦ (Nat.le_add_right ..).trans (Nat.le_add_left ..))
    (Small.base.mono fun _ ↦ (Nat.le_add_left ..).trans (Nat.le_add_left ..))
  have L : SP E (fun i ↦ .mask (Toll.mask (I i).g (T i).L)) := a.snd.fst.snd.fst
  have num := (L.card.vec (x := fun i j ↦ .idx ((Toll.mask (I i).g (T i).L).orderEmbOfFin
      rfl j).val) (fun _ r hj ↦ optimizationOverFlows_aux_select (i := fun i ↦ i.2)
        (L.pull r) hj)).congr (fun i ↦ (he i).symm)
  exact ⟨h,padded (param p) (masks.len.vec fun _ r hj ↦ (a.fst.pull r).both
    ((a.snd.fst.pull r).both ((a.snd.snd.pull r).both
      (((masks.pull r).get (i := fun i ↦ i.2) hj).both (num.pull r)))))⟩

end

/-! ### Bounded products of the local answer lists -/

private def optimizationOverFlows_aux_fits {r m : ℕ} (d : Fin r → ℕ) (w : List (Fin m)) :=
  w.length = r ∧ ∀ i : Fin r, ∃ j : Fin w.length, j.val = i.val ∧ (w.get j).val < d i

local notation "fitsF" => optimizationOverFlows_aux_fits
local notation "wordsF" => coverByPairsOfBalls_aux_lists

private def optimizationOverFlows_aux_digits {r : ℕ} (d : Fin r → ℕ)
    (a : ∀ i, Fin (d i)) := Value.vec r fun j ↦ .idx (a j).val

local notation "digitsF" => optimizationOverFlows_aux_digits

private theorem optimizationOverFlows_aux_product {r m : ℕ} {d : Fin r → ℕ} (h : ∀ i, d i ≤ m) :
    ∃ l : List (∀ i, Fin (d i)), (∀ a, a ∈ l) ∧
      Value.list (Value.list (fun i : Fin m ↦ .idx i.val))
        ((wordsF (List.finRange m) r).filter (fun w ↦ decide (fitsF d w))) =
      Value.list (digitsF d) l := by
  let W := (wordsF (List.finRange m) r).filter (fun w ↦ decide (fitsF d w))
  have read (t : Fin W.length) : ∃ a : ∀ i, Fin (d i),
      Value.list (fun i : Fin m ↦ .idx i.val) (W.get t) = digitsF d a := by
    obtain ⟨len,ok⟩ := of_decide_eq_true (List.mem_filter.mp (W.get_mem t)).2
    choose j hj hj' using ok
    refine ⟨fun i ↦ ⟨_,hj' i⟩,Value.vec_eq len fun i k he ↦ ?_⟩
    rw [show i = j k from Fin.ext (he.trans (hj k).symm)]
  choose a ha using read
  refine ⟨List.ofFn a,?_,Value.vec_eq List.length_ofFn.symm ?_⟩
  · intro u
    let b := fun i ↦ (⟨(u i).val,(u i).isLt.trans_le (h i)⟩ : Fin m)
    have hw : List.ofFn b ∈ W := by
      refine List.mem_filter.mpr ⟨coverByPairsOfBalls_aux_member.mpr (by simp),decide_eq_true ?_⟩
      refine ⟨List.length_ofFn,fun i ↦ ⟨⟨i.val,by simp⟩,rfl,?_⟩⟩
      simp [b]
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hw
    have eq := ha j
    rw [hj,show Value.list (fun i : Fin m ↦ .idx i.val) (List.ofFn b) = digitsF d u from
      Value.vec_eq List.length_ofFn fun i k he ↦ by simp [b,he]] at eq
    have ea : a j = u := by
      have he := (Value.vec.inj eq).2
      have e : (fun i ↦ Value.idx (u i).val) = fun i ↦ .idx (a j i).val := eq_of_heq he
      exact funext fun i ↦ Fin.ext (Value.idx.inj (congrFun e i)).symm
    exact List.mem_ofFn.mpr ⟨j,ea⟩
  · intro i j he
    rw [ha i]
    simp [← he]

private theorem optimizationOverFlows_aux_productRun {Ω : Type*} {E : Env Ω}
    {r m : Ω → ℕ} {d : ∀ u, Fin (r u) → ℕ}
    (hd : SP E (fun u ↦ .vec (r u) fun i ↦ .idx (d u i)))
    (hm : SP E (fun u ↦ .idx (m u))) (h : ∀ u i, d u i ≤ m u)
    (ht : Time E.N fun u ↦ (m u+1)^(r u)) :
    ∃ l : ∀ u, List (∀ i, Fin (d u i)), (∀ u a, a ∈ l u) ∧
      SP E (fun u ↦ .list (digitsF (d u)) (l u)) := by
  choose l all hl using fun u ↦ optimizationOverFlows_aux_product (h u)
  have w := coverByPairsOfBalls_aux_listsRun hm.finRange hd.len (by simpa using ht)
  refine ⟨l,all,(optimizationOverFlows_aux_filterList
    (p := fun u w ↦ decide (fitsF (d u) w)) w ?_).congr hl⟩
  intro D s v
  let W := fun u ↦ wordsF (List.finRange (m u)) (r u)
  let word := fun i : Scan W ↦ (W i.1).get i.2
  let R := fun (i : Scan W) (k : Fin (r i.1)) ↦
    ∃ j : Fin (word i).length, j.val = k.val ∧ ((word i).get j).val < d i.1 k
  refine ((v.len.eq (hd.len.pull s)).conj ((hd.len.pull s).all (R := R) ?_)).iff fun _ ↦ Iff.rfl
  intro F t hi
  refine (v.len.pull t).any (R := fun i j ↦ j.val = i.2.val ∧
    ((word i.1).get j).val < d i.1.1 i.2) fun _ z hj ↦ ?_
  have x := (v.pull (z.trans t)).listGet (i := fun i ↦ i.2) hj
  have y := (hd.pull ((z.trans t).trans s)).get (i := fun i ↦ i.1.2) (hi.pull z)
  exact (hj.eq (hi.pull z)).conj (x.lt y)

private abbrev optimizationOverFlows_aux_assignment (i : FlowData) :=
  TableAssignment i.G i.e i.k

local notation "AssignF" => optimizationOverFlows_aux_assignment
local notation "joinF" => optimizationOverFlows_aux_join

section
variable {Ω : Type 1} {E : Env Ω} {I : Ω → FlowData} {T : ∀ i, survF (I i)}
    {B : ∀ i, brF (I i)} {A : ∀ i, cellsF (T i) (B i) → AssignF (I i)}

private theorem optimizationOverFlows_aux_lookup
    (hs : SP E (fun i ↦ .vec (repsF (T i) (B i)).card fun j ↦
      .mask (orderF (T i) (B i) j).val))
    (ha : SP E (fun i ↦ .vec (repsF (T i) (B i)).card fun j ↦
      flowOutput (I i).g (A i (orderF (T i) (B i) j))))
    {x : ∀ i, Fin (I i).n} (hx : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ flowOutput (I i).g (A i (cellF (T i) (B i) (x i)))) := by
  let R := fun i j ↦ x i ∈ (orderF (T i) (B i) j).val
  have h (i) : ∃ j, R i j := ⟨_,(optimizationOverFlows_aux_member _ _).mpr
    ((orderF (T i) (B i)).apply_symm_apply _)⟩
  have p := hs.len.selectIndex (R := R) h (fun _ r hj ↦
    ((hs.pull r).get (i := fun i ↦ i.2) hj).mem (hx.pull r))
  exact (ha.get (i := fun i ↦ pick (h i)) p).congr fun i ↦
    congrArg (fun S ↦ flowOutput (I i).g (A i S))
      ((optimizationOverFlows_aux_member _ _).mp (pick_spec (h i)))

private theorem optimizationOverFlows_aux_joinRun
    (hp : SP E (fun i ↦ (I i).P.input (I i).g))
    (hb : SP E (fun i ↦ (B i).input (I i).g))
    (hs : SP E (fun i ↦ .vec (repsF (T i) (B i)).card fun j ↦
      .mask (orderF (T i) (B i) j).val))
    (ha : SP E (fun i ↦ .vec (repsF (T i) (B i)).card fun j ↦
      flowOutput (I i).g (A i (orderF (T i) (B i) j))))
    (ok : ∀ i S, LocalChoice (I i).P (B i) S.val (A i S)) :
    SP E (fun i ↦ flowOutput (I i).g (joinF (B i) (A i))) := by
  have f := hb.snd.snd.snd.snd
  have v := hb.snd.snd.snd.fst
  have g := residualProblem_aux_group hp.snd.fst.fst
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) (f.fst.len.vector ?_)
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) (v.len.vec ?_) (v.len.vec ?_))
  · intro D r hi
    have tail := ((hp.snd.snd.fst.fst.pull r).get (i := fun i ↦ i.2) hi).fst
    have a := optimizationOverFlows_aux_lookup (hs.pull r) (ha.pull r) tail
    refine (((f.fst.pull r).get (i := fun i ↦ i.2) hi).addQ
      (a.fst.get (i := fun i ↦ i.2) hi)).congr fun i ↦ ?_
    rw [optimizationOverFlows_aux_arc (ok i.1),Int.cast_add]
  · intro D r hj
    have owner := (v.pull r).get (i := fun i ↦ i.2) hj
    have a := optimizationOverFlows_aux_lookup (hs.pull r) (ha.pull r) owner
    have z := (f.snd.fst.pull r).get (i := fun i ↦ i.2) hj
    have w := a.snd.fst.get (i := fun i ↦ i.2) hj
    refine (Run.const D 3).vector fun _ s hk ↦ ?_
    refine (((z.pull s).get (i := fun i ↦ i.2) hk).addQ
      ((w.pull s).get (i := fun i ↦ i.2) hk)).congr fun i ↦ ?_
    have eq := congrArg (fun b ↦ b.1 i.2) (optimizationOverFlows_aux_entry (ok i.1.1) i.1.2)
    exact congrArg Value.rat ((Int.cast_add _ _).symm.trans (congrArg Int.cast eq.symm))
  · intro D r hj
    have owner := (v.pull r).get (i := fun i ↦ i.2) hj
    have a := optimizationOverFlows_aux_lookup (hs.pull r) (ha.pull r) owner
    have z := (f.snd.snd.pull r).get (i := fun i ↦ i.2) hj
    have w := a.snd.snd.get (i := fun i ↦ i.2) hj
    refine ((g.pull r).plus z w).congr fun i ↦ ?_
    exact congrArg (Value.element (I i.1).g)
      (congrArg (fun b ↦ b.2.1) (optimizationOverFlows_aux_entry (ok i.1) i.2)).symm
end

private def optimizationOverFlows_aux_detail (i : FlowData) (Y : AssignF i) :=
  Value.pair (flowOutput i.g Y) (.pair (.groupIndex i.g (totalLabel i.P Y)) (.rat (i.P.cost Y)))

private def optimizationOverFlows_aux_record (i : FlowData) (Y : AssignF i) :=
  Value.pair (flowOutput i.g Y) (.rat (i.P.cost Y))

local notation "detF" => optimizationOverFlows_aux_detail
local notation "recF" => optimizationOverFlows_aux_record

private def optimizationOverFlows_aux_listOK (i : FlowData) (sound want : AssignF i → Prop)
    (y : Value) :=
  ∃ l : List (AssignF i), y = .list (recF i) l ∧ (∀ Y ∈ l, sound Y) ∧
    ∀ X, Chosen i.P X → want X → ∃ Y ∈ l, i.P.cost Y ≤ i.P.cost X

local notation "listOK" => optimizationOverFlows_aux_listOK

private def optimizationOverFlows_aux_made (i : FlowData) (T : survF i) (B : brF i)
    (Y : AssignF i) :=
  Labelled i.P (.inl 0) 0 Y ∧
    ∃ xs : cellsF T B → List (AssignF i),
      (∀ S, (xs S).length ≤ ordF i.G ∧ CellAnswer i.g T B S.val (.list (detF i) (xs S))) ∧
      ∃ A, (∀ S, A S ∈ xs S) ∧ Y = joinF B A

local notation "madeF" => optimizationOverFlows_aux_made

section
variable {Ω : Type 1} {I : Ω → FlowData} {T : ∀ i, survF (I i)}
    {B : ∀ i, brF (I i)} {K : GrpF → ℕ}

private theorem optimizationOverFlows_aux_priceFilter {x : Ω → Value}
    {l : ∀ i, List (AssignF (I i))}
    (hp : Fast (fun i ↦ tagF K (I i)) x (fun i ↦ (I i).P.input (I i).g))
    (hl : Fast (fun i ↦ tagF K (I i)) x (fun i ↦ .list (flowOutput (I i).g) (l i)))
    (ok : ∀ i Y, Y ∈ l i → (I i).P.Choices Y) :
    Fast (fun i ↦ tagF K (I i)) x (fun i ↦ .list (recF (I i))
      ((l i).filter fun Y ↦ decide (totalLabel (I i).P Y = (I i).P.target))) := by
  refine (hp.pair hl).comp (ofISP ?_)
  let v := fun i ↦ Value.pair ((I i).P.input (I i).g) (.list (flowOutput (I i).g) (l i))
  let E := envOf v
  have a : SP E v := Run.arg _
  have hs : ∀ u, E.oracle u = silent := fun _ ↦ rfl
  have h : ISP E (fun i ↦ .list (detF (I i)) (l i)) := by
    refine (a.snd.len.integer hs).vec fun D r hj ↦ ?_
    exact cellSubroutine_aux_write (Y := fun i ↦ (l i.1).get i.2) (a.fst.pull r)
      ((a.snd.pull r).listGet (i := fun i ↦ i.2) hj)
      (fun i ↦ ok _ _ (List.get_mem ..)) (r.silent hs)
  refine h.share hs fun D r hw ↦ ?_
  have b := optimizationOverFlows_aux_filterList
    (p := fun i Y ↦ decide (totalLabel (I i).P Y = (I i).P.target)) hw
    (fun _ s y ↦ y.snd.fst.elementEq (a.fst.snd.fst.snd.snd.pull (s.trans r)))
  refine (b.len.integer (r.silent hs)).vec fun _ s hj ↦ ?_
  have y := (b.pull s).listGet (i := fun i ↦ i.2) hj
  exact (y.fst.both y.snd.snd).integer (s.silent (r.silent hs))

private def optimizationOverFlows_aux_combineInput (i : FlowData) (T : survF i) (B : brF i)
    (xs : cellsF T B → List (AssignF i)) :=
  Value.pair (brIn i T B) (.vec (repsF T B).card fun j ↦
    .list (detF i) (xs (orderF T B j)))

local notation "combineF" => optimizationOverFlows_aux_combineInput

private theorem optimizationOverFlows_aux_allChoices
    (K : GrpF → ℕ) (xs : ∀ i, cellsF (T i) (B i) → List (AssignF (I i)))
    (hb : ∀ i, CellBranch (T i) (B i))
    (len : ∀ i S, (xs i S).length ≤ ordF (I i).G)
    (good : ∀ i S A, A ∈ xs i S → LocalChoice (I i).P (B i) S.val A) :
    ∃ l : ∀ i, List (AssignF (I i)),
      Fast (fun i ↦ tagF K (I i)) (fun i ↦ combineF (I i) (T i) (B i) (xs i))
        (fun i ↦ .list (flowOutput (I i).g) (l i)) ∧
      ∀ i Y, Y ∈ l i ↔ ∃ A, (∀ S, A S ∈ xs i S) ∧ Y = joinF (B i) A := by
  let m := fun i ↦ tagF K (I i)
  let x := fun i ↦ combineF (I i) (T i) (B i) (xs i)
  let r := fun i ↦ (repsF (T i) (B i)).card
  let f := fun i ↦ orderF (T i) (B i)
  let d := fun i j ↦ (xs i (f i j)).length
  let pad := fun t : Tag ↦ 2^t.1 + 2^(Z t.1+1) + (t.1+1)^(2^(2*Ξ₄ t.1 (Θ t.1 (boundF t.1))))
  let E := Certificates.make (fun i ↦ (x i).words + pad (m i)) x
    (Small.base.mono fun _ ↦ Nat.le_add_right ..)
  have a : SP E x := Run.arg _
  have masks := optimizationOverFlows_aux_masks a.fst hb
    (Small.base.mono fun _ ↦ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans
      (Nat.le_add_left ..))
    (Small.base.mono fun _ ↦ ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans
      (Nat.le_add_left ..))
  have lens : SP E (fun i ↦ .vec (r i) fun j ↦ .idx (d i j)) :=
    a.snd.len.vec fun _ s hj ↦ ((a.snd.pull s).get (i := fun i ↦ i.2) hj).len
  have time : Time E.N fun i ↦ (ordF (I i).G + 1)^(r i) := by
    refine Small.base.mono fun i ↦ ?_
    have hr : r i ≤ 2^(2*Ξ₄ (m i).1 (Θ (m i).1 (boundF (m i).1))) := by
      have ht := optimizationOverFlows_aux_count (hb i)
      rw [← Fintype.card_congr (f i),Fintype.card_fin] at ht
      exact ht
    exact (Nat.pow_le_pow_right (by omega) hr).trans
      ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  obtain ⟨words,all,run⟩ := optimizationOverFlows_aux_productRun lens a.fst.fst.fst
    (fun i j ↦ len i (f i j)) time
  let A := fun i (w : ∀ j, Fin (d i j)) S ↦
    (xs i (f i ((f i).symm S))).get (w ((f i).symm S))
  have getA (i w j) : A i w (f i j) = (xs i (f i j)).get (w j) :=
    congrArg (fun k ↦ (xs i (f i k)).get (w k)) ((f i).symm_apply_apply j)
  have mem (i w S) : A i w S ∈ xs i S := by
    obtain ⟨j,rfl⟩ := (f i).surjective S
    rw [getA]; exact List.get_mem ..
  let Y := fun i w ↦ joinF (B i) (A i w)
  refine ⟨fun i ↦ (words i).map (Y i),padded (param pad) ?_,?_⟩
  · refine run.listMap fun D s hw ↦ ?_
    have vals : SP D (fun i ↦ .vec (r i.1) fun j ↦ flowOutput (I i.1).g
        (A i.1 ((words i.1).get i.2) (f i.1 j))) := by
      refine hw.len.vec fun _ t hj ↦ ?_
      have ind := (hw.pull t).get (i := fun i ↦ i.2) hj
      have rows := (a.snd.pull (t.trans s)).get (i := fun i ↦ i.2) hj
      refine (rows.listGet (i := fun i ↦ (words i.1.1).get i.1.2 i.2) ind).fst.congr
        fun i ↦ ?_
      rw [getA]
    exact optimizationOverFlows_aux_joinRun (a.fst.snd.fst.fst.fst.pull s)
      (a.fst.snd.snd.pull s) (masks.pull s) vals (fun i S ↦ good _ _ _ (mem _ _ _))
  intro i Z
  rw [List.mem_map]
  constructor
  · rintro ⟨w,_,rfl⟩; exact ⟨A i w,mem i w,rfl⟩
  rintro ⟨U,hU,rfl⟩
  choose w hw using fun j ↦ List.mem_iff_get.mp (hU (f i j))
  refine ⟨w,all i w,congrArg (joinF (B i)) (funext fun S ↦ ?_)⟩
  obtain ⟨j,rfl⟩ := (f i).surjective S
  rw [getA,hw]
end

private theorem optimizationOverFlows_aux_branchStage {Ω : Type 1} {K : GrpF → ℕ}
    (hK : ConfigF K) (I : Ω → FlowData) (T : ∀ i, survF (I i))
    (B : ∀ i, brF (I i)) (hb : ∀ i, CellBranch (T i) (B i)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ brIn (I i) (T i) (B i))
      (fun i ↦ listOK (I i) (madeF (I i) (T i) (B i)) (Preserved (T i) (B i))) := by
  let r := fun i ↦ (repsF (T i) (B i)).card
  let f := fun i ↦ orderF (T i) (B i)
  obtain ⟨h,inputs⟩ := optimizationOverFlows_aux_cellInputs K hb
  let cell := fun i j ↦ CellAnswer (I i).g (T i) (B i) (f i j).val
  have run := optimizationOverFlows_aux_cellStage hK (fun i : Steps r ↦ I i.1)
    (fun i ↦ T i.1) (fun i ↦ B i.1) (fun i ↦ f i.1 i.2)
    (fun i ↦ h i.1) (fun i ↦ hb i.1)
  refine .finish (.save arg (.start inputs (.map (A := cell) run))) ?_
  intro U j v hv
  choose y ey w ew ans using hv
  let g := fun i ↦ f (j i)
  choose xs len ex good matchesX using fun i S ↦ ans i ((g i).symm S)
  have valid (i S A) (ha : A ∈ xs i S) : LocalChoice (I (j i)).P (B (j i)) S.val A := by
    simpa [g] using good i S A ha
  have flow := optimizationOverFlows_aux_allChoices K xs (fun i ↦ hb (j i)) len valid
  obtain ⟨l,hl,mem⟩ := flow
  let m := fun i ↦ tagF K (I (j i))
  have a : Fast m v (fun i ↦ optimizationOverFlows_aux_combineInput
      (I (j i)) (T (j i)) (B (j i)) (xs i)) := by
    refine arg.congr fun i ↦ ?_
    rw [ey,ew]
    refine congrArg (Value.pair _) (congrArg (Value.vec _) (funext fun k ↦ ?_))
    exact (congrArg (w i) ((g i).symm_apply_apply k).symm).trans (ex i (g i k))
  have feas (i Y) (hY : Y ∈ l i) : ResidualFlow (I (j i)).P Y := by
    obtain ⟨A,hA,rfl⟩ := (mem i Y).mp hY
    exact optimizationOverFlows_aux_feasible (hb _) (fun S ↦ valid i S _ (hA S))
  have out := optimizationOverFlows_aux_priceFilter (I := fun i ↦ I (j i))
    a.fst.snd.fst.fst.fst (a.comp hl) (fun i Y hy ↦ (feas i Y hy).2)
  refine ⟨_,out,fun i ↦ ⟨_,rfl,?_,?_⟩⟩
  · intro Y hy
    obtain ⟨hin,he⟩ := List.mem_filter.mp hy
    refine ⟨⟨feas _ _ hin,of_decide_eq_true he⟩,xs i,fun S ↦ ⟨len i S,?_⟩,(mem i Y).mp hin⟩
    have ok := ans i ((g i).symm S)
    rw [ex i S] at ok
    simp only [cell,g,Equiv.apply_symm_apply] at ok
    exact ok
  intro X hx hpres
  choose A ma gain price using fun S ↦ matchesX i S X hx hpres
  have same (S) : totalLabel (I (j i)).P (A S) =
      totalLabel (I (j i)).P (inCell (I (j i)).P (B (j i)) S.val X) := by
    simpa [g] using gain S
  have cheap (S) : (I (j i)).P.cost (A S) ≤
      (I (j i)).P.cost (inCell (I (j i)).P (B (j i)) S.val X) := by
    simpa [g] using price S
  obtain ⟨ok,le⟩ := optimizationOverFlows_aux_match (hb _) hx hpres
    (fun S ↦ valid i _ _ (ma S)) same cheap
  exact ⟨_,List.mem_filter.mpr ⟨(mem i _).mpr ⟨A,ma,rfl⟩,decide_eq_true ok.2⟩,le⟩

private theorem optimizationOverFlows_aux_collect {Ω : Type 1} {K : GrpF → ℕ}
    (I : Ω → FlowData) {r : Ω → ℕ} {x : ∀ i, Fin (r i) → Value}
    {S W : ∀ i, Fin (r i) → AssignF (I i) → Prop}
    {F H : ∀ i, AssignF (I i) → Prop}
    (h : StageF (fun i : Steps r ↦ tagF K (I i.1)) (fun i ↦ Child (tagF K) (I i.1))
      (fun i ↦ x i.1 i.2) (fun i ↦ listOK (I i.1) (S i.1 i.2) (W i.1 i.2)))
    (ok : ∀ i j Y, S i j Y → F i Y)
    (keep : ∀ i X, Chosen (I i).P X → H i X → ∃ j, W i j X) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ .vec _ (x i)) (fun i ↦ listOK (I i) (F i) (H i)) := by
  refine .finish (.map (A := fun i j ↦ listOK (I i) (S i j) (W i j)) h) ?_
  intro U j y hy
  choose w ew hw using hy
  choose l el good complete using hw
  let z := fun i ↦ (List.ofFn (l i)).flatten
  have mem (i Y) : Y ∈ z i ↔ ∃ k, Y ∈ l i k := by simp [z,List.mem_flatten]
  refine ⟨fun i ↦ .list (recF (I (j i))) (z i),ofSP ?_,
    fun i ↦ ⟨z i,rfl,?_,?_⟩⟩
  · refine Run.flattenList (optimizationOverFlows_aux_frame.vector (v := l)
      (enc := fun i ↦ Value.list (recF (I (j i)))) ?_)
    exact (Run.arg _).congr fun i ↦ (ew i).trans (congrArg (Value.vec _) (funext (el i)))
  · intro Y hin
    obtain ⟨k,hk⟩ := (mem i Y).mp hin
    exact ok _ k _ (good i k Y hk)
  intro X hx hX
  obtain ⟨k,hk⟩ := keep (j i) X hx hX
  obtain ⟨Y,hy,le⟩ := complete i k X hx hk
  exact ⟨Y,(mem i Y).mpr ⟨k,hy⟩,le⟩

/-! ### Running the two tests on the estimate grid -/

private theorem optimizationOverFlows_aux_tower (h : ℕ) : Computable (Elementary.tower h) := by
  induction h with
  | zero => exact Primrec.nat_add.to_comp.comp Computable.id (.const 2)
  | succ h ih => exact optimizationOverFlows_aux_pow (.const 2) ih

private theorem optimizationOverFlows_aux_towerRun {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
    (h : ℕ) (hn : SP E (fun i ↦ .idx (n i)))
    (ht : Time E.N fun i ↦ Elementary.tower h (n i)) :
    SP E (fun i ↦ .idx (Elementary.tower h (n i))) := by
  induction h with
  | zero => exact hn.add (Run.const E 2)
  | succ h ih =>
    exact partitionSubroutine_aux_powerRun (ih (ht.mono fun i ↦
      (Nat.lt_two_pow_self (n := Elementary.tower h (n i))).le)) ht

private theorem optimizationOverFlows_aux_listen {Ω : Type 1} {K : GrpF → ℕ}
    {I : Ω → FlowData} {x : Ω → Value} {p : ICode} {d b : ℕ × ℕ → ℕ} {P : Ω → Value → Prop}
    (hd : Computable d) (hb : Computable b)
    (size : ∀ i, (I i).P.dimensions ≤ (x i).words)
    (h : ∀ i, let m := ordF (I i).G
      Runs p (d (m,boundF m)) (b (m,boundF m)) (I i).P.dimensions (x i) (P i)) :
    ∃ y, Fast (fun i ↦ tagF K (I i)) x y ∧
      ∀ i, (∃ t, IExec p (x i) t (y i)) ∧ P i (y i) := by
  have pair := Computable.id.pair (optimizationOverFlows_aux_tower optimizationOverFlows_aux_height)
  refine call (p := p) (m := fun i ↦ tagF K (I i))
    (P := fun i y ↦ (∃ t, IExec p (x i) t y) ∧ P i y) (hd.comp pair) (hb.comp pair) (.const 1) (base.mono size) fun i ↦ ?_
  obtain ⟨t,y,e,c,s,w,r⟩ := h i
  exact ⟨t,y,e,c,s,w,⟨t,e⟩,r⟩

private def optimizationOverFlows_aux_packed (i : FlowData) (x : Value) :=
  packingInput (ordF i.G) (boundF (ordF i.G)) x

private def optimizationOverFlows_aux_pass (i : FlowData) (T : survF i) :=
  ∃ t, IExec (Classical.choose testingCostEstimate)
    (optimizationOverFlows_aux_packed i (estimateInput i.g i.P T.zHat T.reserved T.H T.D))
    t (withResult (.pair (subgroupInput i.g T.L) (.fractions T.y)))

private def optimizationOverFlows_aux_close (i : FlowData) (w : Fractions 1) (X : AssignF i) :=
  i.P.cost X ≤ w.val 0 ∧ w.val 0 ≤ 2*i.P.cost X

private def optimizationOverFlows_aux_found (i : FlowData) (Y : AssignF i) :=
  ∀ sub, optimizationOverFlows_aux_candidates sub i.g i.P Y

local notation "packF" => optimizationOverFlows_aux_packed
local notation "passF" => optimizationOverFlows_aux_pass
local notation "closeF" => optimizationOverFlows_aux_close
local notation "foundF" => optimizationOverFlows_aux_found

private theorem optimizationOverFlows_aux_partition {Ω : Type 1} {K : GrpF → ℕ}
    (hK : ConfigF K) (I : Ω → FlowData) (T : ∀ i, survF (I i)) (ht : ∀ i, passF (I i) (T i)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ packF (I i) ((T i).input (I i).g))
      (fun i ↦ listOK (I i) (foundF (I i)) (closeF (I i) (T i).zHat)) := by
  let x := fun i ↦ packF (I i) ((T i).input (I i).g)
  obtain ⟨d,b,hd,hb,part⟩ := Classical.choose_spec partitionSubroutine
  have size (i) : (I i).P.dimensions ≤ (x i).words := by
    have h := optimizationOverFlows_aux_size (I i).g (I i).P
    simp only [x,optimizationOverFlows_aux_packed,packingInput,Survivor.input,
      estimateInput,Value.words]
    omega
  obtain ⟨out,p,hp⟩ := optimizationOverFlows_aux_listen (K := K) (I := I) hd hb size
    (fun i ↦ part _ _ _ (I i).g (I i).P (T i))
  choose exec l eq ok keep using hp
  let r := fun i ↦ (l i).length
  let B := fun i ↦ (l i).get
  have vec : Fast (fun i ↦ tagF K (I i)) x
      (fun i ↦ .vec (r i) fun j ↦ brIn (I i) (T i) (B i j)) := by
    refine (arg.pair (p.congr eq)).post ?_
    have a : SP (envOf fun i ↦ Value.pair (x i) (.list (fun b ↦ Branch.input b (I i).g) (l i)))
        (fun i ↦ .pair (x i) (.list (fun b ↦ Branch.input b (I i).g) (l i))) := Run.arg _
    exact a.snd.len.vec fun _ s hj ↦ (a.fst.fst.pull s).both ((a.fst.snd.pull s).both
      ((a.snd.pull s).listGet (i := fun i ↦ i.2) hj))
  refine .start vec (optimizationOverFlows_aux_collect I (r := r)
    (S := fun i j ↦ madeF (I i) (T i) (B i j)) (W := fun i j ↦ Preserved (T i) (B i j))
    (optimizationOverFlows_aux_branchStage hK (fun i : Steps r ↦ I i.1) (fun i ↦ T i.1)
      (fun i ↦ B i.1 i.2) (fun i ↦ ok _ _ (List.get_mem ..))) ?_ ?_)
  · rintro i j Y ⟨feas,xs,hxs,A,hA,e⟩ sub
    have he := exec i
    rw [eq i] at he
    exact ⟨feas,T i,ht i,l i,he,B i j,List.get_mem ..,ok _ _ (List.get_mem ..),xs,
      fun S ↦ ⟨(hxs S).1,.inr (hxs S).2⟩,A,hA,e⟩
  intro i X hx h
  obtain ⟨a,ha,pr⟩ := keep i X hx h.1 h.2
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
  exact ⟨j,pr⟩

private def optimizationOverFlows_aux_scaleOf (i : FlowData) (w : Fractions 1) :=
  w.val 0 / α (ordF i.G) (boundF (ordF i.G))

local notation "scaleF" => optimizationOverFlows_aux_scaleOf
local notation "netF" => optimizationOverFlows_aux_network
local notation "edgesF" => optimizationOverFlows_aux_edges

private theorem optimizationOverFlows_aux_makeTest {Ω : Type 1} (K : GrpF → ℕ)
    (I : Ω → FlowData) (w : Ω → Fractions 1)
    (J : ∀ i, Finset (Fin (I i).k)) (H : ∀ i, AddSubgroup (I i).G)
    (hr : ∀ i, Reserved (I i).P (scaleF (I i) (w i)) (J i) (H i)) :
    Fast (fun i ↦ tagF K (I i)) (fun i ↦ .pair ((I i).P.input (I i).g) (.fractions (w i)))
      (fun i ↦ packF (I i) (estimateInput (I i).g (I i).P (w i) (J i) (H i)
        (netF (edgesF (I i).P (scaleF (I i) (w i)) (J i))))) := by
  let x := fun i ↦ Value.pair ((I i).P.input (I i).g) (.fractions (w i))
  let p := fun t : Tag ↦ boundF t.1 + 2^t.1
  let E := Certificates.make (fun i ↦ (x i).words + p (tagF K (I i))) x
    (Small.base.mono fun _ ↦ Nat.le_add_right ..)
  have a : SP E x := Run.arg E
  have hm : SP E (fun i ↦ .idx (ordF (I i).G)) := a.fst.snd.fst.fst.len
  have hk := optimizationOverFlows_aux_towerRun optimizationOverFlows_aux_height hm
    (Small.base.mono fun _ ↦ (Nat.le_add_right ..).trans (Nat.le_add_left ..))
  have pow := partitionSubroutine_aux_powerRun hm
    (Small.base.mono fun _ ↦ (Nat.le_add_left ..).trans (Nat.le_add_left ..))
  have hΞ : SP E (fun i ↦ .idx (Ξ₁ (ordF (I i).G) (boundF (ordF (I i).G)))) :=
    (Run.one E).add (((Run.const E 2).mul ((hm.mul hk).add (Run.one E))).mul
      (hk.add (Run.one E)))
  have ha : SP E (fun i ↦ .idx (α (ordF (I i).G) (boundF (ordF (I i).G)))) :=
    (Run.const E 4).mul (((pow.mul hΞ).add ((Run.const E 3).mul hm)).add (Run.one E))
  have sc : SP E (fun i ↦ .rat (scaleF (I i) (w i))) :=
    (a.snd.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero E)).divQ
      ha.castQ (fun _ ↦ by unfold α; positivity)
  obtain ⟨hj,hh⟩ := optimizationOverFlows_aux_reserve (I := I) a.fst sc hr
  have net := optimizationOverFlows_aux_graphSP (I := I) a.fst sc hj
  exact padded (param p) ((hm.both hk).both (a.fst.both (a.snd.both (hj.both (hh.both net)))))

private theorem optimizationOverFlows_aux_packing (m) (hm : 2 ≤ m) :
    Wall.PackingGainsAfterDeletion.{0,0,0} m (boundF m) := by
  have spec := Classical.choose_spec confiningPackingGains.{0,0,0}
  intro H _ _ hl hu V E _ _ D hD
  obtain ⟨S,L,hS,hL,hg⟩ := spec.2.2 m hm H hl hu V E D hD
  exact ⟨S,L,hS.trans (Classical.choose_spec spec.2.1 m),hL,hg⟩

private theorem optimizationOverFlows_aux_testStage {Ω : Type 1} {K : GrpF → ℕ}
    (hK : ConfigF K) (I : Ω → FlowData) (w : Ω → Fractions 1)
    (cap : ∀ i, Capped (I i).P (ordF (I i).G))
    (est : ∀ i, Estimate (I i).P (ordF (I i).G) ((w i).val 0)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ .pair ((I i).P.input (I i).g) (.fractions (w i)))
      (fun i ↦ listOK (I i) (foundF (I i)) (closeF (I i) (w i))) := by
  let m := fun i ↦ ordF (I i).G
  let a := fun i ↦ scaleF (I i) (w i)
  choose J H _ _ hr _ using fun i ↦ optimizationOverFlows_aux_testGraph (I i).P (a i)
  let D := fun i ↦ netF (edgesF (I i).P (a i) (J i))
  let v := fun i ↦ estimateInput (I i).g (I i).P (w i) (J i) (H i) (D i)
  let x := fun i ↦ packF (I i) (v i)
  have data (i) : TestData (I i).P (m i) (boundF (m i)) ((w i).val 0) (J i) (H i) (D i) :=
    ⟨cap i,optimizationOverFlows_aux_packing _ (by obtain ⟨_,h,_⟩ := cap i; exact h.1),
      est i,hr i,optimizationOverFlows_aux_networkEq _ _ _⟩
  obtain ⟨d,b,hd,hb,test⟩ := Classical.choose_spec testingCostEstimate
  have size (i) : (I i).P.dimensions ≤ (x i).words := by
    have h := optimizationOverFlows_aux_size (I i).g (I i).P
    simp only [x,v,optimizationOverFlows_aux_packed,packingInput,estimateInput,Value.words]
    omega
  obtain ⟨out,p,hp⟩ := optimizationOverFlows_aux_listen (K := K) (I := I) hd hb size
    (fun i ↦ test _ _ _ (I i).g (I i).P _ _ _ _ (data i))
  let C := fun i ↦ out i ≠ noResult
  have res (i : Subtype C) : ∃ T : survF (I i.1), T.zHat = w i.1 ∧ passF (I i.1) T ∧
      out i.1 = withResult (.pair (subgroupInput (I i.1).g T.L) (.fractions T.y)) ∧
      T.input (I i.1).g = .pair (v i.1) (.pair (subgroupInput (I i.1).g T.L) (.fractions T.y)) := by
    obtain ⟨exec,fail|⟨L,y,hL,ne,eq,hc⟩⟩ := hp i.1
    · exact (i.2 fail.1).elim
    rw [eq] at exec
    exact ⟨⟨_,D i.1,w i.1,J i.1,H i.1,L,y,data i.1,hL,ne,hc⟩,rfl,exec,eq,rfl⟩
  choose T tw pass result inp using res
  have split (i) : ∃ z, out i = .pair (.bit (decide (C i))) z := by
    by_cases h : C i
    · exact ⟨_,(result ⟨i,h⟩).trans (by rw [decide_eq_true h]; rfl)⟩
    · exact ⟨.bit false,(not_ne_iff.mp h).trans (by rw [decide_eq_false h]; rfl)⟩
  choose payload eq using split
  refine .start (optimizationOverFlows_aux_makeTest K I w J H hr)
    (.start (arg.pair (p.congr eq)) (.branch (C := C) arg.snd.fst ?_ ?_))
  · have part := optimizationOverFlows_aux_partition hK (fun i : Subtype C ↦ I i.1) T pass
    have pp (i : Subtype C) : payload i.1 =
        .pair (subgroupInput (I i.1).g (T i).L) (.fractions (T i).y) :=
      (Value.pair.inj ((eq i.1).symm.trans (result i))).2
    refine .start ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd)).congr ?_)
      (part.mono fun i y hy ↦ by rw [tw i] at hy; exact hy)
    intro i
    rw [pp i,inp i]; rfl
  refine .leaf (ofSP (Run.nil _ (fun i ↦ recF (I i.val)))) fun i ↦
    ⟨[],rfl,by simp,fun X hx h ↦ ?_⟩
  rcases (hp i.1).2 with ⟨_,hn⟩|⟨_,_,_,_,he,_⟩
  · exact (hn X hx h).elim
  have e : out i.1 = noResult := not_ne_iff.mp i.2
  rw [e] at he
  cases he

local notation "gridF" => optimizationOverFlows_aux_grid
local notation "doubleF" => optimizationOverFlows_aux_doubled
local notation "scalesF" => optimizationOverFlows_aux_scales

private def optimizationOverFlows_aux_blocks (p : Fractions e) (N : ℕ) :=
  (List.ofFn fun i ↦ if 0 < p.val i then
    List.ofFn fun j : Fin (Nat.clog 2 N + 1) ↦ doubleF p i j.val else []).flatten

local notation "blocksF" => optimizationOverFlows_aux_blocks

private def optimizationOverFlows_aux_estimates (i : FlowData) :=
  let N := 1+ordF i.G*i.e+i.k
  blocksF i.P.price N ++ (List.ofFn fun j ↦ blocksF (i.P.prices j) N).flatten

local notation "estsF" => optimizationOverFlows_aux_estimates

private theorem optimizationOverFlows_aux_blockMem {p : Fractions e} {N : ℕ} {w : Fractions 1} :
    w ∈ blocksF p N ↔ ∃ i, 0 < p.val i ∧ ∃ j : Fin (Nat.clog 2 N + 1),
      w = doubleF p i j.val := by
  rw [optimizationOverFlows_aux_blocks,List.mem_flatten]
  constructor
  · rintro ⟨l,hl,hw⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    split at hw
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hw
      exact ⟨i,by assumption,j,hj.symm⟩
    simp at hw
  rintro ⟨i,hi,j,rfl⟩
  refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  rw [ite_eq_left hi]
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

private theorem optimizationOverFlows_aux_estMem (i : FlowData) (w) (h : w ∈ estsF i) :
    Estimate i.P (ordF i.G) (w.val 0) := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a,ha,j,rfl⟩ := optimizationOverFlows_aux_blockMem.mp h
    exact ⟨_,ha,.inl ⟨a,rfl⟩,j.val,Nat.le_of_lt_succ j.isLt,
      optimizationOverFlows_aux_doubledVal ..⟩
  obtain ⟨l,hl,hw⟩ := List.mem_flatten.mp h
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨a,ha,j,rfl⟩ := optimizationOverFlows_aux_blockMem.mp hw
  exact ⟨_,ha,.inr ⟨b,a,(i.P.displayed b a).symm⟩,j.val,Nat.le_of_lt_succ j.isLt,
    optimizationOverFlows_aux_doubledVal ..⟩

private theorem optimizationOverFlows_aux_estClose (i : FlowData)
    (cap : Capped i.P (ordF i.G)) {X : AssignF i} (hx : Chosen i.P X) :
    ∃ j : Fin (estsF i).length, closeF i ((estsF i).get j) X := by
  obtain ⟨z,hz,lo,hi⟩ := optimizationOverFlows_aux_estimate cap hx
  obtain ⟨w,hw,l,e⟩ := optimizationOverFlows_aux_gridEntry hz
  have h : w ∈ estsF i := by
    apply List.mem_append.mpr
    rcases e with ⟨a,ha,eq⟩|⟨b,a,ha,eq⟩
    · exact .inl (optimizationOverFlows_aux_blockMem.mpr ⟨a,ha,l,eq⟩)
    exact .inr (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,
      optimizationOverFlows_aux_blockMem.mpr ⟨a,ha,l,eq⟩⟩)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨j,lo.trans_eq hw.symm,hw.trans_le hi⟩

private theorem optimizationOverFlows_aux_blocksRun {Ω : Type 1} {E : Env Ω}
    {e N : Ω → ℕ} {p : ∀ i, Fractions (e i)}
    (h : SP E (fun i ↦ scalesF (p i) (N i))) :
    SP E (fun i ↦ .list Value.fractions (blocksF (p i) (N i))) := by
  unfold optimizationOverFlows_aux_blocks
  refine Run.flattenList (optimizationOverFlows_aux_frame.vector (enc := fun _ ↦ Value.list Value.fractions)
    (h.len.vec fun _ s hi ↦ ?_))
  have z := (h.pull s).get (i := fun i ↦ i.2) hi
  let v := fun (i : Steps e) (j : Fin (Nat.clog 2 (N i.1) + 1)) ↦ doubleF (p i.1) i.2 j.val
  have w := optimizationOverFlows_aux_frame.vector (v := v) (enc := fun _ ↦ Value.fractions) z.snd
  refine (z.fst.ite w (Run.nil _ (fun _ (c : Fractions 1) ↦ Value.fractions c))).congr fun i ↦ ?_
  split <;> rfl

private theorem optimizationOverFlows_aux_estsRun {Ω : Type 1} {E : Env Ω} {I : Ω → FlowData}
    (h : SP E (fun i ↦ gridF (I i).g (I i).P)) :
    SP E (fun i ↦ .list Value.fractions (estsF (I i))) := by
  refine (optimizationOverFlows_aux_blocksRun h.snd.fst).append (Run.flattenList
    (optimizationOverFlows_aux_frame.vector (enc := fun _ ↦ Value.list Value.fractions)
      (h.snd.snd.len.vec fun _ s hj ↦ ?_)))
  exact optimizationOverFlows_aux_blocksRun ((h.snd.snd.pull s).get (i := fun i ↦ i.2) hj)

private def optimizationOverFlows_aux_scanned (i : FlowData) (v : Value) :=
  ∃ y, v = .pair (.fixedTable i.g) y ∧ listOK i (foundF i) (fun _ ↦ True) y

local notation "scannedF" => optimizationOverFlows_aux_scanned

private theorem optimizationOverFlows_aux_gridStage {Ω : Type 1} {K : GrpF → ℕ}
    (hK : ConfigF K) (I : Ω → FlowData) (cap : ∀ i, Capped (I i).P (ordF (I i).G)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ gridF (I i).g (I i).P) (fun i ↦ scannedF (I i)) := by
  let x := fun i ↦ gridF (I i).g (I i).P
  let r := fun i ↦ (estsF (I i)).length
  let w := fun i ↦ (estsF (I i)).get
  let v := fun i j ↦ Value.pair ((I i).P.input (I i).g) (.fractions (w i j))
  have a : SP (envOf x) x := Run.arg _
  have l := optimizationOverFlows_aux_estsRun (I := I) a
  have vec : SP (envOf x) (fun i ↦ .vec (r i) (v i)) :=
    l.len.vec fun _ s hj ↦ (a.fst.pull s).both ((l.pull s).listGet (i := fun j ↦ j.2) hj)
  refine .save (ofSP a.fst.snd.fst.fst) (.start (ofSP vec) ?_)
  refine optimizationOverFlows_aux_collect I (r := r) (x := v)
    (S := fun i _ ↦ foundF (I i)) (W := fun i j ↦ closeF (I i) (w i j)) ?_
    (fun _ _ _ ↦ id) (fun i _ hx _ ↦ optimizationOverFlows_aux_estClose _ (cap i) hx)
  exact optimizationOverFlows_aux_testStage hK (fun i : Steps r ↦ I i.1) (fun i ↦ w i.1 i.2)
    (fun i ↦ cap i.1) (fun _ ↦ optimizationOverFlows_aux_estMem _ _ (List.get_mem ..))

private theorem optimizationOverFlows_aux_scannedSpec {i : FlowData} {v : Value}
    (h : scannedF i v) (sub : ICode) :
    optimizationOverFlows_aux_enumerated sub i.g i.P v ∧
    ∀ X, Chosen i.P X → ∃ Y, optimizationOverFlows_aux_candidates sub i.g i.P Y ∧
      i.P.cost Y ≤ i.P.cost X := by
  obtain ⟨_,rfl,l,rfl,good,keep⟩ := h
  refine ⟨⟨l.length,l.get,rfl,fun j ↦ good _ (List.get_mem ..) sub,?_⟩,?_⟩
  · intro Y hY
    obtain ⟨X,hx⟩ := optimizationOverFlows_aux_chosen hY.1
    obtain ⟨A,ha,le⟩ := keep X hx trivial
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨j,le.trans (hx.2.2 Y hY.1.1 hY.1.2).1⟩
  intro X hx
  obtain ⟨A,ha,le⟩ := keep X hx trivial
  exact ⟨A,good A ha sub,le⟩

/-! ### A single round of the induction -/

private theorem optimizationOverFlows_aux_residualStage {Ω : Type 1} {K : GrpF → ℕ}
    (hK : ConfigF K) (I : Ω → FlowData) (hr : ∀ i, Residual (I i).P (ordF (I i).G)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ (I i).P.input (I i).g) (fun i ↦ FlowOptimum (I i).g (I i).P 0) := by
  obtain ⟨cap,d,b,hc⟩ := optimizationOverFlows_aux_capProgram
  let R := fun i ↦ optimizationOverFlows_aux_trim (hr i)
  let A := fun i ↦ ({I i with P := R i} : FlowData)
  have init : Fast (fun i ↦ tagF K (I i)) (fun i ↦ (I i).P.input (I i).g)
      (fun i ↦ gridF (I i).g (R i)) := applyCode base (fun i ↦ hc _ _ _ (hr i))
  have run := optimizationOverFlows_aux_gridStage hK A (fun i ↦ (optimizationOverFlows_aux_cap (hr i)).1)
  refine .start init (.finish run ?_)
  intro U j v hv
  obtain ⟨best,t,w,hbest⟩ := optimizationOverFlows_aux_pickProgram
  have pick (i) : Runs best t w (v i).words (v i)
      (FlowOptimum (I (j i)).g (I (j i)).P 0) := by
    obtain ⟨⟨r,F,eq,ok,all⟩,complete⟩ := optimizationOverFlows_aux_scannedSpec (hv i) best
    rw [eq]
    obtain ⟨a,y,he,c,s,z,h⟩ := hbest (optimizationOverFlows_aux_batchOf (A (j i)).g (A (j i)).P F)
    obtain ⟨_,same,hi,res⟩ := optimizationOverFlows_aux_cap (hr (j i))
    exact ⟨a,y,he,c,s,z,optimizationOverFlows_aux_uncap (hr (j i)) same hi res
      (optimizationOverFlows_aux_minimum (fun _ h ↦ h.1) complete
        (optimizationOverFlows_aux_pickCorrect ok all h))⟩
  exact call (.const t) (.const w) (.const 1) base pick

private theorem optimizationOverFlows_aux_after {Ω : Type 1} {K : GrpF → ℕ}
    (hK : ConfigF K) (I : Ω → FlowData) (v : Ω → Value)
    {c : Ω → ℕ} {C : ℕ} {post : ICode} {d b : ℕ → ℕ}
    (hd : Computable d) (hb : Computable b) (hc : ∀ i, c i ≤ (tagF K (I i)).2)
    (ok : ∀ i, let m := ordF (I i).G
      SolvedFlow (I i).g (I i).P (I i).b (v i) ∨
        ReducedFlow (I i).g (I i).P (I i).b m C post (d m) (b m) (c i) (v i)) :
    StageF (fun i ↦ tagF K (I i)) (fun i ↦ Child (tagF K) (I i))
      (fun i ↦ .pair (sourceOf (I i)) (v i)) (fun i ↦ ReplyOf (I i)) := by
  let done := fun i ↦ SolvedFlow (I i).g (I i).P (I i).b (v i)
  have flag (i) : ∃ z, v i = .pair (.bit (decide (done i))) z := by
    by_cases h : done i
    · rw [decide_eq_true h]
      obtain ⟨z,eq,_⟩ := h
      exact ⟨z,eq⟩
    obtain ⟨_,_,_,_,_,eq,_⟩ := (ok i).resolve_left h
    rw [decide_eq_false h]
    exact ⟨_,eq⟩
  choose z hz using flag
  refine .branch (C := done) (arg.snd.congr hz).fst ?_ ?_
  · refine .leaf (arg.snd.congr (fun i : Subtype done ↦ hz i.val)).snd fun i ↦ ?_
    obtain ⟨u,eq,ok'⟩ := i.property
    rw [(Value.pair.inj ((hz i.1).symm.trans eq)).2]; exact ok'
  let D := {i // ¬done i}
  choose n e k R mem eq hr _ _ recover _ using fun i : D ↦ (ok i.1).resolve_left i.2
  let A := fun i : D ↦ (⟨_,n i,e i,k i,(I i.1).g,R i,0⟩ : FlowData)
  let m := fun i : D ↦ tagF K (I i.1)
  let x := fun i : D ↦ Value.pair (sourceOf (I i.1)) (v i.1)
  have a : Fast m x x := arg
  have data := a.snd.congr eq
  have core := optimizationOverFlows_aux_residualStage hK A hr
  refine .finish (.save (a.fst.pair data.snd.fst) (.start data.snd.snd core)) ?_
  intro U j w hw
  choose y ey hy using hw
  let t := fun i ↦ m (j i)
  let src := fun i ↦ Value.pair (sourceOf (I (j i).1)) (.pair (mem (j i)) (y i))
  have coef : PB t (fun i ↦ (src i).words) (fun i ↦ c (j i).1) :=
    (param Prod.snd).mono (fun i ↦ hc _)
  obtain ⟨out,run,good⟩ := call hd hb coef base (fun i ↦ recover (j i) (y i) (hy i))
  have h : Fast t w (fun i ↦ .pair (.pair (sourceOf (I (j i).1)) (mem (j i))) (y i)) :=
    arg.congr ey
  exact ⟨out,(h.fst.fst.pair (h.fst.snd.pair h.snd)).comp run,good⟩

private theorem optimizationOverFlows_aux_sourceSize (i : FlowData) :
    i.P.dimensions ≤ (sourceOf i).words :=
  (optimizationOverFlows_aux_size i.g i.P).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

private theorem optimizationOverFlows_aux_trivial (i : FlowData) (h : ordF i.G = 1)
    (z : Value) (hz : ordAns i z) : ReplyOf i z := by
  obtain ⟨_,he⟩ := Fintype.card_eq_one_iff.mp h
  have eq : Labelled i.P (.inl i.b) 0 = Ordinary i.P (.inl i.b) 0 := by
    funext Y
    simp [Labelled,show totalLabel i.P Y = i.P.target from (he _).trans (he _).symm]
  unfold optimizationOverFlows_aux_reply FlowOptimum
  rw [eq]
  exact hz

private theorem optimizationOverFlows_aux_round :
    ∃ K : GrpF → ℕ, ConfigF K ∧
      StageF (fun i : Job ↦ tagF K i.1) (fun i ↦ Child (tagF K) i.1)
        (fun i ↦ sourceOf i.1) (fun i ↦ ReplyOf i.1) := by
  obtain ⟨q,t,w,ht,hw,ord⟩ := cellSubroutine_aux_solver
  obtain ⟨pre,post,C,d,b,hd,hb,reduce⟩ := residualProblem
  choose co ho using fun i : GrpF ↦ ord (ordF i.G) i.G rfl
  choose cr hr using fun i : GrpF ↦ reduce (ordF i.G) i.G
  obtain ⟨K,le,sub⟩ := optimizationOverFlows_aux_budget fun i ↦ co i + cr i
  have hK : ConfigF K := by
    refine ⟨sub,?_⟩
    intro U I valid
    have coef : PB (fun i ↦ tagF K (I i)) (fun i ↦ (sourceOf (I i)).words)
        (fun i ↦ co ⟨(I i).G⟩) :=
      (param Prod.snd).mono (fun i ↦ (Nat.le_add_right ..).trans (le ⟨(I i).G⟩))
    exact call ht hw coef (base.mono fun i ↦ optimizationOverFlows_aux_sourceSize (I i))
      (fun i ↦ ho ⟨(I i).G⟩ (I i).g (I i).P (I i).b (valid i))
  let one := fun i : Job ↦ ordF i.1.G = 1
  obtain ⟨test,_,a,c,_,_,check⟩ := optimizationOverFlows_aux_prepare
  refine ⟨K,hK,.branch (C := one) (applyCode base (fun i ↦ (check i.1).1)) ?_ ?_⟩
  · obtain ⟨v,run,ok⟩ := hK.ordinary (fun i : Subtype one ↦ i.1.1) (fun i ↦ i.1.2)
    exact .leaf run fun i ↦ optimizationOverFlows_aux_trivial _ i.2 _ (ok i)
  let I := fun i : {i // ¬one i} ↦ i.val.val
  have two (i) : 2 ≤ ordF (I i).G := by
    have hn : ordF (I i).G ≠ 1 := i.property
    have hp : 0 < ordF (I i).G := Fintype.card_pos
    omega
  have bound (i) : cr ⟨(I i).G⟩ ≤ (tagF K (I i)).2 :=
    (Nat.le_add_left ..).trans (le ⟨(I i).G⟩)
  have coef : PB (fun i ↦ tagF K (I i)) (fun i ↦ (sourceOf (I i)).words)
      (fun i ↦ cr ⟨(I i).G⟩) := (param Prod.snd).mono bound
  obtain ⟨v,run,ok⟩ := call hd hb coef (base.mono fun i ↦ optimizationOverFlows_aux_sourceSize (I i))
    (fun i ↦ hr ⟨(I i).G⟩ (I i).g (I i).P (I i).b (two i) le_rfl i.1.2)
  exact .start (arg.pair run) (optimizationOverFlows_aux_after hK I v hd hb bound ok)

private abbrev optimizationOverFlows_aux_cappedData := {i : FlowData // Capped i.P (ordF i.G)}
local notation "ScanData" => optimizationOverFlows_aux_cappedData

private def optimizationOverFlows_aux_gridInput (i : ScanData) := gridF i.1.g i.1.P
local notation "gridIn" => optimizationOverFlows_aux_gridInput

private theorem optimizationOverFlows_aux_scan :
    ∃ (K : GrpF → ℕ) (v : ScanData → Value),
      Fast (fun i : ScanData ↦ tagF K i.1) gridIn v ∧ ∀ i, scannedF i.1 (v i) := by
  obtain ⟨K,hK,round⟩ := optimizationOverFlows_aux_round
  obtain ⟨z,correct,solver⟩ := optimizationOverFlows_aux_recur (fun _ ↦ rfl) round
  obtain ⟨f,hf,child,finish⟩ := optimizationOverFlows_aux_gridStage hK
    (fun i : ScanData ↦ i.1) (fun i ↦ i.2)
  obtain ⟨v,hv,ok⟩ := finish id (fun _ ↦ z) (fun i a ha ↦ correct ⟨a,(child i a ha).1⟩)
  let r := fun i ↦ (f i).children.length
  let t := fun i : Steps r ↦ (f i.1).children.get i.2
  have smaller (i : Steps r) := child i.1 (t i) (List.get_mem ..)
  have replies := (solver.pull (fun i ↦ (⟨t i,(smaller i).1⟩ : Job))).rebase
    (l := fun i ↦ tagF K i.1.1) (fun i ↦ (smaller i).2.1.le) (fun i ↦ (smaller i).2.2)
  have level : Fast (fun i : ScanData ↦ tagF K i.1)
      (fun i ↦ .list sourceOf (f i).children) (fun i ↦ .list z (f i).children) :=
    optimizationOverFlows_aux_Fast.map (n := r) replies
  exact ⟨K,v,(hf.fst.pair (hf.snd.comp level)).comp hv,ok⟩

/-! ### Execution on the integer machine -/

private def optimizationOverFlows_aux_Plain {Ω : Type*} (m : Ω → Tag) (x y : Ω → Value) :=
  ∃ (p : ICode) (t : Ω → Cost), (∀ u, IExec p (x u) (t u) (y u)) ∧
    PB m (fun u ↦ (x u).words) (fun u ↦ (t u).time) ∧
    PB m (fun u ↦ (x u).words + (x u).width) (fun u ↦ (t u).bits)

local notation "Plain" => optimizationOverFlows_aux_Plain

open Certificates

namespace optimizationOverFlows_aux_Plain
open optimizationOverFlows_aux_Bound
variable {Ω : Type*} {m : Ω → Tag} {x y : Ω → Value}

private theorem ofAct (h : Act (envOf x) y) : Plain m x y := by
  obtain ⟨p,t,h,ht,e,hb⟩ := h
  exact ⟨p,t,h,ofTime ht,fun _ ↦ e,fun _ ↦ 1,.const _,fun u ↦
    by rw [one_mul]; exact hb u (x u).width le_rfl⟩

private theorem withCost {n : Ω → ℕ} {w : ∀ u, Fractions (n u)}
    (h : Act (envOf x) x) (hi : Act (envOf x) (fun u ↦ .fractions (w u)))
    (hp : ∀ u, 0 < n u) (hy : Fast m x y) : Plain m x y := by
  have init : Act (envOf x) (fun u ↦ .pair (Seed.seed true) (x u)) :=
    Act.beginInteger (w := w) h hi hp
      ((((Run.one _).both (Run.oneQ _)).both (Run.arg _)).integer fun _ ↦ rfl)
  obtain ⟨a,r,hr,tr,br⟩ := ofAct (m := m) init
  obtain ⟨p,t,ht,wt,bt⟩ := hy
  choose s he hs sb _ using fun u ↦ Seed.Integral.simulate (ht u) (le_max_right (t u).bits 3)
    le_rfl (le_max_left _ _)
  have st := (wt.mul ((const 64).mul ((((const 8).mul wt).add (const 80)).powB 2))).mono
    (x := fun u ↦ (s u).time) fun u ↦ le_trans (Nat.le_add_right ..) (hs u)
  exact ⟨.comp a _,fun u ↦ (r u).join (s u),fun u ↦ .comp (hr u) (he u),
    (tr.add st).add (.const 1),br.maxB ((bt.maxB (.const 3)).mono sb)⟩

private theorem branch {P : Ω → Prop} [DecidablePred P]
    (h : Plain m x (fun u ↦ .bit (decide (P u))))
    (yes : Plain (fun u : {i // P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1))
    (no : Plain (fun u : {i // ¬ P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1)) :
    Plain m x y := by
  obtain ⟨p,s,hs,ht,hb⟩ := h
  obtain ⟨q,b,hf,bt,bw⟩ := yes
  obtain ⟨r,c,hg,ct,cw⟩ := no
  let d := fun u ↦ if t : P u then b ⟨u,t⟩ else c ⟨u,t⟩
  have db : (fun u : {u // P u} ↦ d u.1) = b := by funext u; simp [d,u.2]
  have dc : (fun u : {u // ¬ P u} ↦ d u.1) = c := by funext u; simp [d,u.2]
  refine ⟨.branch p q r,fun u ↦ (s u).join (d u),?_,
    (ht.add (y := fun u ↦ (d u).time) (casesB (P := P) ?_ ?_)).add (.const 1),
    hb.maxB (y := fun u ↦ (d u).bits) (casesB (P := P) ?_ ?_)⟩
  · intro u
    dsimp only
    have hh := hs u
    dsimp only at hh
    by_cases hu : P u
    · rw [decide_eq_true hu] at hh
      rw [show d u = _ from congrFun db ⟨u,hu⟩]
      exact .branchT hh (hf ⟨u,hu⟩)
    rw [decide_eq_false hu] at hh
    rw [show d u = _ from congrFun dc ⟨u,hu⟩]
    exact .branchF hh (hg ⟨u,hu⟩)
  · rw [← db] at bt; exact bt
  · rw [← dc] at ct; exact ct
  · rw [← db] at bw; exact bw
  · rw [← dc] at cw; exact cw

end optimizationOverFlows_aux_Plain

private theorem optimizationOverFlows_aux_discrete {Ω : Type 1} {I : Ω → ScanData}
    {K : GrpF → ℕ} {v : Ω → Value}
    (hy : Seed.SP (envOf (fun i ↦ gridIn (I i))) v) :
    Plain (fun i ↦ tagF K (I i).1) (fun i ↦ gridIn (I i)) v := by
  apply optimizationOverFlows_aux_Plain.ofAct
  let x := fun i ↦ gridIn (I i)
  have h : Act (envOf x) x := Act.arg _ rfl
  obtain ⟨_,tab⟩ := h.fst.snd.fst.fst
  obtain ⟨_,same⟩ := h
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun i ↦ Fintype.card_pos (α := (I i).1.G)) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) hy
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

private theorem optimizationOverFlows_aux_empty (i : ScanData) (he : i.1.e = 0) (hk : i.1.k = 0)
    {y : Value} (h : scannedF i.1 y) :
    y = .pair (.fixedTable i.1.g) (.vec i.1.k (i.1.P.tableInput i.1.g)) := by
  obtain ⟨_,rfl,l,rfl,ok,_⟩ := h
  have empty : l = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro Y hY
    obtain ⟨_,T,_⟩ := ok Y hY (Classical.choose testingCostEstimate)
    obtain ⟨_,_,h,_⟩ := T.test.2.2.1
    rcases h with ⟨a,_⟩ | ⟨j,_⟩
    · exact Nat.not_lt_zero _ (a.isLt.trans_eq he)
    exact Nat.not_lt_zero _ (j.isLt.trans_eq hk)
  rw [empty]
  exact congrArg (Value.pair _) (Value.vec_eq hk.symm fun i ↦ Fin.elim0 i)

private theorem optimizationOverFlows_aux_compileScan {K : GrpF → ℕ} {v : ScanData → Value}
    (h : Fast (fun i : ScanData ↦ tagF K i.1) gridIn v)
    (hv : ∀ i, scannedF i.1 (v i)) :
    Plain (fun i : ScanData ↦ tagF K i.1) gridIn v := by
  let C := fun i : ScanData ↦ i.1.e = 0
  have a : Seed.SP (envOf gridIn) gridIn := Seed.Run.arg _
  refine optimizationOverFlows_aux_Plain.branch (P := C)
    (optimizationOverFlows_aux_discrete (I := id) (a.fst.snd.snd.fst.fst.len.eq (Seed.Run.zero _)))
    ?_ ?_
  · let I := (Subtype.val : Subtype C → ScanData)
    let D := fun i : Subtype C ↦ (I i).1.k = 0
    let x := fun i ↦ gridIn (I i)
    have b : Seed.SP (envOf x) x := Seed.Run.arg _
    refine optimizationOverFlows_aux_Plain.branch (P := D)
      (optimizationOverFlows_aux_discrete (I := I) (b.fst.snd.snd.snd.len.eq (Seed.Run.zero _)))
      ?_ ?_
    · let J := fun i : Subtype D ↦ I i.1
      let y := fun i ↦ gridIn (J i)
      have z : Act (envOf y) y := Act.arg _ rfl
      have eq : (fun i ↦ v (J i)) =
          (fun i ↦ Value.pair (.fixedTable (J i).1.g) (.vec (J i).1.k
            ((J i).1.P.tableInput (J i).1.g))) :=
        funext fun i ↦ optimizationOverFlows_aux_empty _ i.1.2 i.2 (hv _)
      change Plain _ y (fun i ↦ v (J i))
      rw [eq]
      exact optimizationOverFlows_aux_Plain.ofAct (z.fst.snd.fst.fst.pair z.fst.snd.snd.snd)
    let J := fun i : {i // ¬D i} ↦ I i.1
    let y := fun i ↦ gridIn (J i)
    let E := envOf y
    have z : Act E y := Act.arg _ rfl
    let first := fun i ↦ (⟨0,Nat.pos_of_ne_zero i.property⟩ : Fin (J i).1.k)
    have zero : Act E (fun _ ↦ .idx 0) := (z.fst.fst.pair z.fst.fst).reg .sub .sub
      (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval])
    have row : Act E (fun i ↦ (J i).1.P.tableInput (J i).1.g (first i)) :=
      (z.fst.snd.snd.snd.pair zero).reg .get .get
        (fun i ↦ by simp [WithLiterals.Prim.eval,first]; exact Nat.pos_of_ne_zero i.property)
        (fun i ↦ by simp [Prim.eval,first]; exact Nat.pos_of_ne_zero i.property)
    exact optimizationOverFlows_aux_Plain.withCost z row.snd.snd
      (fun i ↦ ((J i).1.P.table (first i)).nonempty) (h.pull J)
  let J := (Subtype.val : {i // ¬C i} → ScanData)
  let y := fun i ↦ gridIn (J i)
  have z : Act (envOf y) y := Act.arg _ rfl
  exact optimizationOverFlows_aux_Plain.withCost z z.fst.snd.snd.fst.snd.snd
    (fun i ↦ Nat.pos_of_ne_zero i.property) (h.pull J)

private theorem optimizationOverFlows_aux_gridWords (K : GrpF → ℕ) :
    PB (fun i : ScanData ↦ tagF K i.1) (fun i ↦ i.1.P.dimensions) (fun i ↦ (gridIn i).words) := by
  let x := fun i : ScanData ↦ i.1.P.input i.1.g
  let m := fun i : ScanData ↦ tagF K i.1
  let N := fun i : ScanData ↦ i.1.P.dimensions
  let f := fun i : ScanData ↦ residualProblem_aux_input.mk i.1.G i.1.n i.1.e i.1.k
    i.1.g i.1.P i.1.b
  have size : PB m N (fun i ↦ (sourceOf i.1).words) :=
    (base.add (param Prod.fst)).comp (ofTime (residualProblem_aux_words.pull f))
  have a : SP (envOf x) x := Run.arg _
  have h : SP (envOf x) gridIn := optimizationOverFlows_aux_gridSP
    (I := fun i : ScanData ↦ i.1) (P := fun i ↦ i.1.P) a
  have le (i) : (x i).words ≤ (sourceOf i.1).words :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact (size.mono le).comp (ofTime h.words)

/-- A single scan handles all orders. Its internal batches already solve the
proper subgroup instances, independently of the enclosing controller. -/
private theorem optimizationOverFlows_aux_enumeration (assemble : ICode → ICode) :
    optimizationOverFlows_aux_enumerate assemble := by
  obtain ⟨K,v,fast,good⟩ := optimizationOverFlows_aux_scan
  obtain ⟨p,t,run,ht,hb⟩ := optimizationOverFlows_aux_compileScan fast good
  have h := optimizationOverFlows_aux_gridWords K
  obtain ⟨d,A,hd,dt⟩ := h.comp ht
  have hw := (h.enlarge (y := fun i ↦ i.1.P.dimensions + (gridIn i).width)
    (fun _ ↦ Nat.le_add_right ..)).add
    (base.mono (x := fun i ↦ (gridIn i).width) fun _ ↦ Nat.le_add_left ..)
  obtain ⟨b,B,hb',bt⟩ := hw.comp hb
  refine ⟨p,d,b,hd,hb',?_⟩
  intro G _ _ _
  let s := (ordF G,K ⟨G⟩)
  refine ⟨A s + B s,?_⟩
  intro n e k g P cap
  let i : ScanData := ⟨⟨G,n,e,k,g,P,0⟩,cap⟩
  exact ⟨t i,v i,run i,(Seed.Integral.noCalls (run i)).1,
    (dt i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),
    (bt i).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),
    (optimizationOverFlows_aux_scannedSpec (good i) (assemble p)).1⟩

end

/-- Theorem 9.1 (Optimization over flows).
For fixed G and explicit tables satisfying Definition 4.1, solve the flow problem (3.1)
in deterministic strongly polynomial time. Return a minimum-cost integral flow and the
chosen traces and labels, or report infeasibility. The program reads the group table and the degrees
for both bounds are computable functions of its order. The coefficient C may depend on G. -/
theorem optimizationOverFlows :
    ∃ (p : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      let d := time (Fintype.card G)
      let b := bits (Fintype.card G)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card G) ≃ G)
        (P : TableGraph G n e k) (balance : Fin n → ℤ), P.Valid →
        let input := Value.pair (P.input g) (.integerVector balance)
        Runs p d b P.dimensions input (FlowOptimum g P balance) C := by
  obtain ⟨test,prep,a,b,c,d,prepare⟩ := optimizationOverFlows_aux_prepare
  obtain ⟨ordinary,_,ot,ow,hot,how,ord⟩ := optimizationWithoutLabel
  obtain ⟨pre,post,L,pt,pw,hpt,hpw,reduce⟩ := residualProblem
  obtain ⟨cap,ca,cb,hcap⟩ := optimizationOverFlows_aux_capProgram
  let assemble := fun scan ↦
    optimizationOverFlows_aux_controller test prep ordinary pre (cap.comp scan) post
  suffices searchExists : optimizationOverFlows_aux_search assemble by
    obtain ⟨search,st,sw,hst,hsw,run⟩ := searchExists
    let rt := fun m ↦ ca + st m + 1
    let rw := fun m ↦ cb + (cb+2)*sw m
    have hrt : Computable rt := Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const _) hst) (Computable.const _)
    have hrw : Computable rw := Primrec.nat_add.to_comp.comp (Computable.const _)
      (Primrec.nat_mul.to_comp.comp (Computable.const _) hsw)
    let D := fun m ↦ (1+a+b+c+d) + ot m + ow m + pt m + pw m + rt m + rw m
    let grade := fun m ↦ D m * D m * D m * overhead
    have hD : Computable D := by
      unfold D
      exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
            (Computable.const _) hot) how) hpt) hpw) hrt) hrw
    have hg : Computable grade := Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp hD hD) hD)
      (Computable.const _)
    refine ⟨assemble search,grade,grade,hg,hg,?_⟩
    apply optimizationOverFlows_aux_induct (p := assemble search) (grade := grade)
    intro H _ _ l ih
    let m := Fintype.card H
    obtain ⟨O,ho⟩ := ord H
    obtain ⟨C,hp⟩ := reduce m H
    obtain ⟨F,hs⟩ := run H ⟨l,l,ih⟩
    let K := 1 + O + C + (F+2) + L
    have hk : 1 ≤ K := by unfold K; omega
    have hd : 1 ≤ D m := by unfold D; omega
    refine ⟨(maj K (D m) 1)^overhead,?_⟩
    intro n e k g P balance valid
    let x := Value.pair (P.input g) (.integerVector balance)
    have base := prepare ⟨H,n,e,k,g,P,balance⟩
    change Runs test a b x.words x (fun y ↦ y = .bit (decide (m = 1))) ∧
      Runs prep c d x.words x (fun y ↦ y = flowInput g P (fun _ ↦ freeTrace) balance) at base
    have all : ∃ z, StepBound (maj K (D m) (P.dimensions+2))
        (maj K (D m) (P.dimensions+x.width+2)) (assemble search) x z overhead ∧
        FlowOptimum g P balance z := by
      by_cases one : m = 1
      · rw [decide_eq_true one] at base
        exact optimizationOverFlows_aux_ordinary one hk hd (by unfold K; omega)
          (by unfold D m; omega) (by unfold D m; omega) (by unfold D m; omega) (by unfold D m; omega)
          (by unfold D m; omega) (by unfold D m; omega)
          ((ho g P (fun _ ↦ freeTrace) valid).1 balance) base
      have pos : 0 < m := Fintype.card_pos
      have large : 2 ≤ m := by omega
      have solve {v i j} (R : TableGraph H v i j) (h : Residual R m) :
          Runs (cap.comp search) (rt m) (rw m) (R.dimensions+(R.input g).words)
            (R.input g) (FlowOptimum g R 0) (F+2) :=
        optimizationOverFlows_aux_runCapped h ih (hcap H g R h)
          (hs g _ (optimizationOverFlows_aux_cap h).1)
      rw [decide_eq_false one] at base
      exact optimizationOverFlows_aux_nontrivial hk hd (by unfold K; omega) (by unfold K; omega)
        (by unfold K; omega) (by unfold D m; omega) (by unfold D m; omega) (by unfold D m; omega)
        (by unfold D m; omega) (by unfold D m; omega) (by unfold D m; omega)
        (hp g P balance large le_rfl valid) base.1 solve
    obtain ⟨z,⟨t,exec,ht,hb⟩,ok⟩ := all
    rw [optimizationOverFlows_aux_polynomial] at ht
    have hwidth := hb.trans (Nat.le_self_pow (by decide : (overhead : ℕ) ≠ 0) _)
    have hw' := hwidth.trans (optimizationOverFlows_aux_polynomial K (D m)
      (P.dimensions + x.width + 2) overhead).le
    exact ⟨t,z,exec,(Seed.Integral.noCalls exec).1,ht,hw',ok⟩
  obtain ⟨pickBest,_,_,best⟩ := optimizationOverFlows_aux_pickProgram
  apply optimizationOverFlows_aux_fromEnumeration best
  exact optimizationOverFlows_aux_enumeration _

end GroupOptimization.GroupConstrainedIP
