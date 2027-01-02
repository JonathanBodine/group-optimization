import GroupOptimization.DeltaModularIP.Shared.Flow.Glue

/-! # Splitting an optimum into conformal steps and then into lifted cycles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

def portion {α I : Type} [AddCommMonoid α] {s : ℕ} (slot : I → Fin s) (f : I → α)
    (S : Finset I) (i : Fin s) := ∑ l ∈ S, if slot l = i then f l else 0

structure Series (J : Instance G) (I : Type) where
  slot : I → Fin J.s
  step : I → Triple
  gain : I → G
  pay : I → ℤ

namespace Series

variable {I : Type} (D : J.Series I)

def delta (l : I) := emit (J.A (D.slot l)) (D.step l)

def Reaches (S : Finset I) (z : J.Word) :=
  (∀ i, J.move i (z i) = portion D.slot D.step S i) ∧
  (∀ i, J.shift i (z i) = portion D.slot D.gain S i) ∧
  cost J.T z - cost J.T J.x ≤ ∑ l ∈ S, D.pay l

def Offered := ∀ S, ∃ z, D.Reaches S z

def Conformal (y : J.Word) :=
  ∀ l, D.step l ∈ UnitTransferOrZero ∧
    Polyhedra.ConformalTo (D.step l) (J.move (D.slot l) (y (D.slot l)))

structure Tight (S : Finset I) (z : J.Word) : Prop where
  offered : D.Offered
  directions : ∃ y, D.Conformal y
  looks : D.Reaches S z
  exactCost : cost J.T z - cost J.T J.x = ∑ l ∈ S, D.pay l
  minimal : Trail.Thin D.delta D.gain S
  best : J.optimal z

end Series

def Roots.usage (R : J.Roots E) (i : Fin J.s) (k : Fin 3) (e : E × Bool) :=
  if R.table e.1 = i then |rootKey (R.plus e.1) (R.minus e.1) k| else 0

def Roots.fee (R : J.Roots E) (e : E × Bool) :=
  R.w e.1 - 2 * J.q.loss (R.table e.1)

def still (J : Instance G) (z : J.Word) :=
  univ.filter fun i ↦ z i ≠ J.x i ∧ J.move i (z i) = 0

structure Trace [Fintype G] (R : J.Roots E) (z : J.Word)
    (L : List (SimpleCycle R.graph)) : Prop where
  best : J.optimal z
  few : L.length < Fintype.card G
  quiet : (J.still z).card < Fintype.card G
  counts : ∀ i k, |J.move i (z i) k| =
    ((L.flatMap fun C ↦ C.arcs).map (R.usage i k)).sum
  bill : ((L.flatMap fun C ↦ C.arcs).map R.fee).sum ≤ J.excess z

def OptimalTrace : Prop :=
  ∀ {G E : Type} [AddCommGroup G] [Fintype G] {J : Instance G} {r : ℕ} (R : J.Roots E),
    R.Full → J.Ready r → ∀ y, J.optimal y →
      ∃ (z : J.Word) (L : List (SimpleCycle R.graph)), Trace R z L

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Uniform bounds for an optimal trace and its reflected reverse -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs
open scoped Classical

def TraceBounds : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ D : ℕ,
    ∀ P C U N : ℕ, 0 < C → 0 < U → 0 < N → ∃ M L : ℕ,
    ∀ {r B : ℕ} {J : Instance G} {E : Type} {R : J.Roots E}
      {A : Atlas J.n G} {H : AddSubgroup G} {t : ℤ}
      {y : J.Word} {Ls : List (SimpleCycle R.graph)},
    J.Ready r → Instance.Trace R y Ls → 0 < t →
    2 * J.q.R ≤ J.excess y → J.excess y ≤ t → t ≤ 4 * J.excess y →
    let τ := (t : ℚ) / U
    let b := τ / C
    A.Good R H b P M B → (J.rare H τ).card ≤ (Fintype.card G)^2 →
    ∃ (W : List (Walk R.graph)) (F : Finset (Fin J.s)),
      W.length ≤ M ∧ ((W.flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum ≤ M ∧
      (∀ e ∈ Ls.flatMap (fun c ↦ c.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs) ∧
      F.card ≤ L ∧ ∀ i ∉ F, y i ≠ J.x i →
        i ∉ J.rare H τ ∧ J.move i (y i) ≠ 0 ∧
        (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
        (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧
        (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
        ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → ∀ s, A.y (v,s) < 1/16

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Charging a list of simple cycles by the weights of their tails -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

abbrev arcs (Ls : List (SimpleCycle R.graph)) := Ls.flatMap fun C ↦ C.arcs

section

variable {I : Type} (l : List I) (f g : I → ℚ)

def tally := (l.map f).sum

theorem tally_add :
    tally l (fun e ↦ f e + g e) = tally l f + tally l g := by
  induction l <;> simp_all [tally]
  ring

theorem tally_mul (a : ℚ) : tally l (fun e ↦ a * f e) = a * tally l f := by
  induction l <;> simp_all [tally,mul_add]

theorem tally_le (h : ∀ i, f i ≤ g i) : tally l f ≤ tally l g := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih => exact add_le_add (h j) ih

theorem tally_nn (h : ∀ i, 0 ≤ f i) : 0 ≤ tally l f :=
  List.sum_nonneg fun z hz ↦ by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact h i

theorem within (h : ∀ i, 0 ≤ f i) {j : I} (mem : j ∈ l) : f j ≤ tally l f := by
  induction l with
  | nil => simp at mem
  | cons k l ih =>
    change _ ≤ f k + tally l f
    rcases List.mem_cons.mp mem with rfl|m
    · exact le_add_of_nonneg_right (tally_nn l f h)
    exact (ih m).trans (le_add_of_nonneg_left (h k))

theorem tally_cast (p : I → ℤ) :
    tally l (fun e ↦ (p e : ℚ)) = ((l.map p).sum : ℚ) := by
  induction l <;> simp_all [tally]

end

def part (R : J.Roots E) (l : List (E × Bool)) (f : E × Bool → ℚ) (i : Fin J.s) :=
  tally l fun e ↦ if R.table e.1 = i then f e else 0

omit [AddCommGroup G] in
theorem part_sum (R : J.Roots E) (l : List (E × Bool)) (f : E × Bool → ℚ) :
    (∑ i, part R l f i) = tally l f := by
  induction l with
  | nil => simp [part,tally]
  | cons j l ih =>
    simp only [part,tally,List.map_cons,List.sum_cons,sum_add_distrib] at *
    simp [ih]

theorem ends {a z} {l : List (E × Bool)} (v : State (Fin J.n) → ℚ)
    (h : Follows R.graph a l z) :
    v a + tally l (fun j ↦ v (R.graph.head j)) =
      v z + tally l (fun j ↦ v (R.graph.tail j)) := by
  induction l generalizing a with
  | nil =>
    obtain rfl : a = z := h
    rfl
  | cons j l ih =>
    obtain ⟨rfl,h⟩ := h
    specialize ih h
    simp only [tally,List.map_cons,List.sum_cons] at *
    linarith

theorem tail_one (v : State (Fin J.n) → ℚ) (nn : ∀ x, 0 ≤ v x) (C : SimpleCycle R.graph) :
    tally C.arcs (fun j ↦ v (R.graph.tail j)) ≤ ∑ x, v x := by
  refine le_trans (b := ∑ x ∈ (C.arcs.map R.graph.tail).toFinset, v x) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ nn x)
  rw [List.sum_toFinset _ C.nodupVerts,List.map_map]
  exact le_rfl

theorem many (f : E × Bool → ℚ) (p : ℚ) (nn : 0 ≤ p)
    (one : ∀ C : SimpleCycle R.graph, tally C.arcs f ≤ p)
    (Ls : List (SimpleCycle R.graph)) {g : ℕ} (few : Ls.length ≤ g) :
    tally (arcs Ls) f ≤ g * p := by
  refine le_trans (b := (Ls.length : ℚ) * p) ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast few) nn)
  clear few
  induction Ls with
  | nil => simp [arcs,tally]
  | cons C L ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simpa only [arcs,tally,List.flatMap_cons,List.map_append,List.sum_append]
      using add_le_add (one C) ih

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

end

/-! # At most six signed tails from any table on a simple cycle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

def site (J : Instance G) (i : Fin J.s) (k : Fin 3) : Finset (State (Fin J.n)) :=
  match J.A i k with
  | none => ∅
  | some v => {v,mate v}

def ports (J : Instance G) (i : Fin J.s) := univ.biUnion (site J i)

omit [AddCommGroup G] in
theorem ports_card (J : Instance G) (i : Fin J.s) : (ports J i).card ≤ 6 := by
  refine (card_biUnion_le_card_mul _ (site J i) 2 ?_).trans (by simp)
  intro k _
  unfold site
  split
  · simp
  exact (card_insert_le ..).trans (by simp)

theorem tail_port (R : J.Roots E) (e : E × Bool) :
    R.graph.tail e ∈ ports J (R.table e.1) := by
  rcases e with ⟨e,_|_⟩
  · exact mem_biUnion.mpr ⟨R.minus e,mem_univ _,by
      simp [site,R.atMinus,Roots.graph,gainLift]⟩
  exact mem_biUnion.mpr ⟨R.plus e,mem_univ _,by
    simp [site,R.atPlus,Roots.graph,gainLift]⟩

variable [Fintype G]

theorem count (tr : Trace R y Ls) (i : Fin J.s) :
    part R (arcs Ls) (fun _ ↦ 1) i ≤ 6 * (Fintype.card G : ℚ) := by
  let f := fun e : E × Bool ↦ if R.table e.1 = i then (1:ℚ) else 0
  let v := fun x ↦ if x ∈ ports J i then (1:ℚ) else 0
  rw [mul_comm]
  refine many f 6 (by norm_num) (fun C ↦ ?_) Ls tr.few.le
  refine le_trans (tally_le _ f (fun j ↦ v (R.graph.tail j)) ?_) ?_
  · intro e
    by_cases eq : R.table e.1 = i
    · subst i
      simp [v,f,tail_port]
    simp [f,v,eq]
    split <;> norm_num
  refine le_trans (tail_one v (by intro; unfold v; split <;> norm_num) C) ?_
  simpa [v] using (show ((ports J i).card : ℚ) ≤ 6 by exact_mod_cast ports_card J i)

theorem coordinate (tr : Trace R y Ls) (i : Fin J.s) (k : Fin 3) :
    |J.move i (y i) k| ≤ ((6 * Fintype.card G : ℕ) : ℤ) := by
  rw [tr.counts]
  suffices tally (arcs Ls) (fun e ↦ (R.usage i k e : ℚ)) ≤ 6 * Fintype.card G by
    rw [tally_cast] at this
    exact_mod_cast this
  refine le_trans (tally_le _ _ _ ?_) (count tr i)
  intro e
  simp only [Roots.usage,rootKey]
  split_ifs <;> norm_num

theorem lossBound (ok : J.Ready r) (tr : Trace R y Ls) :
    tally (arcs Ls) (fun e ↦ (J.q.loss (R.table e.1) : ℚ)) ≤
      6 * Fintype.card G * (J.q.R : ℚ) := by
  rw [← part_sum R,← ok.quoted.budget,Int.cast_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have he : part R (arcs Ls) (fun e ↦ (J.q.loss (R.table e.1) : ℚ)) i =
      J.q.loss i * part R (arcs Ls) (fun _ ↦ 1) i := by
    unfold part
    rw [← tally_mul]
    congr 1
    funext e
    split <;> simp_all
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_right (count tr i) (by exact_mod_cast ok.quoted.nonneg i)

theorem arcWeight (ok : J.Ready r) (tr : Trace R y Ls) {t : ℤ}
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t) :
    tally (arcs Ls) (fun e ↦ (R.w e.1 : ℚ)) ≤ (1 + 6 * Fintype.card G) * (t : ℚ) := by
  have cost : tally (arcs Ls) (fun e ↦ (R.fee e : ℚ)) ≤ (t : ℚ) := by
    rw [tally_cast]
    exact_mod_cast tr.bill.trans ub
  have b : 2 * (J.q.R:ℚ) ≤ t := by exact_mod_cast lb.trans ub
  have eq (e : E × Bool) : (R.w e.1 : ℚ) = (R.fee e : ℚ) + 2 * J.q.loss (R.table e.1) := by
    simp [Roots.fee]
  simp_rw [eq]
  rw [tally_add,tally_mul]
  linarith [lossBound ok tr,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (Fintype.card G:ℚ))]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

end

/-! # Charging both signs at the two ends of every occurrence -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

def pair (A : Atlas J.n G) (v : State (Fin J.n)) := A.y v + A.y (mate v)

def paid (A : Atlas J.n G) (R : J.Roots E) (e : E × Bool) :=
  pair (J := J) A (R.graph.tail e) + pair (J := J) A (R.graph.head e)

theorem pair_nn (good : A.Good R H b P M B) (v) : 0 ≤ pair (J := J) A v :=
  add_nonneg (good.nonneg _) (good.nonneg _)

theorem paid_nn (good : A.Good R H b P M B) (e) : 0 ≤ paid A R e :=
  add_nonneg (pair_nn good _) (pair_nn good _)

theorem paid_eq (A : Atlas J.n G) (R : J.Roots E) (e : E × Bool) :
    paid A R e = pair (J := J) A (R.dart e.1).tail + pair (J := J) A (R.dart e.1).head := by
  have he (v : State (Fin J.n)) : pair (J := J) A (mate v) = pair (J := J) A v := by
    simp [pair,mate,add_comm]
  rcases e with ⟨u,_|_⟩ <;> simp [paid,Roots.graph,gainLift,he,add_comm]

theorem paid_one (good : A.Good R H b P M B) (C : SimpleCycle R.graph) :
    tally C.arcs (paid A R) ≤ 4 * (P : ℚ) := by
  let v := pair (J := J) A
  have eq : (∑ x, v x) = 2 * ∑ x, A.y x := by
    let f : Equiv.Perm (State (Fin J.n)) := ⟨mate,mate,by simp [Function.LeftInverse,mate],
      by simp [Function.RightInverse,Function.LeftInverse,mate]⟩
    exact (sum_add_distrib).trans
      (by rw [two_mul]; exact congrArg (_ + ·) (Equiv.sum_comp f A.y))
  have t := tail_one v (pair_nn good) C
  have h := ends v C.follows
  rw [C.closed] at h
  unfold paid
  rw [tally_add]
  change tally C.arcs (fun j ↦ v (R.graph.tail j)) +
    tally C.arcs (fun j ↦ v (R.graph.head j)) ≤ _
  linarith [good.budget]

variable [Fintype G]

theorem paid_all (good : A.Good R H b P M B) (tr : Trace R y Ls) :
    tally (arcs Ls) (paid A R) ≤ 4 * Fintype.card G * (P : ℚ) := by
  rw [mul_assoc,mul_left_comm]
  exact many _ _ (by positivity) (paid_one good) _ tr.few.le

theorem used (tr : Trace R y Ls) {i k} (ne : J.move i (y i) k ≠ 0) :
    ∃ e ∈ arcs Ls, R.table e.1 = i ∧ (k = R.plus e.1 ∨ k = R.minus e.1) := by
  by_contra! no
  have eq : ((arcs Ls).map (R.usage i k)).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    by_cases j : R.table e.1 = i
    · obtain ⟨p,q⟩ := no e he j
      simp [Roots.usage,rootKey,p,q]
    simp [Roots.usage,j]
  exact ne (abs_eq_zero.mp ((tr.counts i k).trans eq))

theorem toll_small (good : A.Good R H b P M B) (tr : Trace R y Ls) {i}
    (small : part R (arcs Ls) (paid A R) i < 1/16)
    (k v a) (atv : J.A i k = some (v,a)) (ne : J.move i (y i) k ≠ 0) (s) :
    A.y (v,s) < 1/16 := by
  obtain ⟨e,mem,rfl,hk⟩ := used tr ne
  have bound : paid A R e < 1/16 := by
    refine lt_of_le_of_lt ?_ small
    have h := within (arcs Ls)
      (fun j ↦ if R.table j.1 = R.table e.1 then paid A R j else 0)
      (fun _ ↦ by split; exact paid_nn good _; exact le_rfl) mem
    simpa only [ite_true,part] using h
  have step : A.y (v,s) ≤ pair (J := J) A (v,a) := by
    have u := good.nonneg (v,true)
    have w := good.nonneg (v,false)
    cases s <;> cases a <;> simp [pair,mate] <;> linarith
  refine lt_of_le_of_lt (step.trans ?_) bound
  rw [paid_eq]
  rcases hk with rfl|rfl
  · rw [Option.some.inj (atv.symm.trans (R.atPlus _))]
    exact le_add_of_nonneg_right (pair_nn good _)
  rw [Option.some.inj (atv.symm.trans (R.atMinus _))]
  exact le_add_of_nonneg_left (pair_nn good _)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

end

/-! # Giving the order algorithm both orientations of every cycle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

open private Equality.flip Equality.reverse_follows from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

def reflect (C : SimpleCycle R.graph) : Walk R.graph :=
  ⟨_,_,_,Equality.reverse_follows C.follows⟩

def walks (Ls : List (SimpleCycle R.graph)) :=
  Ls.flatMap fun C ↦ [C.toWalk,reflect C]

theorem size (Ls : List (SimpleCycle R.graph)) : (walks Ls).length = 2 * Ls.length := by
  induction Ls with
  | nil => rfl
  | cons C L ih => simp only [walks,List.flatMap_cons,List.length_append,List.length_cons] at *
                   simp; omega

theorem included (Ls : List (SimpleCycle R.graph)) (e) (he : e ∈ arcs Ls) (s : Bool) :
    (e.1,s) ∈ (walks Ls).flatMap Walk.arcs := by
  obtain ⟨C,hC,he⟩ := List.mem_flatMap.mp he
  have left : e ∈ (walks Ls).flatMap Walk.arcs :=
    List.mem_flatMap.mpr ⟨C.toWalk,List.mem_flatMap.mpr ⟨C,hC,by simp⟩,he⟩
  have right : Equality.flip e ∈ (walks Ls).flatMap Walk.arcs := by
    refine List.mem_flatMap.mpr ⟨reflect C,List.mem_flatMap.mpr ⟨C,hC,by simp⟩,?_⟩
    exact List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩
  rcases e with ⟨j,_|_⟩ <;> cases s <;> first | exact left | exact right

theorem flipped (A : Atlas J.n G) (R : J.Roots E) (b : ℚ) (e : E × Bool) :
    A.len R b (Equality.flip e) = A.len R b e := by
  rcases e with ⟨i,_|_⟩ <;> simp [Atlas.len,Roots.graph,gainLift,Equality.flip,mate] <;> ring

theorem doubled (A : Atlas J.n G) (b : ℚ) (Ls : List (SimpleCycle R.graph)) :
    (((walks Ls).flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum =
      8 * tally (arcs Ls) (A.len R b) := by
  have rev (C : SimpleCycle R.graph) :
      tally (reflect C).arcs (A.len R b) = tally C.arcs (A.len R b) := by
    simp [reflect,tally,List.map_map,List.map_reverse,List.sum_reverse,Function.comp_def,flipped]
  change tally _ _ = _
  rw [tally_mul]
  induction Ls with
  | nil => simp [tally,walks,arcs]
  | cons C L ih =>
    have h := rev C
    simp only [walks,arcs,tally,List.flatMap_cons,List.flatMap_nil,List.flatMap_append,
      List.map_append,List.sum_append,List.map_nil,List.sum_nil] at *
    linarith

theorem len_bound (good : A.Good R H b P M B) (e : E × Bool) :
    A.len R b e ≤ (1/b) * (R.w e.1 : ℚ) + paid A R e := by
  unfold Atlas.len paid pair
  rw [one_div,← div_eq_inv_mul]
  linarith [good.nonneg (R.graph.tail e),good.nonneg (mate (R.graph.head e))]

def limit (g U C P : ℕ) := 2*g + 8*((1+6*g)*U*C+4*g*P)

theorem cancel {t : ℤ} {U C : ℕ} (pos : 0 < t) (u : 0 < U) (c : 0 < C) (a : ℚ) :
    1/((t : ℚ)/U/C) * (a*t) = a * U * C := by
  field_simp

variable [Fintype G]

theorem walk_cost {t : ℤ} {U C : ℕ} (ok : J.Ready r) (tr : Trace R y Ls)
    (pos : 0 < t) (u : 0 < U) (c : 0 < C)
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t)
    (good : A.Good R H ((t:ℚ)/U/C) P M B) :
    (((walks Ls).flatMap Walk.arcs).map (fun j ↦ 4 * A.len R ((t:ℚ)/U/C) j)).sum ≤
      (limit (Fintype.card G) U C P : ℚ) := by
  rw [doubled]
  have s := tally_le (arcs Ls) _ _ (len_bound good)
  rw [tally_add,tally_mul] at s
  have w := mul_le_mul_of_nonneg_left (arcWeight ok tr lb ub)
    (by positivity : 0 ≤ 1/((t:ℚ)/U/C))
  rw [cancel pos u c] at w
  unfold limit
  push_cast
  linarith [s.trans (add_le_add w (paid_all good tr)),Nat.cast_nonneg (α := ℚ) (Fintype.card G)]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

end

/-! # Counting expensive tables and tables meeting expensive vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

variable [Fintype G]

def costs (J : Instance G) (y : J.Word) (i : Fin J.s) :=
  (J.weight i (y i) : ℚ) + (J.weight i (J.x i) : ℚ)

omit [Fintype G] in
theorem costs_nn (ok : J.Ready r) (i) : 0 ≤ costs J y i :=
  add_nonneg (by exact_mod_cast weight_nonneg ok i (y i))
    (by exact_mod_cast weight_nonneg ok i (J.x i))

theorem total_cost {t : ℤ} (ok : J.Ready r) (tr : Trace R y Ls)
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t) :
    ∑ i, costs J y i ≤ 3 * (t:ℚ) := by
  have bal : J.effect y = 0 := by rw [effect_eq,tr.best.1.1,sub_self]
  have eq (i) : J.weight i (y i) + J.weight i (J.x i) =
      J.reduced i (y i) + 4 * J.q.loss i := by
    simp only [weight,reduced,contrib_self]
    simp
    ring
  have b : ∑ i, (J.weight i (y i) + J.weight i (J.x i)) ≤ 3*t := by
    simp_rw [eq]
    rw [sum_add_distrib,← expense,expense_eq bal,← Finset.mul_sum,ok.quoted.budget]
    omega
  unfold costs
  exact_mod_cast b

def rate (A : Atlas J.n G) (R : J.Roots E) (y : J.Word)
    (Ls : List (SimpleCycle R.graph)) (b : ℚ) (i : Fin J.s) :=
  1/b * costs J y i + part R (arcs Ls) (paid A R) i

omit [Fintype G] in
theorem part_nn (good : A.Good R H b P M B) (i) :
    0 ≤ part R (arcs Ls) (paid A R) i :=
  tally_nn _ _ fun _ ↦ by split; exact paid_nn good _; exact le_rfl

omit [Fintype G] in
theorem rate_nn (ok : J.Ready r) (good : A.Good R H b P M B) (bp : 0 < b) (i) :
    0 ≤ rate A R y Ls b i :=
  add_nonneg (mul_nonneg (by positivity) (costs_nn ok i)) (part_nn good i)

def cap (g U C P N : ℕ) := 32*N*(3*U*C+4*g*P)

theorem total_rate {t : ℤ} {U C : ℕ} (ok : J.Ready r) (tr : Trace R y Ls)
    (pos : 0 < t) (u : 0 < U) (c : 0 < C)
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t)
    (good : A.Good R H ((t:ℚ)/U/C) P M B) :
    ∑ i, rate A R y Ls ((t:ℚ)/U/C) i ≤ 3*(U:ℚ)*C + 4*Fintype.card G*P := by
  unfold rate
  rw [sum_add_distrib,← Finset.mul_sum,part_sum]
  have w := mul_le_mul_of_nonneg_left (total_cost ok tr lb ub)
    (by positivity : 0 ≤ 1/((t:ℚ)/U/C))
  rw [cancel pos u c] at w
  exact add_le_add w (paid_all good tr)

def heavy (N : ℕ) (z : Fin J.s → ℚ) := univ.filter fun i ↦ 1 ≤ 32 * (N:ℚ) * z i

omit [AddCommGroup G] [Fintype G] in
theorem heavy_card {N g U C : ℕ} {z : Fin J.s → ℚ}
    (nn : ∀ i, 0 ≤ z i) (sum : ∑ i, z i ≤ 3*(U:ℚ)*C + 4*g*P) :
    (heavy (J := J) N z).card ≤ cap g U C P N := by
  let S := Lengths.heavy (J := J) N z
  have h : (S.card : ℚ) ≤ 32*N*(3*(U:ℚ)*C + 4*g*P) := by
    calc
      _ = ∑ _i ∈ S, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ S, 32 * (N:ℚ) * z i := sum_le_sum fun _ h ↦ (mem_filter.mp h).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ nn i).trans sum)
          (by positivity)
  unfold cap
  exact_mod_cast h

omit [Fintype G] in
theorem light {N : ℕ} (ok : J.Ready r) (good : A.Good R H b P M B)
    (bp : 0 < b) (n : 0 < N) (i)
    (h : i ∉ heavy (J := J) N (rate A R y Ls b)) :
    (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧ (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
    part R (arcs Ls) (paid A R) i < 1/16 := by
  have lt : 32*(N:ℚ)*rate A R y Ls b i < 1 :=
    lt_of_not_ge fun e ↦ h (mem_filter.mpr ⟨mem_univ _,e⟩)
  have np : 1 ≤ (N:ℚ) := by exact_mod_cast n
  have lp : 0 < 32 * (N:ℚ) := by positivity
  have a := part_nn (Ls := Ls) good i
  have f := costs_nn (y := y) ok i
  have amount : costs J y i ≤ (b/32)/N := by
    have le : 32*(N:ℚ)*(1/b * costs J y i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a) lp.le).trans lt.le
    field_simp at le ⊢
    linarith
  have w : 0 ≤ (J.weight i (y i):ℚ) := by exact_mod_cast weight_nonneg ok i _
  have z : 0 ≤ (J.weight i (J.x i):ℚ) := by exact_mod_cast weight_nonneg ok i _
  refine ⟨(le_add_of_nonneg_right z).trans amount,(le_add_of_nonneg_left w).trans amount,?_⟩
  have small := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ 1/b) f)) lp.le).trans_lt lt
  nlinarith

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Lengths

end

/-! # Uniform trace bounds for the ordered repair algorithm -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs Lengths
open scoped Classical

theorem traceBounds : TraceBounds := by
  intro G _ _
  let g := Fintype.card G
  refine ⟨6*g,?_⟩
  intro P C U N c u n
  refine ⟨limit g U C P, g^2 + g + cap g U C P N,?_⟩
  intro r B J E R A H t y Ls ok tr pos lb ub _ τ b
  have bp : 0 < b := by unfold b τ; positivity
  intro good rare
  let z := rate A R y Ls b
  let Q := Lengths.heavy (J := J) N z
  let F := J.rare H τ ∪ J.still y ∪ Q
  refine ⟨walks Ls,F,?_,walk_cost ok tr pos u c lb ub good,included Ls,?_,?_⟩
  · rw [size]
    exact (Nat.mul_le_mul_left 2 tr.few.le).trans (Nat.le_add_right ..)
  · have bound : Q.card ≤ cap g U C P N :=
      heavy_card (J := J) (z := z) (rate_nn ok good bp) (total_rate ok tr pos u c lb ub good)
    exact (card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add rare tr.quiet.le)) bound)
  intro i off ne
  have small : i ∉ Q := fun hi ↦ off (mem_union_right _ hi)
  have no : i ∉ J.rare H τ ∪ J.still y := fun hi ↦ off (mem_union_left _ hi)
  have move : J.move i (y i) ≠ 0 :=
    fun eq ↦ no (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ne,eq⟩))
  obtain ⟨change,base,hot⟩ := light ok good bp n i small
  exact ⟨fun hi ↦ no (mem_union_left _ hi),move,coordinate tr i,change,base,toll_small good tr hot⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Tables incident to crossed arcs on an ordered boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Instance G}
  {E : Type} {R : J.Roots E}

def Roots.busy (R : J.Roots E) (W : List (Walk R.graph))
    (X : Finset (State (Fin J.n))) : Finset (Fin J.s) :=
  (((W.flatMap Walk.arcs).filter (fun j ↦ decide (Atlas.crosses R.graph X j))).map
    (fun j ↦ R.table j.1)).toFinset

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Crossed arcs and the support of a traced move -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Instance G}
  {E : Type} {R : J.Roots E}

theorem Roots.busy_card (R : J.Roots E) (W : List (Walk R.graph))
    (X : Finset (State (Fin J.n))) : (R.busy W X).card ≤ Atlas.hits R.graph W X := by
  unfold busy Atlas.hits
  exact (List.toFinset_card_le _).trans (List.length_map ..).le

variable {W : List (Walk R.graph)} {X : Finset (State (Fin J.n))}
  {i : Fin J.s} {k : Fin 3} {u : E}

theorem Roots.no_cross (nb : i ∉ R.busy W X) (table : R.table u = i)
    (all : ∀ s : Bool, (u,s) ∈ W.flatMap Walk.arcs) :
    ∀ s, ¬ Atlas.crosses R.graph X (u,s) := by
  intro s h
  apply nb
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(u,s),List.mem_filter.mpr ⟨all s,decide_eq_true h⟩,table⟩)

omit [AddCommGroup G] in
theorem Roots.ends_ne (R : J.Roots E) (u : E) : R.plus u ≠ R.minus u := by
  intro h
  have eq := R.atPlus u
  rw [h,R.atMinus] at eq
  exact (R.dart u).diff (congrArg Prod.fst (Option.some.inj eq.symm))

omit [AddCommGroup G] in
private theorem usage_zero (R : J.Roots E) (i) (k) (L : List (E × Bool)) :
    ((L.map (R.usage i k)).sum = 0) ↔ ∀ e ∈ L, R.usage i k e = 0 := by
  have nn (e) : 0 ≤ R.usage i k e := by unfold Roots.usage; split <;> simp
  induction L with
  | nil => simp
  | cons e L ih =>
    have := nn e
    have : 0 ≤ (L.map (R.usage i k)).sum :=
      List.sum_nonneg fun _ hj ↦ by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj; exact nn j
    rw [List.map_cons,List.sum_cons,List.forall_mem_cons]
    constructor
    · intro h
      exact ⟨by omega,ih.mp (by omega)⟩
    rintro ⟨h,hs⟩
    rw [h,ih.mpr hs,zero_add]

variable [Fintype G] {y : J.Word} {L : List (SimpleCycle R.graph)}

theorem Trace.moved (trace : Trace R y L) :
    J.move i (y i) k ≠ 0 ↔ ∃ e ∈ L.flatMap (fun C ↦ C.arcs),
      R.table e.1 = i ∧ (k = R.plus e.1 ∨ k = R.minus e.1) := by
  rw [← abs_ne_zero,trace.counts,Ne,usage_zero]
  push Not
  apply exists_congr
  intro e
  have := R.ends_ne e.1
  by_cases eq : R.table e.1 = i
  · by_cases a : k = R.plus e.1
    · simp [Roots.usage,eq,a,rootKey,this]
    by_cases b : k = R.minus e.1
    · simp [Roots.usage,eq,b,rootKey,this.symm]
    simp [Roots.usage,eq,a,b,rootKey]
  simp [Roots.usage,eq]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Equal boundary status and complete coverage of an uncut table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Instance G}
  {E : Type} {R : J.Roots E}

variable {i : Fin J.s} {X : Finset (State (Fin J.n))}

private def inside (J : Instance G) (i : Fin J.s) (X : Finset (State (Fin J.n))) (k : Fin 3) :=
  ∃ v a, J.A i k = some (v,a) ∧ ∀ s, (v,s) ∈ X

omit [AddCommGroup G] in
private theorem inside_iff {k} {v a} (pv : J.A i k = some (v,a)) :
    inside J i X k ↔ ∀ s, (v,s) ∈ X := by simp [inside,pv]

private theorem across {u : E} (table : R.table u = i)
    (no : ∀ s, ¬ Atlas.crosses R.graph X (u,s)) :
    inside J i X (R.plus u) ↔ inside J i X (R.minus u) := by
  subst i
  rw [inside_iff (R.atPlus u),inside_iff (R.atMinus u)]
  have f : (R.dart u).tail ∈ X ↔ (R.dart u).head ∈ X := not_not.mp (no true)
  have b : mate (R.dart u).head ∈ X ↔ mate (R.dart u).tail ∈ X := not_not.mp (no false)
  have atBoth (x : State (Fin J.n)) :
      (∀ s, (x.1,s) ∈ X) ↔ x ∈ X ∧ mate x ∈ X := by
    obtain ⟨v,_|_⟩ := x <;> simp [mate,Bool.forall_bool,and_comm]
  rw [atBoth,atBoth,f,b]

private theorem intersect {P : Fin 3 → Prop} {k l a b c d}
    (ab : a ≠ b) (cd : c ≠ d) (fk : k = a ∨ k = b) (fl : l = c ∨ l = d)
    (one : P a ↔ P b) (two : P c ↔ P d) : P k ↔ P l := by
  have mid : P a ↔ P c := by
    have : a = c ∨ b = c ∨ a = d ∨ b = d := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rfl
    · exact one
    · exact two.symm
    exact one.trans two.symm
  rcases fk with rfl|rfl <;> rcases fl with rfl|rfl
  · exact mid
  · exact mid.trans two
  · exact one.symm.trans mid
  exact one.symm.trans (mid.trans two)

variable [Fintype G] {r : ℕ} {y : J.Word} {L : List (SimpleCycle R.graph)}
  {W : List (Walk R.graph)} {Y : Finset (State (Fin J.n))}

theorem uncovered (_ready : J.Ready r) (trace : Trace R y L)
    (both : ∀ e ∈ L.flatMap (fun C ↦ C.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs)
    (nb : i ∉ R.busy W X) {k l : Fin 3} {v w : Fin J.n} {a b : Bool}
    (pv : J.A i k = some (v,a)) (pw : J.A i l = some (w,b))
    (mk : J.move i (y i) k ≠ 0) (ml : J.move i (y i) l ≠ 0) :
    (∀ s, (v,s) ∈ X) ↔ (∀ s, (w,s) ∈ X) := by
  obtain ⟨e,he,te,ek⟩ := trace.moved.mp mk
  obtain ⟨f,hf,tf,fl⟩ := trace.moved.mp ml
  rw [← inside_iff pv,← inside_iff pw]
  exact intersect (R.ends_ne _) (R.ends_ne _) ek fl
    (across te (Roots.no_cross nb te (both _ he)))
    (across tf (Roots.no_cross nb tf (both _ hf)))

theorem covered {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {π : Fin J.n → G} {σ : G}
    {U : Fin J.s → Finset (Fin 3)}
    (_ready : J.Ready r) (trace : Trace R y L)
    (both : ∀ e ∈ L.flatMap (fun C ↦ C.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs)
    (nbX : i ∉ R.busy W X) (nbY : i ∉ R.busy W Y)
    (data : A.PieceData R H b X Y π σ U)
    (fresh : ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → A.Fresh X Y v) :
    ∀ k ∉ U i, J.move i (y i) k = 0 := by
  intro k hk
  by_contra mk
  obtain ⟨e,he,table,pos⟩ := trace.moved.mp mk
  have ht := fresh _ _ _ (table ▸ R.atPlus e.1 : J.A i (R.plus e.1) = some (R.dart e.1).tail)
    (trace.moved.mpr ⟨e,he,table,Or.inl rfl⟩)
  have hh := fresh _ _ _ (table ▸ R.atMinus e.1 : J.A i (R.minus e.1) = some (R.dart e.1).head)
    (trace.moved.mpr ⟨e,he,table,Or.inr rfl⟩)
  have cv := data.covers e.1 ht hh (Roots.no_cross nbX table (both _ he))
    (Roots.no_cross nbY table (both _ he))
  rw [table] at cv
  exact hk (pos.elim (fun eq ↦ eq.symm ▸ cv.1) (fun eq ↦ eq.symm ▸ cv.2))

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Minimum-price paths in a ranked list of transitions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

structure Chain (m : ℕ) (V : Type) where
  first : V
  last : V
  ok : Fin m → Prop
  src : Fin m → V
  dst : Fin m → V
  price : Fin m → ℤ

namespace Chain

variable {m : ℕ} {V : Type} (D : Chain m V)

def Path : V → List (Fin m) → V → Prop
  | a, [], b => a = b
  | a, i :: L, b => D.ok i ∧ D.src i = a ∧ Path (D.dst i) L b

def Ranked := ∃ ρ : V → ℕ, ∀ i, D.ok i → ρ (D.src i) < ρ (D.dst i)

def input : Value :=
  .pair (.mask (univ.filter D.ok)) (.pair (.integerVector D.price)
    (.pair (.bit (decide (D.first = D.last)))
      (.pair (.mask (univ.filter fun i ↦ D.src i = D.first))
        (.pair (.mask (univ.filter fun i ↦ D.dst i = D.last))
          (.vec m fun i ↦ .mask (univ.filter fun j ↦ D.dst i = D.src j))))))

def output (yes : Prop) (L : List (Fin m)) : Value :=
  .pair (.bit (decide yes)) (.vec L.length fun j ↦ .idx (L.get j).val)

end Chain

def ChainPrice : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {m : Ω → ℕ} {V : Ω → Type}
    {D : ∀ i, Chain (m i) (V i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (D i).input) → (∀ i, (D i).Ranked) →
    ∃ (yes : Ω → Prop) (L : ∀ i, List (Fin (m i))),
      BitData src (fun i ↦ Chain.output (yes i) (L i)) ∧
      ∀ i, (yes i → (D i).Path (D i).first (L i) (D i).last) ∧
        ∀ W, (D i).Path (D i).first W (D i).last →
          yes i ∧ ((L i).map (D i).price).sum ≤ (W.map (D i).price).sum

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # The minimum-price suffix recurrence -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

namespace Chain

open GroupConstrainedIP TrimodularIP.Margin Certificates

variable {m : ℕ} {V : Type} (D : Chain m V) {x z : V} {L : List (Fin m)}

theorem Path.nodup (h : D.Ranked) (path : D.Path x L z) : L.Nodup := by
  obtain ⟨ρ,rank⟩ := h
  suffices L.Nodup ∧ ∀ j ∈ L, ρ x ≤ ρ (D.src j) from this.1
  induction L generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ok,rfl,tail⟩ := path
    obtain ⟨nd,le⟩ := ih tail
    refine ⟨List.nodup_cons.mpr ⟨fun hi ↦ (rank i ok).not_ge (le i hi),nd⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact le_rfl
    exact le_trans (rank i ok).le (le j mem)

theorem short (h : D.Ranked) (path : D.Path x L z) : L.length ≤ m := by
  rw [← List.toFinset_card_of_nodup (Path.nodup D h path)]
  simpa using card_le_univ L.toFinset

structure Bid (m : ℕ) where
  yes : Prop
  word : List (Fin m)

def Bid.data (z : Bid m) := output z.yes z.word

def wins (x y : Bid m) := y.yes → x.yes ∧
  (x.word.map D.price).sum ≤ (y.word.map D.price).sum

theorem winner (v : Fin (m+1) → Bid m) : ∃ j, ∀ k, D.wins (v j) (v k) := by
  let S := univ.filter fun j ↦ (v j).yes
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,best⟩ := exists_min_image _ (fun j ↦ ((v j).word.map D.price).sum) h
    exact ⟨j,fun k hk ↦ ⟨(mem_filter.mp hj).2,best _ (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩⟩
  exact ⟨0,fun k hk ↦ (h ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩).elim⟩

def choices (U : V → Bid m) (x : V) : Fin (m+1) → Bid m :=
  Fin.cons ⟨x = D.last,[]⟩ (fun i ↦
    ⟨D.ok i ∧ D.src i = x ∧ (U (D.dst i)).yes, i :: (U (D.dst i)).word⟩)

def scan : ℕ → V → Bid m
  | 0 => fun x ↦ ⟨x = D.last,[]⟩
  | k+1 => fun x ↦
    let v := D.choices (scan k) x
    v (Machine.pick (D.winner v))

theorem scan_bound (k : ℕ) (x : V) : (D.scan k x).word.length ≤ k := by
  induction k generalizing x with
  | zero => simp [scan]
  | succ k ih =>
    suffices ∀ i, (D.choices (D.scan k) x i).word.length ≤ k+1 from this _
    intro i
    cases i using Fin.cases with
    | zero => simp [choices]
    | succ j => simpa [choices] using ih (D.dst j)

theorem scan_ok (k : ℕ) (x : V) :
    ((D.scan k x).yes → D.Path x (D.scan k x).word D.last) ∧
    ∀ W, W.length ≤ k → D.Path x W D.last →
      (D.scan k x).yes ∧ ((D.scan k x).word.map D.price).sum ≤ (W.map D.price).sum := by
  induction k generalizing x with
  | zero =>
    constructor
    · exact fun h ↦ h
    intro W len path
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact ⟨path,le_rfl⟩
  | succ k ih =>
    let v := D.choices (D.scan k) x
    let j := Machine.pick (D.winner v)
    have best (i) : D.wins (v j) (v i) := pick_spec (D.winner v) i
    constructor
    · suffices ∀ i, (v i).yes → D.Path x (v i).word D.last from this j
      intro i
      cases i using Fin.cases with
      | zero => simp [v,choices,Path]
      | succ l =>
        simp only [v,choices,Fin.cons_succ,Path]
        exact fun h ↦ ⟨h.1,h.2.1,(ih _).1 h.2.2⟩
    intro W len path
    cases W with
    | nil =>
      have yes : (v 0).yes := by simpa [v,choices] using (show x = D.last from path)
      have win := best 0 yes
      exact ⟨win.1,win.2.trans (by simp [v,choices])⟩
    | cons l L =>
      obtain ⟨ok,e,walk⟩ := path
      obtain ⟨su,le⟩ := (ih _).2 L (by simpa using len) walk
      have yes : (v l.succ).yes := by simpa [v,choices] using And.intro ok (And.intro e su)
      obtain ⟨yes',b⟩ := best l.succ yes
      exact ⟨yes',b.trans (by simpa [v,choices] using add_le_add_right le (D.price l))⟩

end Chain
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Evaluating and minimizing suffix prices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

namespace Chain

open GroupConstrainedIP TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {m k : Ω → ℕ}
  {V : Ω → Type} {D : ∀ i, Chain (m i) (V i)} {x y : ∀ i, Bid (m i)}

theorem costCode (d : SP E (fun i ↦ (D i).input))
    (a : SP E (fun i ↦ (x i).data)) :
    SP E (fun i ↦ .rat (((x i).word.map (D i).price).sum : ℤ)) := by
  have arr : SP E (fun i ↦ .rats fun j ↦
      ((D i).price ((x i).word.get j) : ℚ)) := by
    refine a.snd.len.vector fun _ l k ↦ ?_
    have edge := (a.snd.pull l).get (i := fun i ↦ i.2) k
    exact (d.snd.fst.pull l).entry (j := fun i : Steps (fun i ↦ (x i).word.length) ↦ (x i.1).word.get i.2) edge
  refine arr.sumQArray.congr fun i ↦ ?_
  rw [← Fin.sum_ofFn]
  change Value.rat (List.ofFn ((Int.cast : ℤ → ℚ) ∘ ((D i).price ∘ (x i).word.get))).sum = _
  rw [← List.map_ofFn,← List.map_ofFn,List.ofFn_get,Int.cast_list_sum]

theorem winsCode (d : SP E (fun i ↦ (D i).input))
    (a : SP E (fun i ↦ (x i).data)) (b : SP E (fun i ↦ (y i).data)) :
    SP E (fun i ↦ .bit (decide ((D i).wins (x i) (y i)))) := by
  have le := (costCode d a).leQ (costCode d b)
  exact (b.fst.imp (a.fst.conj le)).iff fun _ ↦ by simp only [wins,Int.cast_le]

theorem selectCode {f : ∀ i, Fin (m i+1) → Bid (m i)}
    (d : SP E (fun i ↦ (D i).input))
    (b : SP E (fun i ↦ .vec (m i+1) fun j ↦ (f i j).data)) :
    SP E (fun i ↦ (f i (Machine.pick ((D i).winner (f i)))).data) := by
  have j := b.len.selectIndex (R := fun i j ↦ ∀ k, (D i).wins (f i j) (f i k))
    (fun i ↦ (D i).winner (f i)) ?_
  · exact b.get j
  intro _ l j
  have a := (b.pull l).get (i := fun i ↦ i.2) j
  refine (b.len.pull l).all (R := fun i k ↦ (D i.1).wins (f i.1 i.2) (f i.1 k))
    fun _ r k ↦ ?_
  exact winsCode (d.pull (r.trans l)) (a.pull r)
    ((b.pull (r.trans l)).get (i := fun i ↦ i.2) k)

def state {m : ℕ} {V : Type} (D : Chain m V) (k : ℕ) :=
  Value.vec m fun i ↦ (D.scan k (D.dst i)).data

theorem nilCode {q : Ω → Prop} (h : SP E (fun i ↦ .bit (decide (q i)))) :
    SP E (fun i ↦ output (m := m i) (q i) []) :=
  h.both (Run.fixedVector fun j : Fin 0 ↦ Fin.elim0 j)

theorem stepCode {v : ∀ i, V i}
    (d : SP E (fun i ↦ (D i).input))
    (done : SP E (fun i ↦ .bit (decide (v i = (D i).last))))
    (source : SP E (fun i ↦ .vec (m i) fun j ↦ .bit (decide ((D i).src j = v i))))
    (u : SP E (fun i ↦ state (D i) (k i))) :
    SP E (fun i ↦ ((D i).scan (k i+1) (v i)).data) := by
  let f := fun i ↦ (D i).choices ((D i).scan (k i)) (v i)
  have rest : SP E (fun i ↦ .vec (m i) fun j ↦ (f i j.succ).data) := by
    refine u.len.vec fun _ l j ↦ ?_
    have old := (u.pull l).get (i := fun i ↦ i.2) j
    have ok := ((d.fst.pull l).mem j).iff (B := fun i ↦ (D i.1).ok i.2)
      fun i ↦ by simp
    have same := (source.pull l).get (i := fun i ↦ i.2) j
    refine ((ok.conj (same.conj old.fst)).both (old.snd.prepend j)).congr fun i ↦ ?_
    simp only [f,choices,Fin.cons_succ,Bid.data,output]
    congr 2
    funext t
    cases t using Fin.cases <;> rfl
  refine selectCode (f := f) d ?_
  refine (rest.prepend (nilCode (m := m) done)).congr fun i ↦ congrArg (Value.vec _) ?_
  funext t
  cases t using Fin.cases <;> rfl

end Chain
end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # A bounded sequence of relaxations with explicit minimizing paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

namespace Chain

open GroupConstrainedIP TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {m k : Ω → ℕ}
  {V : Ω → Type} {D : ∀ i, Chain (m i) (V i)} {x y : ∀ i, Bid (m i)}

theorem stateWords {m k : ℕ} {V : Type} (D : Chain m V) (le : k ≤ m) :
    (D.state k).words ≤ m * (m*m + m + 3) + m + 1 := by
  unfold state
  rw [Value.words]
  gcongr
  apply le_trans (b := ∑ _ : Fin m, (m*m + m + 3))
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    let L := (D.scan k (D.dst i)).word
    have b : L.length ≤ m := (D.scan_bound k _).trans le
    have c : ∑ j, ((L.get j).val + 1) ≤ m*m := by
      refine le_trans (b := ∑ _j : Fin L.length, m) ?_ ?_
      · exact Finset.sum_le_sum fun j _ ↦ (L.get j).isLt
      simpa using Nat.mul_le_mul_right m b
    simp only [Bid.data,output,Value.words]
    dsimp only [L] at b c
    omega
  simp

theorem finalCode {j : ∀ i, Fin (m i)}
    (d : SP E (fun i ↦ (D i).input)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((D i).dst (j i) = (D i).last))) :=
  (d.snd.snd.snd.snd.fst.mem a).iff fun _ ↦ by simp

theorem scanCode (d : SP E (fun i ↦ (D i).input)) :
    SP E (fun i ↦ (D i).state (m i)) := by
  have store : Storage E m (fun i k ↦ (D i).state k) (fun _ _ _ ↦ True) := by
    constructor
    · have n := d.fst.len.idx_time
      have t := ((n.mul (((n.mul n).add n).add (.const 3))).add n).add (.const 1)
      exact (t.pull Sigma.fst).mono fun i ↦ stateWords (D i.1) (by omega)
    refine (Small.const 0).mono fun i ↦ ?_
    simp [state,Bid.data,output,Value.width]
  have init : SP E (fun i ↦ (D i).state 0) := by
    refine d.fst.len.vec fun _ l j ↦ ?_
    exact nilCode (m := fun i ↦ m i.1) (finalCode (d.pull l) j)
  refine d.fst.len.fold init store fun _ l _ old ↦ ?_
  refine old.len.vec fun _ r j ↦ ?_
  have arg := d.pull (r.trans l)
  have adj := arg.snd.snd.snd.snd.snd.get (i := fun i ↦ i.2) j
  refine stepCode (k := fun i ↦ i.1.2.val) arg (finalCode arg j) ?_ (old.pull r)
  exact adj.len.vec fun _ t u ↦ ((adj.pull t).mem u).iff fun _ ↦ by simp [eq_comm]

theorem firstCode (d : SP E (fun i ↦ (D i).input)) :
    SP E (fun i ↦ ((D i).scan (m i+1) (D i).first).data) := by
  refine stepCode d d.snd.snd.fst ?_ (scanCode d)
  refine d.fst.len.vec fun _ l j ↦ ?_
  exact ((d.snd.snd.snd.fst.pull l).mem j).iff fun _ ↦ by simp

end Chain

theorem chainPrice : ChainPrice := by
  intro Ω src m V D hs hd rank
  let best := fun i ↦ (D i).scan (m i+1) (D i).first
  refine ⟨fun i ↦ (best i).yes,fun i ↦ (best i).word,bitData_iff.mpr ?_,?_⟩
  · exact TrimodularIP.Margin.Binary.map (bitData_iff.mp hs) (bitData_iff.mp hd)
      fun _ d ↦ Chain.firstCode d
  intro i
  have ok := (D i).scan_ok (m i+1) (D i).first
  exact ⟨ok.1,fun W path ↦ ok.2 W (((D i).short (rank i) path).trans (Nat.le_succ _)) path⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Using the list of bids and recovering the original table choices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {m : ℕ}

def board (w : Fin m → J.Offer) (d : J.Word) : Chain m J.Node where
  first := J.startNode
  last := J.stopNode d
  ok j := (w j).yes
  src j := (w j).test.src
  dst j := (w j).test.dst
  price j := (w j).fee

def retrieve (w : Fin m → J.Offer) : List (Fin m) → J.Word
  | [] => J.x
  | j :: l => J.overlay ((w j).test.label (w j).child) (retrieve w l)

def BoardSearch : Prop :=
  ChainPrice →
  ∀ {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {m : Ω → ℕ}
    {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ (J i).keys (d i)) →
    BitData src (fun i ↦ (J i).nodeData e (J i).startNode) →
    BitData src (fun i ↦ (J i).nodeData e ((J i).stopNode (d i))) →
    BitData src (fun i ↦ .vec (m i) fun j ↦ (w i j).data e) →
    (∀ i, (board (w i) (d i)).Ranked) →
    ∃ (yes : Ω → Prop) (L : ∀ i, List (Fin (m i))),
      BitData src (fun i ↦ output (J i).T (yes i) ((J i).overlay (d i) (retrieve (w i) (L i)))) ∧
      ∀ i, let Q := board (w i) (d i)
        (yes i → Q.Path Q.first (L i) Q.last) ∧
          ∀ W, Q.Path Q.first W Q.last →
            yes i ∧ ((L i).map Q.price).sum ≤ (W.map Q.price).sum

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Forming the chain by comparing frontier masks, table keys, and marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP TrimodularIP.Margin Certificates

namespace Search

variable {G : Type} [AddCommGroup G] {g : ℕ} {Ω : Type} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {m : Ω → ℕ}
  {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word}

omit [AddCommGroup G] in
private theorem nodeEq {x y : ∀ i, (J i).Node}
    (a : SP F (fun i ↦ (J i).nodeData e (x i)))
    (b : SP F (fun i ↦ (J i).nodeData e (y i))) :
    SP F (fun i ↦ .bit (decide (x i = y i))) := by
  have sets : SP F (fun i ↦ .bit (decide ((x i).1 = (y i).1))) := by
    refine (a.fst.len.all (R := fun i k ↦ (Atlas.number (J i).n).e k ∈ (x i).1 ↔
      (Atlas.number (J i).n).e k ∈ (y i).1) ?_).iff ?_
    · intro _ l j
      have p := Atlas.Code.readBit (a.fst.pull l) j
      have q := Atlas.Code.readBit (b.fst.pull l) j
      exact ((p.imp q).conj (q.imp p)).iff fun _ ↦ iff_iff_implies_and_implies.symm
    intro i
    constructor
    · intro eq
      ext v
      obtain ⟨k,rfl⟩ := (Atlas.number (J i).n).e.surjective v
      exact eq k
    intro eq k
    rw [eq]
  have word : SP F (fun i ↦ .bit (decide ((x i).2.1 = (y i).2.1))) := by
    refine (a.snd.fst.len.all (R := fun i k ↦ (x i).2.1 k = (y i).2.1 k) ?_).iff
      fun _ ↦ funext_iff.symm
    intro _ l j
    exact ((a.snd.fst.pull l).get (i := fun i ↦ i.2) j).eqFin
      ((b.snd.fst.pull l).get (i := fun i ↦ i.2) j)
  have mark := (a.snd.snd.eq b.snd.snd).iff (B := fun i ↦ (x i).2.2 = (y i).2.2)
    fun _ ↦ Fin.ext_iff.symm.trans e.symm.injective.eq_iff
  exact (sets.conj (word.conj mark)).iff fun _ ↦ by simp only [Prod.ext_iff]

private theorem source {m : ℕ} {V : Type} (D : Chain m V) (j : Fin m) :
    D.src j = D.first ↔ j ∈ univ.filter fun i ↦ D.src i = D.first := by simp

private theorem dest {m : ℕ} {V : Type} (D : Chain m V) (j : Fin m) :
    D.dst j = D.last ↔ j ∈ univ.filter fun i ↦ D.dst i = D.last := by simp

private theorem matchEdge {m : ℕ} {V : Type} (D : Chain m V) (j k : Fin m) :
    D.dst j = D.src k ↔ k ∈ univ.filter fun i ↦ D.dst j = D.src i := by simp

theorem chainInput
    (s : SP F (fun i ↦ (J i).nodeData e (J i).startNode))
    (t : SP F (fun i ↦ (J i).nodeData e ((J i).stopNode (d i))))
    (a : SP F (fun i ↦ .vec (m i) fun j ↦ (w i j).data e)) :
    SP F (fun i ↦ (board (w i) (d i)).input) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.mask fun _ l j ↦ ?_
    exact ((a.pull l).get (i := fun i ↦ i.2) j).fst.iff fun _ ↦
      ⟨fun h ↦ Finset.mem_filter.mpr ⟨mem_univ _,h⟩,fun h ↦ (Finset.mem_filter.mp h).2⟩
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.vector fun _ l j ↦ ?_
    exact ((a.pull l).get (i := fun i ↦ i.2) j).snd.snd.snd.fst
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact (nodeEq s t).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.mask fun _ l j ↦ ?_
    have row := (a.pull l).get (i := fun i ↦ i.2) j
    exact (nodeEq row.snd.fst (s.pull l)).iff fun i ↦
      source (board (w i.1) (d i.1)) i.2
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.mask fun _ l j ↦ ?_
    have row := (a.pull l).get (i := fun i ↦ i.2) j
    exact (nodeEq row.snd.snd.fst (t.pull l)).iff fun i ↦
      dest (board (w i.1) (d i.1)) i.2
  refine a.len.vec fun _ l j ↦ (a.len.pull l).mask fun _ u k ↦ ?_
  have prev := (a.pull l).get (i := fun i ↦ i.2) j
  have next := (a.pull (u.trans l)).get (i := fun i ↦ i.2) k
  exact (nodeEq (prev.snd.snd.fst.pull u) next.snd.fst).iff fun i ↦
    matchEdge (board (w i.1.1) (d i.1.1)) i.1.2 i.2

end Search

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Selecting the first change at each table, including an empty path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP TrimodularIP.Margin Certificates

namespace Search

variable {G : Type} [AddCommGroup G] {g : ℕ} {Ω : Type} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {m : Ω → ℕ}
  {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word}

def Earliest {n m : ℕ} (x : Fin n) (f : Fin m → Fin n) (v : Fin n) :=
  (v = x ∧ ∀ k, f k = x) ∨ (∃ k, f k ≠ x ∧ v = f k ∧ ∀ j, j < k → f j = x)

def value {J : Instance G} {m} (w : Fin m → J.Offer) (j : Fin m) : J.Word :=
  (w j).test.label (w j).child

omit [AddCommGroup G] in
theorem earliest_iff {J : Instance G} {m} (w : Fin m → J.Offer)
    (L : List (Fin m)) (i) (v : Fin (J.T i).size) :
    Earliest (J.x i) (fun k ↦ value w (L.get k) i) v ↔ v = retrieve w L i := by
  induction L with
  | nil => simp [Earliest,retrieve]
  | cons j L ih =>
    rw [retrieve,overlay]
    change _ ↔ v = if value w j i = J.x i then retrieve w L i else value w j i
    unfold Earliest at *
    by_cases h : value w j i = J.x i
    · simpa [Fin.forall_fin_succ,Fin.exists_fin_succ,h] using ih
    simp [Fin.forall_fin_succ,Fin.exists_fin_succ,h]

variable {n : Ω → ℕ} {x v : ∀ i, Fin (n i)} {f : ∀ i, Fin (m i) → Fin (n i)}

theorem isEarliest (base : SP F (fun i ↦ .idx (x i).val))
    (arr : SP F (fun i ↦ .vec (m i) fun j ↦ .idx (f i j).val))
    (key : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .bit (decide (Earliest (x i) (f i) (v i)))) := by
  have unchanged := arr.len.all (R := fun i k ↦ f i k = x i)
    fun _ l k ↦ ((arr.pull l).get (i := fun i ↦ i.2) k).eqFin (base.pull l)
  refine (((key.eqFin base).conj unchanged).disj (arr.len.any
    (R := fun i k ↦ f i k ≠ x i ∧ v i = f i k ∧ ∀ j, j < k → f i j = x i) ?_)).iff
    fun _ ↦ Iff.rfl
  intro _ l k
  have atK := (arr.pull l).get (i := fun i ↦ i.2) k
  refine (((atK.eqFin (base.pull l)).neg).conj (((key.pull l).eqFin atK).conj
    ((arr.len.pull l).all (R := fun (i : Steps m) j ↦ j < i.2 → f i.1 j = x i.1) ?_))).iff
    fun _ ↦ Iff.rfl
  intro _ u j
  have atJ := (arr.pull (u.trans l)).get (i := fun i ↦ i.2) j
  exact ((j.lt (k.pull u)).imp (atJ.eqFin (base.pull (u.trans l)))).iff fun _ ↦ Iff.rfl

variable {L : ∀ i, List (Fin (m i))} {k : ∀ i, Fin (J i).s}

omit [AddCommGroup G] in
theorem readOne (sz : SP F (fun i ↦ .idx ((J i).T (k i)).size))
    (base : SP F (fun i ↦ .idx ((J i).x (k i)).val))
    (offers : SP F (fun i ↦ .vec (m i) fun j ↦ (w i j).data e))
    (path : SP F (fun i ↦ .vec (L i).length fun j ↦ .idx ((L i).get j).val))
    (idx : SP F (fun i ↦ .idx (k i).val)) :
    SP F (fun i ↦ .idx (retrieve (w i) (L i) (k i)).val) := by
  let f := fun i j ↦ value (w i) ((L i).get j) (k i)
  have arr : SP F (fun i ↦ .vec (L i).length fun j ↦ .idx (f i j).val) := by
    refine path.len.vec fun _ l j ↦ ?_
    have u := (path.pull l).get (i := fun i ↦ i.2) j
    have offer := (offers.pull l).get (i := fun i ↦ (L i.1).get i.2) u
    exact offer.snd.snd.snd.snd.get (i := fun i ↦ k i.1) (idx.pull l)
  have ex (i) : ∃ v, Earliest ((J i).x (k i)) (f i) v :=
    ⟨_,(earliest_iff (w i) (L i) (k i) _).mpr rfl⟩
  have chosen := sz.selectIndex (R := fun i ↦ Earliest ((J i).x (k i)) (f i)) ex
    fun _ l j ↦ isEarliest (base.pull l) (arr.pull l) j
  exact chosen.congr fun i ↦ by rw [(earliest_iff (w i) (L i) (k i) _).mp (pick_spec (ex i))]

end Search

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Board search by chain pricing and path retrieval -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP TrimodularIP.Margin Certificates

namespace Search

variable {G : Type} [AddCommGroup G] {g : ℕ} {Ω : Type} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {m : Ω → ℕ}
  {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word}

omit [AddCommGroup G] in
theorem readWord {L : ∀ i, List (Fin (m i))}
    (data : SP F (fun i ↦ (J i).input e))
    (key : SP F (fun i ↦ (J i).keys (d i)))
    (offers : SP F (fun i ↦ .vec (m i) fun j ↦ (w i j).data e))
    (path : SP F (fun i ↦ .vec (L i).length fun j ↦ .idx ((L i).get j).val)) :
    SP F (fun i ↦ (J i).keys ((J i).overlay (d i) (retrieve (w i) (L i)))) := by
  refine key.len.vec fun _ l k ↦ ?_
  have size := ((data.fst.snd.pull l).get (i := fun i ↦ i.2) k).len
  have base := (data.snd.fst.pull l).get (i := fun i ↦ i.2) k
  have old := (key.pull l).get (i := fun i ↦ i.2) k
  have new := readOne (L := fun i : Steps (fun i ↦ (J i).s) ↦ L i.1)
    (k := fun i ↦ i.2) size base (offers.pull l) (path.pull l) k
  exact ((old.eqFin base).ite new old).congr fun i ↦ by
    simp [overlay,apply_ite Fin.val,apply_ite Value.idx]

end Search

theorem boardSearch : BoardSearch := by
  intro solve G _ g e Ω src J m w d hs hj hd start stop offers ranked
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have bids := bitData_iff.mp offers
  have endpoints := (bitData_iff.mp start).pair (bitData_iff.mp stop)
  have chain := Binary.map seed (endpoints.pair bids) fun _ h ↦
    Search.chainInput h.fst.fst h.fst.snd h.snd
  obtain ⟨yes,L,p,ok⟩ := solve (D := fun i ↦ board (w i) (d i)) hs chain.finish ranked
  refine ⟨yes,L,bitData_iff.mpr ?_,ok⟩
  have path := bitData_iff.mp p
  have words := Binary.map seed (((bitData_iff.mp hj).pair (bitData_iff.mp hd)).pair
    (bids.pair path.snd)) fun _ h ↦
      Search.readWord (L := L) h.fst.fst h.fst.snd h.snd.fst h.snd.snd
  exact path.fst.pair words

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # The signed path certificate and optimal coverage -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

def setAside (J : Instance G) (F : Finset (Fin J.s)) (y : J.Word) : J.Word :=
  fun i ↦ if i ∈ F then y i else J.x i

def BoardSound : Prop :=
  ∀ {G E : Type} [AddCommGroup G] {J : Instance G} {R : J.Roots E}
    {H : AddSubgroup G} {A : Atlas J.n G} {d : J.Word}
    {r m B D N : ℕ} {w : Fin m → J.Offer} {τ b : ℚ},
    J.Ready r → Complete w d R A H τ b D N B →
    let Q := board w d
    Q.Ranked ∧ ∀ L, Q.Path Q.first L Q.last →
      J.feasible (J.overlay d (retrieve w L)) ∧
      cost J.T (J.overlay d (retrieve w L)) = cost J.T d + (L.map Q.price).sum

def BoardCovers : Prop :=
  ∀ {G E : Type} [AddCommGroup G] [Fintype G] {J : Instance G} {R : J.Roots E}
    {H : AddSubgroup G} {A : Atlas J.n G} {y : J.Word}
    {r m P M B D N : ℕ} {w : Fin m → J.Offer} {τ b : ℚ}
    {Ls : List (SimpleCycle R.graph)} {W : List (Walk R.graph)}
    {F : Finset (Fin J.s)},
    J.Ready r → Trace R y Ls → A.Good R H b P M B →
    Complete w (J.setAside F y) R A H τ b D N B →
    W.length ≤ M → ((W.flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum ≤ M →
    (∀ e ∈ Ls.flatMap (fun c ↦ c.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs) →
    (∀ i ∉ F, y i ≠ J.x i →
      i ∉ J.rare H τ ∧ J.move i (y i) ≠ 0 ∧
      (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
      (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧
      (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
      ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → ∀ s, A.y (v,s) < 1/16) →
    let Q := board w (J.setAside F y)
    ∃ L, Q.Path Q.first L Q.last ∧
      cost J.T (J.setAside F y) + (L.map Q.price).sum ≤ cost J.T y

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Pricing any complete list of offers by a ranked path search -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

namespace Journey

theorem follow (search : BoardSearch) (sound : BoardSound) (chain : ChainPrice)
    {m : Ω → ℕ} {w : ∀ i, Fin (m i) → (K i).Offer} {d : ∀ i, (K i).Word}
    {I : Ω → Type} {R : ∀ i, (K i).Roots (I i)} {A : ∀ i, Atlas (K i).n G}
    {H : AddSubgroup G} {τ b : Ω → ℚ} {D N B : ℕ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (base : Binary src (fun i ↦ (K i).keys (d i)))
    (start : BitData src (fun i ↦ (K i).nodeData e (K i).startNode))
    (stop : BitData src (fun i ↦ (K i).nodeData e ((K i).stopNode (d i))))
    (offers : BitData src (fun i ↦ .vec (m i) fun j ↦ (w i j).data e))
    (ok : ∀ i, (K i).Ready r)
    (all : ∀ i, Complete (w i) (d i) (R i) (A i) H (τ i) (b i) D N B) :
    ∃ u : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (u i).data) ∧
      ∀ i, let Q := board (w i) (d i)
        ((u i).yes → (K i).feasible (u i).x) ∧
          ∀ W, Q.Path Q.first W Q.last →
            (u i).yes ∧ cost (K i).T (u i).x ≤ cost (K i).T (d i) + (W.map Q.price).sum := by
  have paths := fun i ↦ sound (ok i) (all i)
  obtain ⟨yes,L,out,res⟩ := search chain e (J := K) (w := w) (d := d)
    seed.finish data.finish base.finish start stop offers (fun i ↦ (paths i).1)
  refine ⟨fun i ↦ ⟨yes i,(K i).overlay (d i) (retrieve (w i) (L i))⟩,
    bitData_iff.mp out,fun i ↦ ⟨fun h ↦ ((paths i).2 _ ((res i).1 h)).1,?_⟩⟩
  intro W hw
  obtain ⟨hy,le⟩ := (res i).2 W hw
  exact ⟨hy,(((paths i).2 _ ((res i).1 hy)).2).le.trans (add_le_add_right le _)⟩

omit [AddCommGroup G] in
theorem sparse {y : J.Word} (F : Finset (Fin J.s)) :
    (univ.filter fun j ↦ J.setAside F y j ≠ J.x j).card ≤ F.card := by
  apply card_le_card
  intro j hj
  by_contra h
  exact (mem_filter.mp hj).2 (by simp [setAside,h])

theorem ratio {t : Ω → ℚ} {U : ℕ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (numerator : Binary src (fun i ↦ .rat (t i))) (pos : 0 < U) :
    Binary src (fun i ↦ .rat (t i / U)) :=
  Binary.map seed numerator fun F a ↦ a.divQ (Run.const F U).castQ
    fun _ ↦ by exact_mod_cast pos.ne'

end Journey

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Enumerating the exceptional tables and combining the path answers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

theorem fromBoard :
    open Matrix in
    open GainGraphs in
    BoardPrice → BoardSearch → BoardSound → BoardCovers → TraceBounds → OptimalTrace →
    Piece → Sparse → RestrictPrice → ChainPrice → OrderPrice := by
  intro build search sound covers bounds traces piece sparse restrict chain r G _ _ g e P C U c u
  obtain ⟨D,choose⟩ := bounds G
  obtain ⟨N,n,prices⟩ := build piece sparse restrict r e D
  obtain ⟨M,L,extract⟩ := choose P C U N c u n
  refine ⟨M,?_⟩
  intro B H proper smaller Ω src J t I R A hs hd ht ha ok pos full good
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hd
  let τ := fun i ↦ (t i : ℚ) / U
  let b := fun i ↦ τ i / C
  have τcode : Binary src (fun i ↦ .rat (τ i)) :=
    Journey.ratio seed (bitData_iff.mp ht) u
  have bcode := Journey.ratio seed τcode c
  have tp (i) : 0 < τ i := div_pos (by exact_mod_cast pos i) (by positivity)
  have bp (i) : 0 < b i := div_pos (tp i) (by positivity)
  have le (i) : b i ≤ τ i := div_le_self (tp i).le (by exact_mod_cast c)
  obtain ⟨s,guess,list,rich⟩ := sparse L e (J := J) hs hd
  have arr := bitData_iff.mp list
  have size := Binary.map seed arr fun _ h ↦ h.len
  let arg := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have aa := arg.fst.seq ((bitData_iff.mp ha).pull Sigma.fst)
  have tt := arg.fst.seq (τcode.pull Sigma.fst)
  have bb := arg.fst.seq (bcode.pull Sigma.fst)
  have gg := arg.fst.seq (arr.pull Sigma.fst)
  let d := fun i : Steps s ↦ guess i.1 i.2
  have base : Binary (fun i : Steps s ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ (J i.1).keys (d i)) :=
    Binary.map ss (gg.pair arg.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨m,w,start,stop,offers,all⟩ := prices H proper smaller P M B
    (J := fun i : Steps s ↦ J i.1) (E := fun i ↦ I i.1) (R := fun i ↦ R i.1)
    (A := fun i ↦ A i.1) (τ := fun i ↦ τ i.1) (b := fun i ↦ b i.1) (d := d)
    ss.finish dd.finish aa.finish tt.finish bb.finish base.finish
    (fun i ↦ ok i.1) (fun i ↦ full i.1) (fun i ↦ bp i.1) (fun i ↦ le i.1) (fun i ↦ good i.1)
  obtain ⟨v,code,solved⟩ := Journey.follow search sound chain
    (K := fun i : Steps s ↦ J i.1) (w := w) (d := d) ss dd base start stop offers
    (fun i ↦ ok i.1) all
  obtain ⟨out,hout,best⟩ := Partition.best (K := J) (B := fun i j ↦ v ⟨i,j⟩)
    seed data (Binary.tab size code)
  refine ⟨fun i ↦ (out i).yes,fun i ↦ (out i).x,bitData_iff.mpr hout,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (best i).1 yes
    change (J i).feasible (out i).x
    rw [hj] at yes ⊢
    exact (solved ⟨i,j⟩).1 yes
  intro z opt big lo hi rare
  obtain ⟨y,Ls,tr⟩ := traces (R i) (full i) (ok i) z opt
  have eq : cost (J i).T y = cost (J i).T z :=
    le_antisymm (tr.best.2 z opt.1) (opt.2 y tr.best.1)
  have same : (J i).excess y = (J i).excess z := by rw [excess,excess,eq]
  rw [← same] at big lo hi
  obtain ⟨W,F,num,total,include',small,light⟩ :=
    extract (ok i) tr (pos i) big lo hi (good i) rare
  obtain ⟨j,hj⟩ := rich i ((J i).setAside F y) ((Journey.sparse F).trans small)
  let a : Steps s := ⟨i,j⟩
  have aside : d a = (J i).setAside F y := hj
  have cert := all a
  rw [aside] at cert
  obtain ⟨path,hpath,bound⟩ :=
    covers (ok i) tr (good i) cert num total include' light
  have win := (solved a).2
  rw [aside] at win
  obtain ⟨yes,low⟩ := win path hpath
  obtain ⟨tag,min⟩ := (best i).2 j yes
  exact ⟨tag,min.trans (low.trans (bound.trans eq.le))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

open GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Partition

variable {X Y : J.Level} {i : Fin J.s} {j : Fin (J.T i).size}
  {k : Fin 3} {v : Fin J.n} {a : Bool} {z : J.Word}

theorem moved (h : Valid J.A J.T r) (eq : J.A i k = some (v,a))
    (ne : (J.T i).q j k ≠ (J.T i).q (J.x i) k) : J.contrib i j v ≠ 0 := by
  rw [contrib,emit,Finset.sum_apply,sum_eq_single k]
  · have m : J.move i j k ≠ 0 := sub_ne_zero.mpr ne
    rw [eq]
    cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act,m]
  · intro l _ diff
    cases hl : J.A i l with
    | none => simp [Terminals.pin]
    | some w =>
      have out : v ≠ w.1 := by
        intro hv
        obtain ⟨u,b⟩ := w
        change v = u at hv
        subst u
        exact diff (h.separate i l k v b a hl eq)
      simp [Terminals.pin,Gain.Reading.unit,out]
  simp

theorem many (ok : Valid J.A J.T r)
    (h : J.contrib i (z i) v ≠ 0) {S : Finset (Fin J.n)}
    (no : ∀ u ∉ S, J.contrib i (z i) u = 0) : 2 ≤ (slots (J.A i) S).card := by
  have ne : (J.T i).q (z i) ≠ (J.T i).q (J.x i) :=
    fun eq ↦ h (by simp [contrib,move,eq,emit_zero])
  apply (little _ _ ((J.T i).valid _) ((J.T i).valid _) ne).trans
  apply card_le_card
  apply confined (z := z) ok
  rintro ⟨k,u,a,eq,hu,ne⟩
  exact moved ok eq ne (no _ (mem_compl.mp hu))

theorem paid_iff (ok : Valid J.A J.T r)
    (no : ¬ J.straddles X i (z i)) (nz : J.contrib i (z i) v ≠ 0) :
    J.paid X i ↔ v ∈ past X := by
  constructor
  · intro many'
    by_contra out
    apply (few (J.A i) (past X) many').not_ge
    apply many ok nz
    intro u hu
    by_contra bad
    exact no ⟨⟨u,not_not.mp (mt mem_compl.mpr hu),bad⟩,⟨v,out,nz⟩⟩
  intro inside
  apply many ok nz (S := past X)
  intro u hu
  by_contra bad
  exact no ⟨⟨v,inside,nz⟩,⟨u,hu,bad⟩⟩

def delta (J : Instance G) (X : J.Level) (p : J.Word) (v : Fin J.n) :=
  ∑ i, ((if J.paid X i then J.contrib i (p i) v else 0) -
    (if v ∈ past X then J.contrib i (p i) v else 0))

theorem delta_front (ok : Valid J.A J.T r) (X : J.Level) (p : J.Word) (v : Fin J.n) :
    delta J X (J.front X p) v = delta J X p v := by
  refine sum_congr rfl fun i _ ↦ ?_
  unfold front
  by_cases no : J.straddles X i (p i)
  · rw [ite_eq_left no]
  rw [ite_eq_right no]
  by_cases zero : J.contrib i (p i) v = 0
  · simp [zero]
  simp [paid_iff (z := p) ok no zero]

omit [AddCommGroup G] in
theorem pending_of (le : Y ⊆ X) {v : Fin J.n} (h : pending Y v) : pending X v :=
  fun a ↦ le (h a)

omit [AddCommGroup G] in
theorem paid_of (le : Y ⊆ X) (h : J.paid X i) : J.paid Y i := by
  apply le_trans h
  apply card_le_card
  intro k hk
  obtain ⟨hk,u,hu,ne⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk,u,mem_filter.mpr ⟨mem_univ _,fun h ↦
    (mem_filter.mp hu).2 (pending_of (J := J) le h)⟩,ne⟩

end Sound

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

variable {X Y : J.Level}

theorem token_effect (ok : Valid J.A J.T r) (le : Y ⊆ X) (p : J.Word) (v : Fin J.n) :
    J.effect (J.token X Y p) v = (if newAt (J := J) X Y v then J.effect p v else 0) +
      delta J Y (J.front Y p) v - delta J X (J.front X p) v := by
  rw [delta_front ok,delta_front ok]
  simp only [effect,Finset.sum_apply,delta]
  have sum (c : Prop) [Decidable c] :
      (if c then ∑ i, J.contrib i (p i) v else 0) =
        ∑ i, if c then J.contrib i (p i) v else 0 := by by_cases h : c <;> simp [h]
  rw [sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hp : J.paid X i → J.paid Y i := paid_of le
  have hv : pending Y v → pending X v := pending_of (J := J) le
  simp only [token,payNow,newAt,past,mem_filter,mem_univ,true_and]
  by_cases a : J.paid X i <;> by_cases b : J.paid Y i <;>
    by_cases c : pending X v <;> by_cases d : pending Y v <;>
    first | exact absurd (hp a) b | exact absurd (hv d) c | simp [a,b,c,d]

end Sound

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

def remain (J : Instance G) (d : J.Word) (q : J.Node) (v : Fin J.n) :=
  -(if pending q.1 v then J.effect d v else 0) - delta J q.1 q.2.1 v

variable {d : J.Word} {t : J.Trial} {z : J.Word} {τ : ℚ} {H : AddSubgroup G}

structure Step (d : J.Word) (q u : J.Node) (x : J.Word) : Prop where
  shrinks : u.1 ⊂ q.1
  support : ∀ i, x i ≠ J.x i → d i = J.x i ∧ J.payNow q.1 u.1 i
  key : ∀ v, J.effect x v = remain J d q v - remain J d u v
  gain : J.net x = u.2.2 - q.2.2

theorem step (ok : Valid J.A J.T r) (le : t.Y ⊂ t.X)
    (sep : J.separate d t.p) (fits : t.Fits d z)
    (live : ∀ i, z i ≠ J.x i → i ∈ t.live d H τ) :
    Step d t.src t.dst (t.label z) := by
  have dis : J.separate (J.token t.X t.Y t.p) z := by
    apply separate.symm
    intro i h
    have hbase := (mem_filter.mp (live i h)).2.2.2.1
    simp [token,hbase]
  refine ⟨le,?_,?_,?_⟩
  · intro i h
    change d i = J.x i ∧ J.payNow t.X t.Y i
    by_cases ne : z i ≠ J.x i
    · obtain ⟨_,hd,_,pay⟩ := (mem_filter.mp (live i ne)).2
      exact ⟨hd,pay⟩
    have eq := not_not.mp ne
    have pay : J.payNow t.X t.Y i := by
      by_contra not
      exact h (by simp [Trial.label,overlay,token,not,eq])
    exact ⟨sep.symm i (by intro hx;exact h (by simp [Trial.label,overlay,token,hx,eq])),pay⟩
  · intro v
    have key : J.effect z v = t.demand d v := congrFun fits.1 v
    rw [Trial.label,dis.effect,Pi.add_apply,token_effect ok le.1,key]
    change (if newAt (J := J) t.X t.Y v then J.effect t.p v else 0) + _ - _ +
      (if newAt (J := J) t.X t.Y v then -(J.effect d v + J.effect t.p v) else 0) = _
    simp only [remain,Trial.src,Trial.dst,newAt]
    by_cases h : pending t.Y v
    · simp [h,pending_of (J := J) le.1 h]
    by_cases a : pending t.X v <;> simp [h,a] <;> omega
  have gain : J.net z = t.b - t.a - J.net (J.token t.X t.Y t.p) := fits.2
  rw [Trial.label,dis.net,gain,add_sub_cancel]
  rfl

end Sound

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

variable {m : ℕ} {w : Fin m → J.Offer} {d : J.Word}

structure Suffix (d : J.Word) (q : J.Node) (x : J.Word) (c : ℤ) : Prop where
  support : ∀ i, x i ≠ J.x i → d i = J.x i ∧ ¬ J.paid q.1 i
  key : ∀ v, J.effect x v = remain J d q v
  gain : J.net x = (J.stopNode d).2.2 - q.2.2
  fee : cost J.T x = cost J.T J.x + c

theorem cons {q u : J.Node} {x y : J.Word} {c : ℤ} (h : Step d q u x)
    (t : Suffix d u y c) : Suffix d q (J.overlay x y) (cost J.T x - cost J.T J.x + c) := by
  have dis : J.separate x y := by
    intro i ne
    by_contra bad
    exact (t.support i bad).2 (h.support i ne).2.2
  constructor
  · intro i ne
    by_cases e : x i = J.x i
    · obtain ⟨hd,hp⟩ := t.support i (by simpa [overlay,e] using ne)
      exact ⟨hd,fun p ↦ hp (paid_of h.shrinks.1 p)⟩
    exact ⟨(h.support i e).1,(h.support i e).2.1⟩
  · intro v
    rw [dis.effect,Pi.add_apply,h.key,t.key,sub_add_cancel]
  · rw [dis.net,h.gain,t.gain];abel
  rw [dis.cost_eq,t.fee];omega

theorem path (step : ∀ j, (w j).yes → Step d (w j).test.src (w j).test.dst
    ((w j).test.label (w j).child)) {q} {L : List (Fin m)}
    (h : (board w d).Path q L (J.stopNode d)) :
    Suffix d q (retrieve w L) (L.map (board w d).price).sum := by
  induction L generalizing q with
  | nil =>
    rw [Chain.Path] at h
    subst q
    rw [retrieve]
    constructor
    · simp
    · intro v
      simp [effect,remain,delta,stopNode,pending]
    · simp [net]
    simp
  | cons j l ih =>
    rw [Chain.Path] at h
    obtain ⟨ok,rfl,tail⟩ := h
    rw [retrieve,List.map_cons,List.sum_cons]
    exact cons (step j ok) (ih tail)

theorem finish {x : J.Word} {c : ℤ} (t : Suffix d J.startNode x c) :
    J.feasible (J.overlay d x) ∧ cost J.T (J.overlay d x) = cost J.T d + c := by
  have dis : J.separate d x := separate.symm (fun i ne ↦ (t.support i ne).1)
  have bal : J.effect (J.overlay d x) = 0 := by
    rw [dis.effect]
    funext v
    rw [Pi.add_apply,t.key]
    simp [remain,startNode,delta,pending]
  have grp := dis.net
  rw [t.gain,net_eq] at grp
  change mark J.T (J.overlay d x) - mark J.T J.x =
    J.net d + (J.a - mark J.T J.x - J.net d - 0) at grp
  rw [sub_zero,add_sub_cancel] at grp
  rw [effect_eq] at bal
  exact ⟨⟨sub_eq_zero.mp bal,sub_left_inj.mp grp⟩,by rw [dis.cost_eq,t.fee];omega⟩

end Sound

theorem boardSound : BoardSound := by
  intro G E _ J R H A d r m B D N w τ b ready complete
  constructor
  · refine ⟨fun v ↦ Fintype.card (State (Fin J.n)) - v.1.card,fun i hi ↦ ?_⟩
    have lt := card_lt_card (complete.valid i hi).1.2.2.1
    have le := card_le_univ (w i).test.X
    change _ - (w i).test.X.card < _ - (w i).test.Y.card
    omega
  intro L path
  apply Sound.finish
  refine Sound.path (d := d) (w := w) (fun i hi ↦ ?_) path
  obtain ⟨edge,sep,fits,live⟩ := complete.valid i hi
  exact Sound.step ready.valid edge.2.2.1 sep fits live

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # An optimal trace and its records along the chain of remaining vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

structure Plan (J : Instance G) (E : Type) (m : ℕ) where
  r : ℕ
  P : ℕ
  M : ℕ
  B : ℕ
  D : ℕ
  N : ℕ
  R : J.Roots E
  H : AddSubgroup G
  A : Atlas J.n G
  τ : ℚ
  b : ℚ
  y : J.Word
  Ls : List (SimpleCycle R.graph)
  W : List (Walk R.graph)
  F : Finset (Fin J.s)
  w : Fin m → J.Offer
  ready : J.Ready r
  trace : Trace R y Ls
  good : A.Good R H b P M B
  complete : Complete w (J.setAside F y) R A H τ b D N B
  len : W.length ≤ M
  sum : ((W.flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum ≤ M
  both : ∀ e ∈ Ls.flatMap (fun c ↦ c.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs
  small : ∀ i ∉ F, y i ≠ J.x i →
    i ∉ J.rare H τ ∧ J.move i (y i) ≠ 0 ∧
    (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
    (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧
    (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
    ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → ∀ s, A.y (v,s) < 1/16

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s}

def d := J.setAside s.F s.y
def u := J.setAside s.Fᶜ s.y
def Q := board s.w s.d

def hist (X : J.Level) : J.Word := fun i ↦ if J.paid X i then s.u i else J.x i
def node (X : J.Level) : J.Node := (X,J.front X s.u,J.net (s.hist X))
def busy (X Y : J.Level) := s.R.busy s.W X ∪ s.R.busy s.W Y

def guess (X Y : J.Level) := J.setAside (s.busy X Y) s.u
def localPart (X Y : J.Level) := J.token X Y (J.setAside (s.busy X Y)ᶜ s.u)

def trial (X Y : J.Level) : J.Trial :=
  ⟨X,Y,J.net (s.hist X),J.net (s.hist Y),s.guess X Y⟩

theorem disjoint : J.separate s.d s.u := by
  intro i ne
  by_cases hi : i ∈ s.F
  · simp [u,setAside,hi]
  exact (ne (by simp [d,setAside,hi])).elim

theorem combine : J.overlay s.d s.u = s.y := by
  funext i
  by_cases h : i ∈ s.F
  · by_cases eq : s.y i = J.x i <;> simp [overlay,d,u,setAside,h,eq]
  simp [overlay,d,u,setAside,h]

theorem changed (h : s.u i ≠ J.x i) : i ∉ s.F ∧ s.u i = s.y i ∧ s.y i ≠ J.x i := by
  by_cases hi : i ∈ s.F
  · exact (h (by simp [u,setAside,hi])).elim
  have eq : s.u i = s.y i := by simp [u,setAside,hi]
  exact ⟨hi,eq,eq ▸ h⟩

theorem disjoint_guess (X Y : J.Level) : J.separate s.d (s.guess X Y) := by
  intro i ne
  simp [guess,setAside,s.disjoint i ne]

theorem few (x : Atlas.hits s.R.graph s.W X ≤ s.B) (y : Atlas.hits s.R.graph s.W Y ≤ s.B) :
    (univ.filter fun i ↦ s.guess X Y i ≠ J.x i).card ≤ 2 * s.B := by
  have sub : (univ.filter fun i ↦ s.guess X Y i ≠ J.x i) ⊆ s.busy X Y := by
    intro i hi
    by_contra out
    exact (mem_filter.mp hi).2 (by simp [guess,setAside,out])
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((s.R.busy_card _ _).trans x) ((s.R.busy_card _ _).trans y)))

end Plan

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Which tables must be kept on a frontier -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

omit [AddCommGroup G] [Fintype G] in
theorem at_slot {j : Fin (J.T i).size} (h : J.contrib i j v ≠ 0) :
    ∃ k a, J.A i k = some (v,a) ∧ J.move i j k ≠ 0 := by
  by_contra! bad
  apply h
  rw [contrib,emit,Finset.sum_apply]
  refine sum_eq_zero fun l _ ↦ ?_
  cases eq : J.A i l with
  | none => simp [Terminals.pin]
  | some z =>
    obtain ⟨w,b⟩ := z
    by_cases he : v = w
    · subst w
      simp [bad l b eq]
    simp [Terminals.pin,Gain.Reading.unit,he]

theorem one_shore (nb : i ∉ s.R.busy s.W X) : ¬ J.straddles X i (s.y i) := by
  rintro ⟨⟨v,hv,nev⟩,⟨w,hw,new⟩⟩
  obtain ⟨l,b,pv,mv⟩ := at_slot nev
  obtain ⟨j,c,pw,mw⟩ := at_slot new
  have iff := uncovered s.ready s.trace s.both nb pv pw mv mw
  exact hw (mem_filter.mpr ⟨mem_univ _,mt iff.mpr (mem_filter.mp hv).2⟩)

theorem paid_at (nb : i ∉ s.R.busy s.W X) (eq : J.A i k = some (v,a))
    (ne : J.move i (s.y i) k ≠ 0) :
    J.paid X i ↔ ¬ pending X v := by
  rw [Sound.paid_iff (z := s.y) s.ready.valid (s.one_shore nb)
    (Sound.moved s.ready.valid eq (sub_ne_zero.mp ne))]
  simp [past]

theorem frontier {Z : J.Level} (sub : s.R.busy s.W Z ⊆ s.busy X Y) :
    J.front Z (s.guess X Y) = J.front Z s.u := by
  funext i
  by_cases hi : i ∈ s.busy X Y
  · simp [front,guess,setAside,hi]
  have no : ¬ J.straddles Z i (s.u i) := by
    by_cases h : s.u i = J.x i
    · simp [h,straddles]
    rw [(s.changed h).2.1]
    exact s.one_shore fun q ↦ hi (sub q)
  unfold front
  rw [ite_eq_right no]
  simp [guess,setAside,hi]

end Plan

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Moves internal to a piece meet all restrictions of the child problem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem inside (ne : s.localPart X Y i ≠ J.x i) :
    J.payNow X Y i ∧ i ∉ s.busy X Y ∧ s.localPart X Y i = s.u i ∧ s.u i ≠ J.x i := by
  by_cases time : J.payNow X Y i
  · by_cases hi : i ∈ s.busy X Y
    · exact (ne (by simp [localPart,token,time,setAside,hi])).elim
    have eq : s.localPart X Y i = s.u i := by simp [localPart,token,time,setAside,hi]
    exact ⟨time,hi,eq,eq ▸ ne⟩
  exact (ne (by simp [localPart,token,time])).elim

theorem allowed_local {π σ U} (p : s.A.PieceData s.R s.H s.b X Y π σ U) :
    J.allowed ((s.trial X Y).live s.d s.H s.τ) U (s.localPart X Y) := by
  intro i hi
  obtain ⟨time,idle,eq,ne⟩ := s.inside hi
  obtain ⟨out,ey,ny⟩ := s.changed ne
  obtain ⟨freq,_,_,_,_,cheap⟩ := s.small i out ny
  refine ⟨mem_filter.mpr ⟨mem_univ _,freq,s.disjoint.symm i ne,?_,time⟩,?_⟩
  · simp [trial,guess,setAside,idle]
  rw [eq,ey]
  have nX : i ∉ s.R.busy s.W X := fun h ↦ idle (mem_union_left _ h)
  have nY : i ∉ s.R.busy s.W Y := fun h ↦ idle (mem_union_right _ h)
  apply covered s.ready s.trace s.both nX nY p
  intro k v a h nz
  exact ⟨not_not.mp (mt (s.paid_at nX h nz).mpr time.1),
    (s.paid_at nY h nz).mp time.2,cheap k v a h nz⟩

theorem cheap_local (X Y : J.Level) :
    J.inexpensive s.D s.N (s.b/32) (s.localPart X Y) := by
  intro i hi
  obtain ⟨_,_,eq,ne⟩ := s.inside hi
  obtain ⟨out,ey,ny⟩ := s.changed ne
  obtain ⟨_,_,bounds,price,base,_⟩ := s.small i out ny
  rw [eq,ey]
  exact ⟨bounds,price,base⟩

end Plan

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Balance and gain on two consecutive records of the optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem hist_disjoint (X Y : J.Level) :
    J.separate (s.hist X) (J.token X Y s.u) := by
  intro i h
  by_cases hx : J.paid X i
  · simp [token,payNow,hx]
  exact (h (by simp [hist,hx])).elim

theorem hist_add (le : Y ⊆ X) :
    J.overlay (s.hist X) (J.token X Y s.u) = s.hist Y := by
  funext i
  by_cases hx : J.paid X i
  · have hy := Sound.paid_of le hx
    by_cases h : s.u i = J.x i <;> simp [overlay,hist,token,payNow,hx,hy,h]
  simp [overlay,hist,token,payNow,hx]

theorem guess_disjoint (X Y : J.Level) :
    J.separate (J.token X Y (s.guess X Y)) (s.localPart X Y) := by
  apply separate.symm
  intro i h
  have idle := (s.inside h).2.1
  simp [token,guess,setAside,idle]

theorem guess_add (X Y : J.Level) :
    J.overlay (J.token X Y (s.guess X Y)) (s.localPart X Y) = J.token X Y s.u := by
  funext i
  by_cases h : J.payNow X Y i
  · by_cases hi : i ∈ s.busy X Y
    · by_cases hn : s.u i = J.x i <;> simp [overlay,token,guess,localPart,setAside,h,hi,hn]
    simp [overlay,token,guess,localPart,setAside,h,hi]
  simp [overlay,token,localPart,h]

theorem rest (s : Plan J E m) : J.effect s.d + J.effect s.u = 0 := by
  rw [← s.disjoint.effect,s.combine,effect_eq,s.trace.best.1.1,sub_self]

theorem fits (le : Y ⊆ X) : (s.trial X Y).Fits s.d (s.localPart X Y) := by
  constructor
  · funext v
    change J.effect (s.localPart X Y) v =
      if newAt (J := J) X Y v then -(J.effect s.d v + J.effect (s.guess X Y) v) else 0
    have h := congrFun (s.guess_disjoint X Y).effect v
    rw [s.guess_add,Pi.add_apply,Sound.token_effect s.ready.valid le,
      Sound.token_effect s.ready.valid le,
      s.frontier (Z := X) (subset_union_left),
      s.frontier (Z := Y) (subset_union_right)] at h
    have d := congrFun s.rest v
    rw [Pi.add_apply,Pi.zero_apply] at d
    split <;> rename_i cond <;> simp only [cond,ite_true,ite_false] at h <;> omega
  change J.net (s.localPart X Y) = J.net (s.hist Y) - J.net (s.hist X) -
    J.net (J.token X Y (s.guess X Y))
  rw [← s.hist_add le,(s.hist_disjoint X Y).net,← s.guess_add X Y,(s.guess_disjoint X Y).net]
  abel

theorem price (le : Y ⊆ X) :
    cost J.T (s.hist Y) = cost J.T (s.hist X) + cost J.T (J.token X Y (s.guess X Y)) +
      cost J.T (s.localPart X Y) - 2 * cost J.T J.x := by
  rw [← s.hist_add le,(s.hist_disjoint X Y).cost_eq,← s.guess_add X Y,
    (s.guess_disjoint X Y).cost_eq]
  omega

end Plan

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # An accepted transition at no greater incremental cost -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem choose (edge : s.A.Edge X Y) (hx : Atlas.hits s.R.graph s.W X ≤ s.B)
    (hy : Atlas.hits s.R.graph s.W Y ≤ s.B) :
    ∃ j, s.Q.ok j ∧ s.Q.src j = s.node X ∧ s.Q.dst j = s.node Y ∧
      cost J.T (s.hist X) + s.Q.price j ≤ cost J.T (s.hist Y) := by
  have le := edge.2.2.1.1
  obtain ⟨j,eq,π,σ,U,p,accept⟩ := s.complete.covers (s.trial X Y) edge
    (s.disjoint_guess X Y) (s.few hx hy)
  obtain ⟨yes,cheap⟩ := accept _ (s.fits le) (s.allowed_local p) (s.cheap_local X Y)
  have lives := (s.complete.valid j yes).2.2.2
  have sep : J.separate (J.token X Y (s.guess X Y)) (s.w j).child := by
    apply separate.symm
    intro i hi
    have base := (mem_filter.mp (lives i hi)).2.2.2.1
    rw [eq] at base
    change s.guess X Y i = J.x i at base
    simp [token,base]
  refine ⟨j,yes,?_,?_,?_⟩
  · change (s.w j).test.src = s.node X
    rw [eq]
    simp only [Trial.src,trial,node,s.frontier (X := X) (Y := Y) (Z := X) subset_union_left]
  · change (s.w j).test.dst = s.node Y
    rw [eq]
    simp only [Trial.dst,trial,node,s.frontier (X := X) (Y := Y) (Z := Y) subset_union_right]
  change cost J.T (s.hist X) + (cost J.T ((s.w j).test.label (s.w j).child) -
    cost J.T J.x) ≤ cost J.T (s.hist Y)
  rw [eq,Trial.label]
  simp only [trial]
  rw [sep.cost_eq,s.price le]
  omega

end Plan

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # The two extreme frontiers and their accumulated marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem initial : s.hist univ = J.x := by
  funext i
  simp [hist,paid,past,pending]

theorem final_hist : s.hist ∅ = s.u := by
  funext i
  by_cases ne : s.u i = J.x i
  · simp [hist,ne]
  obtain ⟨out,eq,hy⟩ := s.changed ne
  have nz := (s.small i out hy).2.1
  have diff : (J.T i).q (s.y i) ≠ (J.T i).q (J.x i) := sub_ne_zero.mp nz
  have many := Partition.little _ _ ((J.T i).valid _) ((J.T i).valid _) diff
  have yes : J.paid ∅ i := by
    apply many.trans
    apply card_le_card
    apply Partition.confined (S := past (∅ : J.Level)) (z := s.y) s.ready.valid
    rintro ⟨k,v,a,_,hv,_⟩
    simp [past,pending] at hv
  simp [hist,yes]

theorem first : s.node univ = s.Q.first := by
  have base : J.front univ s.u = J.x := by
    funext i
    simp [front,straddles,past,pending]
  change s.node univ = J.startNode
  rw [node,base,s.initial,net_eq,sub_self]
  rfl

theorem last : s.node ∅ = s.Q.last := by
  have base : J.front ∅ s.u = J.x := by
    funext i
    simp [front,straddles,past,pending]
  have h := s.disjoint.net
  rw [s.combine,net_eq,s.trace.best.1.2] at h
  change s.node ∅ = J.stopNode s.d
  rw [node,base,s.final_hist]
  change ((∅ : J.Level),J.x,J.net s.u) = (∅,J.x,J.a - mark J.T J.x - J.net s.d)
  rw [h,add_sub_cancel_left]

end Plan

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # A path that covers an optimum, including the empty order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem follow (path : Relation.ReflTransGen
    (fun U V ↦ s.A.Edge U V ∧ Atlas.hits s.R.graph s.W U ≤ s.B) X ∅) :
    Atlas.hits s.R.graph s.W X ≤ s.B ∧
    ∃ L, s.Q.Path (s.node X) L s.Q.last ∧
      cost J.T (s.hist X) + (L.map s.Q.price).sum ≤ cost J.T (s.hist ∅) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨?_,[],s.last,by simp⟩
    simp [Atlas.hits,Atlas.crosses]
  | @head U V step _ ih =>
    obtain ⟨hy,L,p,le⟩ := ih
    obtain ⟨j,yes,src,dst,price⟩ := s.choose step.1 step.2 hy
    refine ⟨step.2,j :: L,⟨yes,src,dst.symm ▸ p⟩,?_⟩
    rw [List.map_cons,List.sum_cons]
    omega

theorem result : ∃ L, s.Q.Path s.Q.first L s.Q.last ∧
    cost J.T s.d + (L.map s.Q.price).sum ≤ cost J.T s.y := by
  obtain ⟨_,L,p,le⟩ := s.follow (s.good.covers.2.2 s.W s.len s.sum)
  rw [s.first] at p
  rw [s.initial,s.final_hist] at le
  have exactCost := s.disjoint.cost_eq
  rw [s.combine] at exactCost
  exact ⟨L,p,by omega⟩

end Plan

theorem boardCovers : BoardCovers := by
  intro G E _ _ J R H A y r m P M B D N w τ b Ls W F ready trace good complete len sum both small
  let s : Plan J E m := ⟨r,P,M,B,D,N,R,H,A,τ,b,y,Ls,W,F,w,
    ready,trace,good,complete,len,sum,both,small⟩
  exact s.result

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Finding a signed trail by following an outstanding deficit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

theorem direction (d : Dart V) (x : State V) (h : 0 < sgn x.2 * d.val x.1) :
    d.tail = x ∨ mate d.head = x := by
  obtain ⟨⟨u,a⟩,⟨v,b⟩,ne⟩ := d
  obtain ⟨w,c⟩ := x
  by_cases l : w = u <;> by_cases r : w = v <;> cases c <;> cases a <;> cases b <;>
    simp [Dart.val,atom,sgn,l,r,mate] at h ⊢ <;> grind

theorem leave (f : I → Dart V) (γ : I → G) (x y : State V)
    (ne : x ≠ y) (eq : (∑ i ∈ S, Values f i) = atom x - atom y) :
    ∃ e : I × Bool, e.1 ∈ S ∧ (gainLift f γ).tail e = x := by
  have pos : 0 < ∑ i ∈ S, sgn x.2 * Values f i x.1 := by
    rw [← mul_sum,← Finset.sum_apply,eq]
    obtain ⟨u,a⟩ := x
    obtain ⟨v,b⟩ := y
    by_cases e : u = v <;> cases a <;> cases b <;> simp [atom,sgn,e] at ne ⊢
  obtain ⟨i,hi,h⟩ : ∃ i ∈ S, 0 < sgn x.2 * Values f i x.1 := by
    by_contra! hn
    exact pos.not_ge (sum_nonpos hn)
  rcases direction (f i) x h with t|t
  · exact ⟨(i,true),hi,t⟩
  exact ⟨(i,false),hi,t⟩

theorem route (f : I → Dart V) (γ : I → G) (S : Finset I) (x y : State V)
    (eq : (∑ i ∈ S, Values f i) = atom x - atom y) :
    ∃ L, Follows (gainLift f γ) x L y ∧ (L.map Prod.fst).Nodup ∧
      ∀ e ∈ L, e.1 ∈ S := by
  by_cases h : x = y
  · exact ⟨[],h,by simp,by simp⟩
  obtain ⟨e,a,b⟩ := leave f γ x y h eq
  subst x
  have rest : ∑ i ∈ S.erase e.1, Values f i = atom ((gainLift f γ).head e) - atom y := by
    rw [← add_sum_erase _ _ a,show Values f e.1 = _ from (Equality.reading f γ e).value] at eq
    rw [eq_sub_of_add_eq' eq]
    abel
  obtain ⟨L,w,nd,sub⟩ := route f γ _ _ y rest
  refine ⟨e::L,⟨rfl,w⟩,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
  · intro bad
    obtain ⟨j,hj,he⟩ := List.mem_map.mp bad
    exact (mem_erase.mp (sub j hj)).1 he
  intro j hj
  rcases List.mem_cons.mp hj with rfl|m
  · exact a
  exact (mem_erase.mp (sub j m)).2
termination_by S.card
decreasing_by exact card_erase_lt_of_mem a

end GroupOptimization.DeltaModularIP.Shared.Flow.Trail

end

/-! # Extracting a simple cycle without repeating a physical edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph
open private Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

theorem subcycle {D : GainMultidigraph V I G} {u : V} (L : List I)
    (w : Follows D u L u) (ne : L ≠ []) :
    ∃ C : SimpleCycle D, C.arcs.Sublist L := by
  by_cases nd : (L.map D.tail).Nodup
  · exact ⟨⟨⟨_,_,_,w⟩,rfl,ne,nd⟩,List.Sublist.refl _⟩
  obtain ⟨p,e,m,j,s,rfl,h⟩ := GainGraphs.duplicate_tails L nd
  obtain ⟨v,_,a,b⟩ := (follows_append _ _).mp w
  obtain ⟨z,c,d⟩ := (follows_append _ _).mp b
  have e' : D.tail j = z ∧ Follows D (D.head j) s u := d
  have eq : v = z := a.symm.trans (h.trans e'.1)
  subst z
  obtain ⟨C,sub⟩ := subcycle (D := D) (u := v) (e::m) ⟨a,c⟩ (by simp)
  refine ⟨C,sub.trans ?_⟩
  exact (List.Sublist.cons_cons _ (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
termination_by L.length
decreasing_by subst_vars; simp; omega

theorem simplePart :
    ∀ {V I G : Type} (f : I → Dart V) (γ : I → G) (S : Finset I),
      S.Nonempty → (∑ i ∈ S, Values f i) = 0 →
      ∃ C : SimpleCycle (gainLift f γ), (C.arcs.map Prod.fst).Nodup ∧
        (C.arcs.map Prod.fst).toFinset ⊆ S ∧
        ∑ i ∈ (C.arcs.map Prod.fst).toFinset, Values f i = 0 := by
  intro V I G f γ S h eq
  obtain ⟨e,a⟩ := h
  have rest : ∑ i ∈ S.erase e, Values f i = atom (f e).head - atom (f e).tail := by
    rw [← add_sum_erase _ _ a] at eq
    rw [eq_neg_of_add_eq_zero_right eq,Values,Dart.val,neg_sub]
  obtain ⟨L,w,nd,sub⟩ := route f γ _ _ _ rest
  have W : Follows (gainLift f γ) (f e).tail ((e,true)::L) (f e).tail := ⟨rfl,w⟩
  obtain ⟨C,hs⟩ := subcycle _ W (by simp)
  have hnd : (C.arcs.map Prod.fst).Nodup := by
    apply List.Nodup.sublist (hs.map Prod.fst)
    refine List.nodup_cons.mpr ⟨?_,nd⟩
    intro bad
    obtain ⟨i,hi,h⟩ := List.mem_map.mp bad
    exact (mem_erase.mp (sub i hi)).1 h
  refine ⟨C,hnd,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rcases List.mem_cons.mp (hs.subset hj) with rfl|z
    · exact a
    exact (mem_erase.mp (sub j z)).2
  rw [List.sum_toFinset _ hnd,Equality.telescope C.follows,C.closed,sub_self]

end GroupOptimization.DeltaModularIP.Shared.Flow.Trail

end
