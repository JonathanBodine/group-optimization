import GroupOptimization.DeltaModularIP.Shared.Flow.Repair
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ProximityForSignedFlowsWithTables
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Potentials.PotentialsWithTablesStrong
import TrimodularIP.RecoveryCode.CramerCode

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open potentialsWithTables_aux_data

namespace balancesWithTables_aux_data

open SignedCycles Finset

variable [AddCommGroup G]

private abbrev balancesWithTables_aux_selection (C : Fin t → TraceTable G) :=
  (j : Fin t) → Fin (C j).size

/-- Add one isolated vertex for the unplaced coordinates, which have
identically zero value. There are no native signed pairs. -/
private def balancesWithTables_aux_problem (y : Fin t → Placement n) (C : Fin t → TraceTable G)
    (b : Fin n → ℤ) : FlowTables G (n+1) 0 t where
  H := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  upper := Fin.elim0
  lower := Fin.elim0
  c := Fin.elim0
  γ := Fin.elim0
  C := C
  place j i := match y j i with
    | none => 0
    | some (v,_) => v.succ
  sign j i := match y j i with
    | none => 1
    | some (_,ε) => ε
  b := Fin.cons 0 b

omit [AddCommGroup G] in
private theorem balancesWithTables_aux_iff (y : Fin t → Placement n) (C : Fin t → TraceTable G)
    (b : Fin n → ℤ) (place : ∀ j, Placed (y j) (C j))
    (Z : (balancesWithTables_aux_problem y C b).Choice) :
    (balancesWithTables_aux_problem y C b).Feasible Z ↔
      balance y (fun j ↦ ((C j).entry (Z.entry j)).q) = b := by
  let P := balancesWithTables_aux_problem y C b
  have nil : P.H.incidence *ᵥ Z.x = 0 := by ext; simp [mulVec,dotProduct]
  let x := fun j ↦ ((C j).entry (Z.entry j)).q
  let B := ∑ j, ∑ i, x j i • signedUnit (P.place j i) (P.sign j i)
  have first : B 0 = 0 := by
    simp only [B,Finset.sum_apply]
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun i _ ↦ ?_
    cases e : y j i with
    | none => simp [x,(place j).2 i e (Z.entry j)]
    | some z => simp [P,balancesWithTables_aux_problem,e,signedUnit,Ne.symm (Fin.succ_ne_zero z.1)]
  have rest (v : Fin n) : B v.succ = balance y x v := by
    simp only [B,balance,Finset.sum_apply]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    cases e : y j i <;> simp [P,balancesWithTables_aux_problem,e,signedUnit]
  change P.lower ≤ Z.x ∧ Z.x ≤ P.upper ∧ P.H.incidence *ᵥ Z.x + B = P.b ↔ balance y x = b
  rw [nil,zero_add]
  constructor
  · rintro ⟨_,_,eq⟩
    ext v
    rw [← rest,eq]
    simp [P,balancesWithTables_aux_problem]
  intro eq
  refine ⟨fun e ↦ Fin.elim0 e,fun e ↦ Fin.elim0 e,?_⟩
  ext v
  cases v using Fin.cases with
  | zero => exact first
  | succ v => rw [rest,eq]; simp [P,balancesWithTables_aux_problem]

private def balancesWithTables_aux_centered (y : Fin t → Placement n) (C : Fin t → TraceTable G)
    (b : Fin n → ℤ) (r : G) (g : ℕ) (out : Value) : Prop :=
  let feasible := fun i : balancesWithTables_aux_selection C ↦
    balance y (fun j ↦ ((C j).entry (i j)).q) = b
  let total := fun i : balancesWithTables_aux_selection C ↦ ∑ j, ((C j).entry (i j)).h
  let cost := fun i : balancesWithTables_aux_selection C ↦ ∑ j, ((C j).entry (i j)).c
  (out = .pair (.bit false) (.bit false) ∧ (∀ i, ¬feasible i)) ∨
  ∃ u, feasible u ∧ (∀ i, feasible i → cost u ≤ cost i) ∧
    let near := fun i : balancesWithTables_aux_selection C ↦ feasible i ∧ total i = r ∧
      ∀ j k, (((C j).entry (i j)).q k - ((C j).entry (u j)).q k).natAbs ≤ 2 * (g - 1)
    (out = .pair (.bit false) (.bit false) ∧ (∀ i, ¬near i)) ∨
      ∃ i, out = .pair (.bit true) (choices i) ∧ near i ∧ ∀ k, near k → cost i ≤ cost k

private theorem balancesWithTables_aux_restore [Fintype G] (y : Fin t → Placement n)
    (C : Fin t → TraceTable G) (b : Fin n → ℤ) (r : G) (out : Value)
    (hg : Fintype.card G ≤ g)
    (tables : ∀ j, IntegralCosts (C j) ∧ (C j).Exchange ∧ Placed (y j) (C j))
    (result : balancesWithTables_aux_centered y C b r g out) :
    BalanceReply y C b r out := by
  let P := balancesWithTables_aux_problem y C b
  let choice (i : balancesWithTables_aux_selection C) : P.Choice := ⟨Fin.elim0,i⟩
  let feasible := fun i : balancesWithTables_aux_selection C ↦
    balance y (fun j ↦ ((C j).entry (i j)).q) = b
  let total := fun i : balancesWithTables_aux_selection C ↦ ∑ j, ((C j).entry (i j)).h
  let cost := fun i : balancesWithTables_aux_selection C ↦ ∑ j, ((C j).entry (i j)).c
  have feas (Z : P.Choice) : P.Feasible Z ↔ feasible Z.entry :=
    balancesWithTables_aux_iff y C b (fun j ↦ (tables j).2.2) Z
  have lab (Z : P.Choice) : P.total Z = total Z.entry := by
    simp [FlowTables.total,IP.evaluate,total,FlowTables.chosen,P,balancesWithTables_aux_problem]
  have val (Z : P.Choice) : P.cost Z = cost Z.entry := by
    simp [FlowTables.cost,IP.evaluate,cost,FlowTables.chosen,P,balancesWithTables_aux_problem]
  rcases result with ⟨eq,no⟩|⟨u,hu,best,res⟩
  · exact Or.inl ⟨eq,fun ⟨i,hi⟩ ↦ no i hi.1⟩
  let near := fun i : balancesWithTables_aux_selection C ↦ feasible i ∧ total i = r ∧
    ∀ j k, (((C j).entry (i j)).q k - ((C j).entry (u j)).q k).natAbs ≤ 2 * (g - 1)
  have close (i) (hi : feasible i) (hr : total i = r) : ∃ z, near z ∧ cost z ≤ cost i := by
    have att : P.Feasible (choice i) := (feas _).mpr hi
    have target : P.total (choice i) = r := (lab _).trans hr
    have opt : ∀ Z, P.Feasible Z → P.cost (choice u) ≤ P.cost Z := by
      intro Z hz
      rw [val,val]
      exact best _ ((feas Z).mp hz)
    obtain ⟨Z,hz,he,le,_,bound,_⟩ := proximityForSignedFlowsWithTables P (fun e ↦ Fin.elim0 e)
      (fun j ↦ (tables j).2.1) (choice u) ((feas _).mpr hu) opt
      r ⟨choice i,att,target⟩
    refine ⟨Z.entry,⟨(feas _).mp hz,(lab Z).symm.trans he,fun j k ↦
      (bound.2 j k).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hg _))⟩,?_⟩
    exact (val Z).symm.trans_le ((le _ att target).trans_eq (val _))
  rcases res with ⟨eq,no⟩|⟨u',eq,good,le⟩
  · refine Or.inl ⟨eq,?_⟩
    rintro ⟨i,hi,hr⟩
    obtain ⟨z,hz,_⟩ := close i hi hr
    exact no z hz
  refine Or.inr ⟨u',eq,⟨good.1,good.2.1⟩,?_⟩
  rintro i ⟨hi,hr⟩
  obtain ⟨z,hz,cheap⟩ := close i hi hr
  exact (le z hz).trans cheap

/-!
### Price comparisons for the recursion of Appendix Q.3

Definition 12.1 permits rational step costs. The pricing recursion takes integral
step costs and its running time depends on the bit lengths of its inputs. We
compress all entry prices together, preserving the comparisons of selections
and the feasibility of the exchange inequalities. For each exchange, a common
price per step type suffices by averaging. Elimination of these prices uses at
most 27 times the group order many variables. A single positive factor then
clears all step prices, without changing the minimizers.
-/

section Compression

/-- One elimination step for the auxiliary costs in Definition 12.1.
The common multiple clears only coefficients of bounded size. -/
private theorem balancesWithTables_aux_between {J : Type} [Finite J] (c d : J → ℤ)
    (F : ℤ) (pos : 0 < F) (div : ∀ j, d j ≠ 0 → d j ∣ F)
    (zero : ∀ j, d j = 0 → 0 ≤ c j)
    (pair : ∀ i j, 0 < d i → d j < 0 → d j * c i ≤ d i * c j) :
    ∃ z : ℤ, ∀ j, 0 ≤ F * c j + d j * z := by
  have cuts (j : J) : ∃ b : ℤ, d j ≠ 0 → d j * b = -(F * c j) := by
    by_cases h : d j = 0
    · exact ⟨0,fun ne ↦ (ne h).elim⟩
    obtain ⟨k,e⟩ := div j h
    exact ⟨-(k*c j),fun _ ↦ by rw [e]; ring⟩
  choose b hb using cuts
  have order (i j) (hi : 0 < d i) (hj : d j < 0) : b i ≤ b j := by
    apply le_of_mul_le_mul_left _ hi
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hj)
    have eqi := hb i hi.ne'
    have eqj := hb j hj.ne
    calc
      _ = F * (d j * c i) := by rw [eqi]; ring
      _ ≤ F * (d i * c j) := mul_le_mul_of_nonneg_left (pair i j hi hj) pos.le
      _ = _ := by rw [neg_mul,mul_left_comm (d j),eqj]; ring
  let _ := Fintype.ofFinite J
  let L := univ.filter fun i ↦ 0 < d i
  let H := univ.filter fun i ↦ d i < 0
  have cut : ∃ z : ℤ, (∀ i, 0 < d i → b i ≤ z) ∧ ∀ i, d i < 0 → z ≤ b i := by
    by_cases hl : L.Nonempty
    · obtain ⟨i,hi,le⟩ := L.exists_max_image b hl
      exact ⟨b i,fun j h ↦ le j (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun j h ↦ order i j (mem_filter.mp hi).2 h⟩
    have no (i) (h : 0 < d i) : False := hl ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    by_cases hh : H.Nonempty
    · obtain ⟨i,_,le⟩ := H.exists_min_image b hh
      exact ⟨b i,fun j h ↦ (no j h).elim,fun j h ↦ le j (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
    exact ⟨0,fun j h ↦ (no j h).elim,
      fun j h ↦ (hh ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim⟩
  obtain ⟨z,lo,hi⟩ := cut
  refine ⟨z,fun j ↦ ?_⟩
  rcases lt_trichotomy (d j) 0 with h|h|h
  · have le := mul_le_mul_of_nonpos_left (hi j h) h.le
    rw [hb j h.ne] at le
    omega
  · rw [h,zero_mul,add_zero]
    exact mul_nonneg pos.le (zero j h)
  have le := mul_le_mul_of_nonneg_left (lo j h) h.le
  rw [hb j h.ne'] at le
  omega

private def balancesWithTables_aux_radius : ℕ → ℕ → ℕ
  | 0, b => b
  | k+1, b => 2 * balancesWithTables_aux_radius k b * balancesWithTables_aux_radius k b

private theorem balancesWithTables_aux_grow (k : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    b ≤ balancesWithTables_aux_radius k b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [balancesWithTables_aux_radius]
    exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))

private theorem balancesWithTables_aux_combine {b : ℕ} {d e x y : ℤ}
    (hd : |d| ≤ (b : ℤ)) (he : |e| ≤ (b : ℤ))
    (hx : |x| ≤ (b : ℤ)) (hy : |y| ≤ (b : ℤ)) :
    |d*x-e*y| ≤ ((2*b*b : ℕ) : ℤ) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  push_cast
  have h := mul_le_mul hd hx (abs_nonneg _) (by positivity)
  have k := mul_le_mul he hy (abs_nonneg _) (by positivity)
  linarith

private theorem balancesWithTables_aux_divides {F b : ℕ} {d : ℤ}
    (hb : b ≤ F) (bound : |d| ≤ b) (ne : d ≠ 0) : d ∣ (F.factorial : ℤ) := by
  have hd : d.natAbs ∣ F.factorial := Nat.dvd_factorial (Int.natAbs_pos.mpr ne) (by have e := abs_le.mp bound; omega)
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)

variable {I : Type} [Fintype I]

private def balancesWithTables_aux_signs (x : I → ℚ) (y : I → ℤ) (S : Finset I) (b : ℕ) :=
  ∀ a : I → ℤ, (∀ i, |a i| ≤ b) → 0 ≤ ∑ i ∈ S, x i * a i → 0 ≤ ∑ i ∈ S, y i * a i

/-- Preserve all comparisons involving one more rational price. The only
new comparisons on the old prices are differences of two cross products. -/
private theorem balancesWithTables_aux_extend {x : I → ℚ} {y : I → ℤ} {S : Finset I}
    {b F : ℕ} {r : I} (hr : r ∉ S) (hb : 1 ≤ b) (hF : b ≤ F)
    (ok : balancesWithTables_aux_signs x y S (2*b*b)) :
    ∃ z, (∀ i ∈ S, z i = (F.factorial : ℤ) * y i) ∧
      balancesWithTables_aux_signs x z (insert r S) b := by
  let J := {a : I → ℤ // (∀ i, |a i| ≤ b) ∧ 0 ≤ ∑ i ∈ insert r S, x i * a i}
  let _ : Finite J := Finite.of_injective
    (fun a : J ↦ fun i ↦ (⟨a.val i,abs_le.mp (a.property.1 i)⟩ :
      ↥(Set.Icc (-(b : ℤ)) (b : ℤ))))
    (fun a b h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
  let c := fun a : J ↦ ∑ i ∈ S, y i * a.val i
  let d := fun a : J ↦ a.val r
  have feasible (a : J) : 0 ≤ x r * (d a : ℚ) + ∑ i ∈ S, x i * a.val i := by
    rw [← sum_insert hr (f := fun i ↦ x i * (a.val i : ℚ))]
    exact a.property.2
  have zero (a : J) (h : d a = 0) : 0 ≤ c a := by
    have ha := feasible a
    simp only [h,Int.cast_zero,mul_zero,zero_add] at ha
    refine ok _ (fun i ↦ (a.property.1 i).trans ?_) ha
    exact_mod_cast (Nat.le_mul_of_pos_left b (by omega : 0 < 2*b))
  have pair (a f : J) (ha : 0 < d a) (hf : d f < 0) : d f * c a ≤ d a * c f := by
    let v := fun i ↦ d a * f.val i - d f * a.val i
    have test : 0 ≤ ∑ i ∈ S, x i * (v i : ℚ) := by
      have le := mul_le_mul_of_nonneg_left (feasible f) (show (0 : ℚ) ≤ d a by exact_mod_cast ha.le)
      have ge := mul_le_mul_of_nonpos_left (feasible a) (show (d f : ℚ) ≤ 0 by exact_mod_cast hf.le)
      rw [show (∑ i ∈ S, x i * (v i : ℚ)) =
          (d a : ℚ) * (∑ i ∈ S, x i * f.val i) - (d f : ℚ) * (∑ i ∈ S, x i * a.val i) by
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [v,Int.cast_sub,Int.cast_mul]
        ring]
      linarith
    have le := ok v (fun i ↦ balancesWithTables_aux_combine
      (a.property.1 r) (f.property.1 r) (f.property.1 i) (a.property.1 i)) test
    apply sub_nonneg.mp
    refine le.trans_eq ?_
    simp only [c,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold v
    ring
  obtain ⟨w,hw⟩ := balancesWithTables_aux_between c d F.factorial
    (by exact_mod_cast Nat.factorial_pos F)
    (fun a ↦ balancesWithTables_aux_divides hF (a.property.1 r)) zero pair
  let z := fun i ↦ if i = r then w else (F.factorial : ℤ) * y i
  have old (i) (hi : i ∈ S) : z i = (F.factorial : ℤ) * y i :=
    ite_eq_right (show i ≠ r from fun e ↦ hr (e ▸ hi))
  refine ⟨z,old,fun a ha le ↦ ?_⟩
  let j : J := ⟨a,ha,le⟩
  rw [sum_insert hr,show z r = w by simp [z],add_comm,mul_comm w]
  refine (hw j).trans_eq (congrArg (· + d j * w) ?_)
  unfold c
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [old i hi,mul_assoc]

/-- A fixed number of auxiliary prices costs only a polynomial cutoff and
a common scale of polynomial bit length. -/
private theorem balancesWithTables_aux_liftSigns {x : I → ℚ} {y : I → ℤ} {S : Finset I}
    (T : Finset I) (dis : Disjoint S T) (k b F : ℕ) (size : T.card ≤ k) (hb : 1 ≤ b)
    (bound : balancesWithTables_aux_radius k b ≤ F)
    (ok : balancesWithTables_aux_signs x y S (balancesWithTables_aux_radius k b)) :
    ∃ z, (∀ i ∈ S, z i = (F.factorial : ℤ)^k * y i) ∧
      balancesWithTables_aux_signs x z (S ∪ T) b := by
  induction k generalizing T S y with
  | zero =>
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    rw [eq,union_empty]
    exact ⟨y,fun _ _ ↦ by simp,ok⟩
  | succ k ih =>
    let B := balancesWithTables_aux_radius k b
    have pos := hb.trans (balancesWithTables_aux_grow k hb)
    have le : B ≤ F := (Nat.le_mul_of_pos_left _ (show 0 < 2*B by omega)).trans bound
    induction T using Finset.induction_on with
    | empty =>
      rw [union_empty]
      refine ⟨fun i ↦ (F.factorial : ℤ)^(k+1) * y i,fun _ _ ↦ rfl,fun a ha h ↦ ?_⟩
      simp only [mul_assoc,← mul_sum]
      exact mul_nonneg (by positivity) (ok _ (fun i ↦ (ha i).trans
        (by exact_mod_cast balancesWithTables_aux_grow (k+1) hb)) h)
    | @insert i U hi _ =>
      obtain ⟨h,du⟩ := disjoint_insert_right.mp dis
      obtain ⟨z,old,good⟩ := balancesWithTables_aux_extend (b := B) (F := F) h pos le ok
      have fresh := disjoint_insert_left.mpr ⟨hi,du⟩
      obtain ⟨z',eq,done⟩ := ih U fresh (by rw [card_insert_of_notMem hi] at size; omega) le good
      refine ⟨z',fun j hj ↦ ?_,?_⟩
      · rw [eq j (mem_insert_of_mem hj),old j hj,pow_succ,mul_assoc]
      rwa [union_insert,← insert_union]

/-- Every comparison with bounded coefficients on the entries transfers to
the scaled cost vector, even in the presence of auxiliary step prices. -/
private theorem balancesWithTables_aux_transport {T : Type} [Fintype T] {x y : I → ℤ}
    (f : T → ℚ) (k b F : ℕ) (size : Fintype.card T ≤ k) (hb : 1 ≤ b)
    (bound : balancesWithTables_aux_radius k b ≤ F)
    (ok : ∀ a : I → ℤ, (∀ i, |a i| ≤ F) → 0 ≤ x ⬝ᵥ a → 0 ≤ y ⬝ᵥ a) :
    ∃ v : T → ℤ, ∀ (a : I → ℤ) (d : T → ℤ), (∀ i, |a i| ≤ b) → (∀ j, |d j| ≤ b) →
      0 ≤ ((x ⬝ᵥ a : ℤ) : ℚ) + ∑ j, f j * d j →
      0 ≤ (F.factorial : ℤ)^k * (y ⬝ᵥ a) + v ⬝ᵥ d := by
  let _ : DecidableEq (I ⊕ T) := Classical.typeDecidableEq _
  let S := univ.map (Function.Embedding.inl : I ↪ I ⊕ T)
  let U := univ.map (Function.Embedding.inr : T ↪ I ⊕ T)
  have dis : Disjoint S U := by
    simp [S,U,disjoint_left]
  let w := Sum.elim (fun i ↦ (x i : ℚ)) f
  let w' := Sum.elim y (fun _ : T ↦ 0)
  have good : balancesWithTables_aux_signs w w' S (balancesWithTables_aux_radius k b) := by
    intro a ha h
    simp only [S,sum_map,Function.Embedding.inl_apply,w,w',Sum.elim_inl] at h ⊢
    refine ok (fun i ↦ a (.inl i)) (fun i ↦ (ha _).trans (by exact_mod_cast bound)) ?_
    unfold dotProduct
    exact_mod_cast h
  obtain ⟨z,old,all⟩ := balancesWithTables_aux_liftSigns U dis k b F
    (by simpa [U] using size) hb bound good
  have hz (i) : z (.inl i) = (F.factorial : ℤ)^k * y i := old _ (by simp [S])
  refine ⟨z ∘ Sum.inr,fun a d ha hd h ↦ ?_⟩
  have use := all (Sum.elim a d) (by rintro (i|j); exact ha i; exact hd j)
  erw [sum_union dis,sum_union dis] at use
  simp only [S,U,sum_map,Function.Embedding.inl_apply,Function.Embedding.inr_apply,
    w,Sum.elim_inl,Sum.elim_inr,hz,mul_assoc,← mul_sum] at use
  simp only [dotProduct,Int.cast_sum,Int.cast_mul] at h
  exact use h

/-- Permute equal steps before averaging. The cheapest available cost at
each sublist is unchanged because both its trace and its label are fixed. -/
private theorem balancesWithTables_aux_average {D T : Type} [Fintype D]
    (tag : D → T) (c : D → ℚ) (price : Finset D → ℚ)
    (cheap : ∀ J, price J ≤ ∑ i ∈ J, c i)
    (same : ∀ (σ : Equiv.Perm D), (∀ i, tag (σ i) = tag i) →
      ∀ J, price (J.map σ.toEmbedding) = price J) :
    ∃ f : T → ℚ, (∑ i, f (tag i)) = ∑ i, c i ∧
      ∀ J, price J ≤ ∑ i ∈ J, f (tag i) := by
  let P := {σ : Equiv.Perm D // ∀ i, tag (σ i) = tag i}
  let _ : Nonempty P := ⟨⟨Equiv.refl _,fun _ ↦ rfl⟩⟩
  let N := (Fintype.card P : ℚ)
  have pos : 0 < N := by unfold N; positivity
  let w := fun i ↦ (∑ σ : P, c (σ.val i)) / N
  have constant (i j) (eq : tag i = tag j) : w i = w j := by
    let p := Equiv.swap i j
    have fixed (u) : tag (p u) = tag u := by
      by_cases hi : u = i
      · simp [p,hi,eq]
      by_cases hj : u = j
      · simp [p,hj,eq]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    let r := fun σ : P ↦ (⟨p.trans σ.val,fun u ↦ (σ.property _).trans (fixed u)⟩ : P)
    have inv : Function.Involutive r := by
      intro σ
      apply Subtype.ext
      ext k
      simp [r,p]
    unfold w
    apply congrArg (· / N)
    refine Eq.trans ?_ (Equiv.sum_comp inv.toPerm (fun σ : P ↦ c (σ.val j)))
    exact sum_congr rfl fun σ _ ↦ by change c (σ.val i) = c (σ.val (p j)); simp [p]
  have rep (t : T) : ∃ a : ℚ, ∀ i, tag i = t → a = w i := by
    by_cases e : ∃ i, tag i = t
    · obtain ⟨i,rfl⟩ := e
      exact ⟨w i,fun j h ↦ constant _ _ h.symm⟩
    exact ⟨0,fun i h ↦ (e ⟨i,h⟩).elim⟩
  choose f hf using rep
  refine ⟨f,?_,?_⟩
  · simp_rw [fun i ↦ hf (tag i) i rfl]
    unfold w
    rw [← sum_div,sum_comm]
    simp_rw [fun σ : P ↦ Equiv.sum_comp σ.val c]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ pos.ne']
  intro J
  simp_rw [fun i ↦ hf (tag i) i rfl]
  unfold w
  rw [← sum_div,sum_comm,le_div_iff₀ pos,mul_comm]
  have le (σ : P) : price J ≤ ∑ i ∈ J, c (σ.val i) := by
    rw [← same _ σ.property J]
    simpa only [sum_map,Equiv.toEmbedding_apply] using cheap (J.map σ.val.toEmbedding)
  simpa only [sum_const,card_univ,nsmul_eq_mul,N] using sum_le_sum (s := univ) (fun σ _ ↦ le σ)

private theorem balancesWithTables_aux_prices {D T : Type} [Fintype D] [Fintype T]
    (tag : D → T) (c : D → ℚ) (a : Finset D → I) (i j : I)
    {x y : I → ℤ} {k b F : ℕ}
    (size : Fintype.card T ≤ k) (hb : 1 ≤ b)
    (freq : ∀ t, (univ.filter fun l ↦ tag l = t).card ≤ b)
    (bound : balancesWithTables_aux_radius k b ≤ F)
    (ok : ∀ v : I → ℤ, (∀ i, |v i| ≤ F) → 0 ≤ x ⬝ᵥ v → 0 ≤ y ⬝ᵥ v)
    (total : (∑ l, c l) = (x j : ℚ) - x i)
    (cheap : ∀ J, (x (a J) : ℚ) - x i ≤ ∑ l ∈ J, c l)
    (same : ∀ (σ : Equiv.Perm D), (∀ l, tag (σ l) = tag l) →
      ∀ J, a (J.map σ.toEmbedding) = a J) :
    let z := fun l ↦ (F.factorial : ℤ)^k * y l
    ∃ w : D → ℤ, (∑ l, w l) = z j - z i ∧ ∀ J, z (a J) ≤ z i + ∑ l ∈ J, w l := by
  intro z
  obtain ⟨f,eq,le⟩ := balancesWithTables_aux_average tag c
    (fun J ↦ (x (a J) : ℚ) - x i) cheap (fun σ p J ↦ by rw [same σ p])
  obtain ⟨v,hv⟩ := balancesWithTables_aux_transport f k b F size hb bound ok
  let w := fun l ↦ v (tag l)
  let d := fun (J : Finset D) t ↦ ((J.filter fun l ↦ tag l = t).card : ℤ)
  have hd (J t) : |d J t| ≤ b := by
    simp only [d,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_le]
    exact (card_le_card (filter_subset_filter _ (subset_univ J))).trans (freq t)
  have sum (J) : (∑ l ∈ J, f (tag l)) = ∑ t, f t * (d J t : ℚ) := by
    rw [← sum_fiberwise' J tag f]
    simp [d,mul_comm]
  have cost (J) : (∑ l ∈ J, w l) = v ⬝ᵥ d J := by
    unfold w
    rw [← sum_fiberwise' J tag v]
    simp [dotProduct,d,mul_comm]
  let diff : I → I → I → ℤ := fun i j ↦ Pi.single i 1 - Pi.single j 1
  have small (i j l) : |diff i j l| ≤ b := by
    simp only [diff,Pi.sub_apply,Pi.single_apply]
    split_ifs <;> norm_num <;> omega
  have eval (x : I → ℤ) (i j) : x ⬝ᵥ diff i j = x i - x j := by
    simp [diff,dotProduct_sub]
  have lower (r J) (h : (x r : ℚ) - x i ≤ ∑ l ∈ J, f (tag l)) :
      z r ≤ z i + ∑ l ∈ J, w l := by
    rw [sum] at h
    have test := hv (diff i r) (d J) (small _ _) (hd J)
    rw [eval,eval,Int.cast_sub] at test
    have yes := test (by linarith)
    rw [cost]
    unfold z
    linarith
  refine ⟨w,le_antisymm ?_ (by have h := lower j univ (eq.trans total).ge; omega),
    fun J ↦ lower _ _ (le J)⟩
  have test := hv (diff j i) (-d univ) (small _ _)
    (fun t ↦ by simpa using hd univ t)
  simp only [eval,Int.cast_sub,Pi.neg_apply,Int.cast_neg,mul_neg,sum_neg_distrib,
    dotProduct_neg,← sum] at test
  have yes := test (by rw [eq,total]; linarith)
  rw [cost]
  unfold z
  linarith

/-- Equal nonzero steps produce pairwise distinct traces when we take
successively larger sublists. Zero steps will be combined into one. -/
private theorem balancesWithTables_aux_freq {D T : Type} [Fintype D]
    (z : D → Triple) (tag : D → T) (same : ∀ i j, tag i = tag j → z i = z j)
    (zero : ∀ i j, z i = 0 → z j = 0 → i = j)
    {A : Type} [Fintype A] (x : A → Triple) (i : A) (a : Finset D → A)
    (q : ∀ J, x (a J) = x i + ∑ l ∈ J, z l) (t) :
    (univ.filter fun l ↦ tag l = t).card ≤ Fintype.card A := by
  let S := univ.filter fun l ↦ tag l = t
  by_cases h : ∀ l ∈ S, z l = 0
  · exact (card_le_one.mpr fun u hu v hv ↦ zero u v (h _ hu) (h _ hv)).trans
      (Fintype.card_pos_iff.mpr ⟨i⟩)
  push Not at h
  obtain ⟨l,hl,ne⟩ := h
  choose J sub size using fun k : Fin S.card ↦ exists_subset_card_eq k.isLt.le
  have eq (k) : x (a (J k)) = x i + k.val • z l := by
    rw [q]
    have le : (∑ u ∈ J k, z u) = ∑ _ ∈ J k, z l := sum_congr rfl fun u hu ↦
      same _ _ ((mem_filter.mp (sub k hu)).2.trans (mem_filter.mp hl).2.symm)
    rw [le,sum_const,size]
  have inj : Function.Injective (fun k ↦ a (J k)) := by
    intro b c e
    have he := congrArg x e
    dsimp only at he
    rw [eq,eq,add_right_inj] at he
    obtain ⟨r,hr⟩ := Function.ne_iff.mp ne
    have er := congrFun he r
    simp only [Pi.smul_apply,nsmul_eq_mul] at er
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hr er)
  simpa using Fintype.card_le_of_injective _ inj

private theorem balancesWithTables_aux_shrink {C : TraceTable G} (ex : C.Exchange)
    (i j : Fin C.size) :
    ∃ (m : ℕ) (z : Fin m → Triple) (g : Fin m → G) (c : Fin m → ℚ)
      (a : Finset (Fin m) → Fin C.size),
      (∑ l, z l) = (C.entry j).q - (C.entry i).q ∧
      (∑ l, g l) = (C.entry j).h - (C.entry i).h ∧
      (∑ l, c l) = (C.entry j).c - (C.entry i).c ∧
      (∀ l, z l ∈ UnitTransferOrZero ∧
        Polyhedra.ConformalTo (z l) ((C.entry j).q - (C.entry i).q)) ∧
      (∀ u v, z u = 0 → z v = 0 → u = v) ∧
      ∀ J, (C.entry (a J)).q = (C.entry i).q + ∑ l ∈ J, z l ∧
        (C.entry (a J)).h = (C.entry i).h + ∑ l ∈ J, g l ∧
        (C.entry (a J)).c ≤ (C.entry i).c + ∑ l ∈ J, c l := by
  obtain ⟨m,z,g,c,hz,hg,hc,valid,sub⟩ := ex i j
  let D := Option {l // z l ≠ 0}
  let e := Fintype.equivFin D
  let b := fun l ↦ e (if h : z l = 0 then none else some ⟨l,h⟩)
  let part := fun {W : Type} [AddCommMonoid W] (w : Fin m → W) d ↦ ∑ l with b l = d, w l
  have empty : part z (e none) = 0 := by
    apply sum_eq_zero
    intro l h
    have he := e.injective (mem_filter.mp h).2
    split at he
    · assumption
    contradiction
  have one (l : {l // z l ≠ 0}) : part z (e (some l)) = z l.val := by
    have key (k) : b k = e (some l) ↔ k = l.val := by
      constructor
      · intro hk
        have eq := e.injective hk
        split at eq
        · contradiction
        exact congrArg Subtype.val (Option.some.inj eq)
      rintro rfl
      simp [b,l.property]
    simp [part,key,sum_filter]
  have unique (d) (hd : part z d = 0) : d = e none := by
    obtain ⟨_|l,rfl⟩ := e.surjective d
    · rfl
    exact (l.property ((one l).symm.trans hd)).elim
  have present (J) : ∃ k, (C.entry k).q = (C.entry i).q + ∑ l ∈ J, part z l ∧
        (C.entry k).h = (C.entry i).h + ∑ l ∈ J, part g l ∧
        (C.entry k).c ≤ (C.entry i).c + ∑ l ∈ J, part c l := by
    obtain ⟨v,⟨k,hk⟩,le⟩ := sub (univ.filter fun l ↦ b l ∈ J)
    refine ⟨k,?_⟩
    simp only [part,sum_fiberwise_eq_sum_filter,hk,le,and_self]
  choose a ha using present
  refine ⟨_,part z,part g,part c,a,(sum_fiberwise univ b z).trans hz,
    (sum_fiberwise univ b g).trans hg,(sum_fiberwise univ b c).trans hc,?_,
    fun u v hu hv ↦ (unique u hu).trans (unique v hv).symm,ha⟩
  intro d
  obtain ⟨_|l,rfl⟩ := e.surjective d
  · rw [empty]
    simp [UnitTransferOrZero,W,Polyhedra.ConformalTo]
  rw [one]
  refine ⟨(valid _).1,fun r ↦ ⟨?_,((valid l.val).2 r).1⟩⟩
  intro h
  have he := ((valid l.val).2 r).2
  simpa [h] using he

open Shared.FlowPrivate

private def balancesWithTables_aux_menu (C : TraceTable G) (p : Fin C.size)
    (u : Fin C.size → ℤ) : Menu G where
  size := C.size
  q i := (C.entry i).q - (C.entry p).q
  h i := (C.entry i).h
  c := u
  valid i := by
    have hi := C.valid i
    have hp := C.valid p
    simp only [W,Set.mem_ofPred_eq,Pi.sub_apply] at hi hp ⊢
    omega
  distinct := by
    intro i j h
    apply C.distinct
    simpa only [Prod.mk.injEq,sub_left_inj] using h

/-- At most 27 possible vectors and at most g labels occur among the
steps. Thus the exponent used for eliminating the prices is fixed. -/
private theorem balancesWithTables_aux_exchange [Fintype G] {C : TraceTable G}
    (p : Fin C.size) (ex : C.Exchange) (hg : Fintype.card G ≤ g)
    {x y : Fin C.size → ℤ} (cost : ∀ i, (C.entry i).c = x i)
    {b F : ℕ} (small : C.size ≤ b) (bound : balancesWithTables_aux_radius (27*g) b ≤ F)
    (ok : ∀ v : Fin C.size → ℤ, (∀ i, |v i| ≤ F) → 0 ≤ x ⬝ᵥ v → 0 ≤ y ⬝ᵥ v) :
    (balancesWithTables_aux_menu C p (fun i ↦ (F.factorial : ℤ)^(27*g) * y i)).Exchange := by
  intro i j
  change Fin C.size at i j
  obtain ⟨m,z,h,c,a,hz,hh,hc,valid,zero,good⟩ := balancesWithTables_aux_shrink ex i j
  let T := (Fin 3 → Fin 3) × G
  let _ : DecidableEq T := Classical.typeDecidableEq _
  let code := fun l r ↦ (⟨(z l r + 1).toNat,by
    have he := abs_le.mp ((valid l).1.2 r)
    omega⟩ : Fin 3)
  let tag : Fin m → T := fun l ↦ (code l,h l)
  have size : Fintype.card T ≤ 27*g := by
    simpa [T,Fintype.card_fun] using Nat.mul_le_mul_left 27 hg
  have same (l u) (eq : tag l = tag u) : z l = z u := by
    ext r
    have e : (z l r + 1).toNat = (z u r + 1).toNat :=
      congrArg (fun v : T ↦ (v.1 r).val) eq
    have el := abs_le.mp ((valid l).1.2 r)
    have eu := abs_le.mp ((valid u).1.2 r)
    omega
  have freq (t) : (univ.filter fun l ↦ tag l = t).card ≤ b := by
    have le := balancesWithTables_aux_freq z tag same zero (fun r ↦ (C.entry r).q)
      i a (fun J ↦ (good J).1) t
    rw [Fintype.card_fin] at le
    exact le.trans small
  have inv (σ : Equiv.Perm (Fin m)) (fix : ∀ l, tag (σ l) = tag l) (J) :
      a (J.map σ.toEmbedding) = a J := by
    apply C.distinct
    apply Prod.ext
    · simp only [(good _).1,sum_map,Equiv.toEmbedding_apply,fun l ↦ same _ _ (fix l)]
    simp only [(good _).2.1,sum_map,Equiv.toEmbedding_apply,
      show ∀ l, h (σ l) = h l from fun l ↦ congrArg Prod.snd (fix l)]
  have cheap (J) : (x (a J) : ℚ) - x i ≤ ∑ l ∈ J, c l := by
    rw [← cost,← cost]
    exact sub_le_iff_le_add'.mpr (good J).2.2
  rw [cost,cost] at hc
  obtain ⟨w,total,le⟩ := balancesWithTables_aux_prices tag c a i j size
    ((Fin.pos p).trans_le small) freq bound ok hc cheap inv
  refine ⟨m,z,h,w,?_,hh,total,?_,fun J ↦ ⟨_,⟨a J,?_,(good J).2.1,rfl⟩,le J⟩⟩
  · simp only [balancesWithTables_aux_menu,hz,sub_sub_sub_cancel_right]
  · simpa only [balancesWithTables_aux_menu,sub_sub_sub_cancel_right] using valid
  simp only [balancesWithTables_aux_menu,(good J).1]
  abel

end Compression
open GroupSFM Shared Shared.FlowPrivate Shared.Flow
open Shared.Flow.Tables
open TrimodularIP.Margin GroupConstrainedIP.Certificates TrimodularIP.Program

/-- Each table belongs to a unique part, even if it has no placed ends.
All choices used below are local indices in the original explicit tables. -/
private structure balancesWithTables_aux_bundle where
  n : ℕ
  t : ℕ
  r : ℕ
  L : Labelling.{0} 0
  A : Fin t → Terminals.Path n
  T : Fin t → Menu L.G
  d : Fin n → ℤ
  owner : Fin n → Fin r
  site : Fin t → Fin r
  matchEnd : ∀ j i v a, A j i = some (v,a) → owner v = site j

namespace balancesWithTables_aux_bundle

variable (B : balancesWithTables_aux_bundle)

private def members (p : Fin B.r) := univ.filter fun j ↦ B.site j = p

private abbrev count (p : Fin B.r) := (B.members p).card

private def tab (p : Fin B.r) := (B.members p).orderEmbOfFin rfl

private abbrev path (p : Fin B.r) := B.A ∘ B.tab p

private abbrev menusAt (p : Fin B.r) := B.T ∘ B.tab p

private def load (p : Fin B.r) (v : Fin B.n) : ℤ := if B.owner v = p then B.d v else 0

private abbrev Local (p : Fin B.r) := Pick (B.menusAt p)

private abbrev restrict (x : Pick B.T) (p : Fin B.r) : B.Local p := fun i ↦ x (B.tab p i)

private theorem balancesWithTables_aux_at (p : Fin B.r) (i : Fin (B.count p)) :
    B.site (B.tab p i) = p := (mem_filter.mp (orderEmbOfFin_mem (B.members p) rfl i)).2

private def slot (j : Fin B.t) : Fin (B.count (B.site j)) :=
  ((B.members (B.site j)).orderIsoOfFin rfl).symm
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

private theorem balancesWithTables_aux_tab_slot (j : Fin B.t) :
    B.tab (B.site j) (B.slot j) = j :=
  congrArg Subtype.val (((B.members (B.site j)).orderIsoOfFin rfl).apply_symm_apply
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

private def glue (u : ∀ p, B.Local p) : Pick B.T :=
  fun j ↦ Fin.cast (congrArg (fun i ↦ (B.T i).size) (B.balancesWithTables_aux_tab_slot j))
    (u (B.site j) (B.slot j))

private theorem balancesWithTables_aux_glue_val (u : ∀ p, B.Local p) (j : Fin B.t) :
    (B.glue u j).val = (u (B.site j) (B.slot j)).val := by
  rfl

private theorem balancesWithTables_aux_restrict_glue (u : ∀ p, B.Local p) (p) :
    B.restrict (B.glue u) p = u p := by
  have left (p) (i : Fin (B.count p)) (j) (he : B.tab p i = j) :
      (u (B.site j) (B.slot j)).val = (u p i).val := by
    have e := he ▸ B.balancesWithTables_aux_at p i
    subst p
    rw [(B.tab (B.site j)).injective ((B.balancesWithTables_aux_tab_slot j).trans he.symm)]
  funext i
  exact Fin.ext ((B.balancesWithTables_aux_glue_val u _).trans (left p i _ rfl))

private theorem balancesWithTables_aux_partition {K : Type} [AddCommMonoid K]
    (f : Fin B.t → K) :
    (∑ p, ∑ i : Fin (B.count p), f (B.tab p i)) = ∑ j, f j := by
  rw [← sum_fiberwise univ B.site f]
  refine sum_congr rfl fun p _ ↦ ?_
  change _ = ∑ j ∈ B.members p, f j
  exact (sum_image (f := f) (s := univ) (B.tab p).injective.injOn).symm.trans
    (by rw [tab,image_orderEmbOfFin_univ])

private theorem balancesWithTables_aux_cost (x : Pick B.T) :
    (∑ p, Tables.cost (B.menusAt p) (B.restrict x p)) = Tables.cost B.T x :=
  B.balancesWithTables_aux_partition (fun j ↦ (B.T j).c (x j))

private theorem balancesWithTables_aux_mark (x : Pick B.T) :
    (∑ p, mark (B.menusAt p) (B.restrict x p)) = mark B.T x :=
  B.balancesWithTables_aux_partition (fun j ↦ (B.T j).h (x j))

private theorem balancesWithTables_aux_local (x : Pick B.T) (p) (v) :
    Tables.total (B.path p) (B.menusAt p) (B.restrict x p) v =
      if B.owner v = p then Tables.total B.A B.T x v else 0 := by
  let val := fun j ↦ emit (B.A j) ((B.T j).q (x j)) v
  have off (j) (ne : B.owner v ≠ B.site j) : val j = 0 := by
    unfold val emit
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i _ ↦ ?_
    cases e : B.A j i with
    | none => simp [Terminals.pin]
    | some z =>
      have different : v ≠ z.1 := by
        rintro rfl
        exact ne (B.matchEnd j i _ _ e)
      simp [Terminals.pin,Shared.Gain.Reading.unit,different]
  simp only [Tables.total,Finset.sum_apply]
  change (∑ i : Fin (B.count p), val (B.tab p i)) = if B.owner v = p then ∑ j, val j else 0
  split
  next h =>
    rw [← B.balancesWithTables_aux_partition val]
    symm
    exact sum_eq_single_of_mem p (mem_univ _) fun q _ ne ↦ sum_eq_zero fun i _ ↦ off _
      (by rw [B.balancesWithTables_aux_at,h]; exact ne.symm)
  next h => exact sum_eq_zero fun i _ ↦ off _ (by rwa [B.balancesWithTables_aux_at])

private theorem balancesWithTables_aux_total (x : Pick B.T) :
    Tables.total B.A B.T x = B.d ↔
      ∀ p, Tables.total (B.path p) (B.menusAt p) (B.restrict x p) = B.load p := by
  constructor
  · intro h p
    funext v
    rw [B.balancesWithTables_aux_local,h]
    rfl
  intro h
  funext v
  have e := congrFun (h (B.owner v)) v
  simpa [B.balancesWithTables_aux_local,load] using e

private def result (out : Value) :=
  (out = .pair (.bit false) (.bit false) ∧
    ∀ x, Tables.total B.A B.T x = B.d → mark B.T x ≠ B.L.r) ∨
  ∃ x, out = .pair (.bit true) (choices x) ∧
    Tables.total B.A B.T x = B.d ∧ mark B.T x = B.L.r ∧
    ∀ y, Tables.total B.A B.T y = B.d → mark B.T y = B.L.r →
      Tables.cost B.T x ≤ Tables.cost B.T y

private structure Bids where
  yes : Fin B.r → Fin B.L.m → Prop
  x : ∀ p, Fin B.L.m → B.Local p
  correct : ∀ p a, answer (B.path p) (B.menusAt p) (B.load p) (B.L.e a) (yes p a) (x p a)

namespace Bids

variable {B} (D : B.Bids)

private def attained (p) := univ.filter (D.yes p)

private def key (p) := (D.attained p).orderEmbOfFin rfl

private def choice (p) (i : Fin (D.attained p).card) := D.x p (D.key p i)

private def offers (p : Fin B.r) : Menu B.L.G where
  size := (D.attained p).card
  q _ := 0
  h i := B.L.e (D.key p i)
  c i := Tables.cost (B.menusAt p) (D.choice p i)
  valid _ := by simp [W]
  distinct := fun _ _ h ↦ (D.key p).injective (B.L.e.injective (Prod.mk.inj h).2)

private def blank (_ : Fin B.r) : Terminals.Path 0 := fun _ ↦ none

private theorem balancesWithTables_aux_offers_valid (pos : ∀ p, (D.attained p).Nonempty) :
    Valid (blank (B := B)) D.offers 0 := by
  refine ⟨fun p ↦ card_pos.mpr (pos p),?_,fun _ _ _ v ↦ Fin.elim0 v,
    fun _ _ _ _ ↦ rfl,?_⟩
  · intro p i j
    let T := D.offers p
    refine ⟨1,fun _ ↦ 0,fun _ ↦ T.h j - T.h i,fun _ ↦ T.c j - T.c i,
      ?_,by simp [T],by simp [T],?_,?_⟩
    · simp [offers]
    · intro l
      simp [offers,UnitTransferOrZero,W,Polyhedra.ConformalTo]
    intro S
    by_cases hs : S = ∅
    · exact ⟨_,⟨i,by simp [hs],by simp [hs],rfl⟩,by simp [hs]⟩
    have all : S = univ := by
      obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr hs
      exact eq_univ_of_forall fun l ↦ (Subsingleton.elim k l) ▸ hk
    exact ⟨_,⟨j,by simp [offers],by simp [all,T],rfl⟩,by simp [all,T]⟩
  intro m S _ bad
  by_contra! h
  exact bad ⟨0,h⟩ ⟨Fin.elim0,fun _ _ _ v ↦ Fin.elim0 v⟩

private theorem balancesWithTables_aux_project (x : Pick B.T) (ok : Tables.total B.A B.T x = B.d)
    (p : Fin B.r) :
    ∃ l : Fin (D.offers p).size, (D.offers p).h l = mark (B.menusAt p) (B.restrict x p) ∧
      (D.offers p).c l ≤ Tables.cost (B.menusAt p) (B.restrict x p) := by
  let a := B.L.e.symm (mark (B.menusAt p) (B.restrict x p))
  have e := B.L.e.apply_symm_apply (mark (B.menusAt p) (B.restrict x p))
  obtain ⟨yes,le⟩ := (D.correct p a).2 _ ((B.balancesWithTables_aux_total x).mp ok p) e.symm
  have mem : a ∈ D.attained p := mem_filter.mpr ⟨mem_univ _,yes⟩
  obtain ⟨k,eq⟩ : a ∈ Set.range (D.key p) := by rw [key,range_orderEmbOfFin]; exact mem
  refine ⟨k,?_,?_⟩
  · change B.L.e (D.key p k) = _
    rw [eq]
    exact e
  change Tables.cost _ (D.x p (D.key p k)) ≤ _
  rwa [eq]

private def chosen (x : Pick D.offers) := B.glue (fun p ↦ D.choice p (x p))

private theorem balancesWithTables_aux_combine {yes : Prop} (x : Pick D.offers)
    (ok : answer (blank (B := B)) D.offers 0 B.L.r yes x) :
    B.result (if yes then .pair (.bit true) (choices (D.chosen x))
      else .pair (.bit false) (.bit false)) := by
  have compare (u : Pick B.T) (hu : Tables.total B.A B.T u = B.d) (label : mark B.T u = B.L.r) :
      yes ∧ Tables.cost D.offers x ≤ Tables.cost B.T u := by
    choose l lab le using D.balancesWithTables_aux_project u hu
    have target : mark D.offers l = B.L.r := by
      unfold mark
      exact (sum_congr rfl (fun p _ ↦ lab p)).trans ((B.balancesWithTables_aux_mark u).trans label)
    obtain ⟨hy,cheap⟩ := ok.2 l (funext fun v ↦ Fin.elim0 v) target
    exact ⟨hy,cheap.trans ((sum_le_sum (fun p _ ↦ le p)).trans_eq (B.balancesWithTables_aux_cost u))⟩
  split
  next hy =>
    have localOk (p) := (D.correct p (D.key p (x p))).1
      ((mem_filter.mp (orderEmbOfFin_mem (D.attained p) rfl (x p))).2)
    refine Or.inr ⟨_,rfl,(B.balancesWithTables_aux_total _).mpr ?_,?_,?_⟩
    · intro p
      rw [chosen,B.balancesWithTables_aux_restrict_glue]
      exact (localOk p).1
    · rw [← B.balancesWithTables_aux_mark]
      refine Eq.trans ?_ (ok.1 hy).2
      refine sum_congr rfl fun p _ ↦ ?_
      rw [chosen,B.balancesWithTables_aux_restrict_glue]
      exact (localOk p).2
    intro u hu label
    rw [← B.balancesWithTables_aux_cost]
    refine le_trans (le_of_eq ?_) (compare u hu label).2
    refine sum_congr rfl fun p _ ↦ ?_
    rw [chosen,B.balancesWithTables_aux_restrict_glue]
    rfl
  next hn => exact Or.inl ⟨rfl,fun u hu e ↦ hn (compare u hu e).1⟩

end Bids

private def partData (p : Fin B.r) :=
  Value.pair (paths (B.path p)) (.pair (menus (B.menusAt p) B.L.e) (.integerVector (B.load p)))

private def input := start (.pair B.L.input (.pair (.vec B.r B.partData)
  (.vec B.t fun j ↦ .pair (.idx (B.site j).val) (.idx (B.slot j).val))))

private def Bids.data {B : balancesWithTables_aux_bundle} (D : B.Bids) :=
  Value.vec B.r fun p ↦ .vec B.L.m fun a ↦ output (B.menusAt p) (D.yes p a) (D.x p a)

section Program

variable {Ω : Type} {src : Ω → Value} {U : Ω → balancesWithTables_aux_bundle}
  {D : ∀ i, (U i).Bids} {E : Env Ω} {q : ℕ}

/-- Appendix Q.3 applies the pricing recursion on the packing bound and the
group order separately for each connected component and each target. -/
private theorem balancesWithTables_aux_batch
    (input : TrimodularIP.Margin.Binary src fun i ↦ (U i).input)
    (ord : ∀ i, (U i).L.m ≤ g)
    (valid : ∀ i p, Valid ((U i).path p) ((U i).menusAt p) q) :
    ∃ D : ∀ i, (U i).Bids, TrimodularIP.Margin.Binary src fun i ↦ (D i).data := by
  let P := Steps (fun i ↦ (U i).r)
  let K := Steps (fun i : P ↦ (U i.1).L.m)
  let x := fun i : P ↦ Value.pair (src i.1) (.idx i.2.val)
  let y := fun i : K ↦ Value.pair (x i.1) (.idx i.2.val)
  let L := fun i : K ↦ { (U i.1.1).L with r := (U i.1.1).L.e i.2 }
  have first : TrimodularIP.Margin.Binary x x := Act.arg _ rfl
  have next : TrimodularIP.Margin.Binary y y := Act.arg _ rfl
  have inp := first.fst.seq (input.pull Sigma.fst)
  have seed := next.fst.seq (inp.fst.pull Sigma.fst)
  have block : TrimodularIP.Margin.Binary x (fun i ↦ (U i.1).partData i.2) := by
    refine Binary.map inp.fst (inp.snd.snd.fst.pair first.snd) fun F h ↦ ?_
    exact h.fst.get (i := Sigma.snd) h.snd
  have arg := next.fst.seq (block.pull Sigma.fst)
  have table := next.fst.seq (inp.snd.fst.pull Sigma.fst)
  have lab : TrimodularIP.Margin.Binary y (fun i ↦ (L i).input) := by
    refine Binary.map seed (table.pair next.snd) fun F h ↦ ?_
    refine h.fst.fst.both (h.fst.snd.fst.both (h.snd.congr ?_))
    intro i
    simp [L,Value.groupIndex]
  obtain ⟨yes,z,reply,ok⟩ := Flow.tablePricing q g (L := L)
    (A := fun i ↦ (U i.1.1).path i.1.2) (T := fun i ↦ (U i.1.1).menusAt i.1.2)
    (d := fun i ↦ (U i.1.1).load i.1.2) (bitData_iff.mpr seed) (bitData_iff.mpr lab)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst) (bitData_iff.mpr arg.snd.snd)
    (fun i ↦ ord i.1.1) (fun i ↦ valid i.1.1 i.1.2)
  refine ⟨fun i ↦ ⟨fun p a ↦ yes ⟨⟨i,p⟩,a⟩,fun p a ↦ z ⟨⟨i,p⟩,a⟩,fun p a ↦ ok ⟨⟨i,p⟩,a⟩⟩,?_⟩
  exact Binary.tab input.snd.snd.fst.len (Binary.tab inp.snd.fst.fst.len (bitData_iff.mp reply))

private theorem balancesWithTables_aux_keys
    (data : SP E fun i ↦ (D i).data) {p : ∀ i, Fin (U i).r}
    (idx : SP E fun i ↦ .idx (p i).val) :
    SP E fun i ↦ .indices (fun j ↦ ((D i).key (p i) j).val) := by
  have row := data.get idx
  have mask : SP E fun i ↦ .mask ((D i).attained (p i)) := by
    refine row.len.mask fun F l a ↦ ?_
    exact (((row.pull l).get (i := Sigma.snd) a).fst).iff fun _ ↦ by simp [Bids.attained]
  exact mask.orderedIndices fun _ ↦ rfl

private theorem balancesWithTables_aux_offers
    (args : SP E fun i ↦ (U i).input) (data : SP E fun i ↦ (D i).data) :
    SP E fun i ↦ menus (D i).offers (U i).L.e := by
  refine data.len.vec fun F l p ↦ ?_
  have bids := (data.pull l).get (i := Sigma.snd) p
  have key := balancesWithTables_aux_keys (U := fun i ↦ U i.1) (D := fun i ↦ D i.1)
    (p := Sigma.snd) (E := F) (data.pull l) p
  have menu := ((args.snd.snd.fst.pull l).get (i := Sigma.snd) p).snd.fst
  refine key.len.vec fun H v j ↦ ?_
  have k := (key.pull v).get (i := Sigma.snd) j
  let a := fun i : Steps (fun u : Steps (fun i ↦ (U i).r) ↦ ((D u.1).attained u.2).card) ↦
    (D i.1.1).key i.1.2 i.2
  have x := ((bids.pull v).get (i := a) k).snd
  refine (zeroProgram (Run.const H 3)).both (Q := fun _ _ ↦ True)
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) (k.congr ?_) ?_)
  · intro i
    simp [Value.groupIndex,Bids.offers]
  change SP H fun i ↦ .rat (Tables.cost ((U i.1.1).menusAt i.1.2)
    ((D i.1.1).x i.1.2 (a i)))
  simp only [Tables.cost,Int.cast_sum]
  refine x.len.sumQ fun W w b ↦ ?_
  have offer := (menu.pull (w.trans v)).get (i := Sigma.snd) b
  have pos := (x.pull w).get (i := Sigma.snd) b
  exact (offer.get (i := fun i ↦ (D i.1.1.1).x i.1.1.2 (a i.1) i.2) pos).snd.snd

private theorem balancesWithTables_aux_unroll
    (args : SP E fun i ↦ (U i).input) (data : SP E fun i ↦ (D i).data)
    {x : ∀ i, Pick (D i).offers}
    (chosen : SP E fun i ↦ choices (x i)) :
    SP E fun i ↦ choices ((D i).chosen (x i)) := by
  have indices := args.snd.snd.snd
  refine indices.len.vec fun F l j ↦ ?_
  let p := fun i : Steps (fun i ↦ (U i).t) ↦ (U i.1).site i.2
  have pos := (indices.pull l).get (i := Sigma.snd) j
  have key := balancesWithTables_aux_keys (U := fun i ↦ U i.1) (D := fun i ↦ D i.1)
    (p := p) (E := F) (data.pull l) pos.fst
  have k := key.get (i := fun i ↦ x i.1 (p i)) ((chosen.pull l).get (i := p) pos.fst)
  have row := (data.pull l).get (i := p) pos.fst
  have part := row.get (i := fun i ↦ (D i.1).key (p i) (x i.1 (p i))) k
  exact part.snd.get (i := fun i ↦ (U i.1).slot i.2) pos.snd

/-- Combine the bids by a zero-trace pricing instance. In this instance
only the label sum is constrained. -/
private theorem balancesWithTables_aux_finish
    (arg : TrimodularIP.Margin.Binary src fun i ↦ (U i).input)
    (data : TrimodularIP.Margin.Binary src fun i ↦ (D i).data)
    (ord : ∀ i, (U i).L.m ≤ g)
    (pos : ∀ i p, ((D i).attained p).Nonempty) :
    Procedure src fun i ↦ (U i).result := by
  have path : TrimodularIP.Margin.Binary src (fun i ↦ paths (Bids.blank (B := U i))) := by
    refine Binary.map arg.fst data fun F h ↦ ?_
    refine h.len.vec fun H _ _ ↦ (Run.const H 3).vec fun W _ _ ↦ ?_
    exact zeroProgram (Run.zero W)
  have menu : TrimodularIP.Margin.Binary src (fun i ↦ menus (D i).offers (U i).L.e) :=
    Binary.map arg.fst (arg.pair data) fun _ h ↦
      balancesWithTables_aux_offers (D := D) h.fst h.snd
  have dem : TrimodularIP.Margin.Binary src (fun _ ↦ .integerVector (0 : Fin 0 → ℤ)) :=
    Binary.map arg.fst arg fun F _ ↦ zeroProgram (Run.zero F)
  obtain ⟨yes,x,reply,ok⟩ := Flow.tablePricing 0 g (L := fun i ↦ (U i).L)
    (A := fun i ↦ Bids.blank (B := U i)) (T := fun i ↦ (D i).offers)
    (d := fun _ ↦ 0) (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr path) (bitData_iff.mpr menu) (bitData_iff.mpr dem)
    ord (fun i ↦ (D i).balancesWithTables_aux_offers_valid (pos i))
  refine Binary.result (y := fun i ↦ if yes i then .pair (.bit true)
    (choices ((D i).chosen (x i))) else .pair (.bit false) (.bit false)) ?_
    (fun i ↦ (D i).balancesWithTables_aux_combine (x i) (ok i))
  refine Binary.map arg.fst (arg.pair (data.pair (bitData_iff.mp reply))) fun F h ↦ ?_
  have out := balancesWithTables_aux_unroll (D := D) (x := x) h.fst h.snd.fst h.snd.snd.snd
  exact h.snd.snd.fst.ite ((Run.yes F).both out) ((Run.no F).both (Run.no F))

private theorem balancesWithTables_aux_solve (U : Ω → balancesWithTables_aux_bundle)
    (ord : ∀ i, (U i).L.m ≤ g)
    (valid : ∀ i p, Valid ((U i).path p) ((U i).menusAt p) q) :
    Procedure (fun i ↦ (U i).input) fun i ↦ (U i).result := by
  let src := fun i ↦ (U i).input
  have arg : TrimodularIP.Margin.Binary src src := Act.arg _ rfl
  obtain ⟨D,data⟩ := balancesWithTables_aux_batch (U := U) arg ord valid
  let C := fun i ↦ ∀ p, ((D i).attained p).Nonempty
  have test : TrimodularIP.Margin.Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map arg.fst data fun F h ↦ h.len.all
      (R := fun i p ↦ ((D i).attained p).Nonempty) fun H l p ↦ ?_
    have key := balancesWithTables_aux_keys (E := H) (U := fun i ↦ U i.1)
      (D := fun i ↦ D i.1) (p := Sigma.snd) (h.pull l) p
    exact ((Run.zero H).lt key.len).iff fun _ ↦ card_pos
  refine Procedure.branch (C := C) test ?_ ?_
  · exact balancesWithTables_aux_finish (U := fun i : {i // C i} ↦ U i.1)
      (D := fun i ↦ D i.1) (arg.pull Subtype.val) (data.pull Subtype.val)
      (fun i ↦ ord i.1) (fun i ↦ i.2)
  have seed := arg.fst.pull (Subtype.val : {i // ¬ C i} → Ω)
  refine Binary.result (Binary.map seed seed (fun F _ ↦ (Run.no F).both (Run.no F))) ?_
  intro i
  refine Or.inl ⟨rfl,fun u hu _ ↦ i.2 (fun p ↦ ?_)⟩
  obtain ⟨k,_⟩ := (D i.1).balancesWithTables_aux_project u hu p
  exact card_pos.mp (Fin.pos k)

end Program
end balancesWithTables_aux_bundle

namespace balancesWithTables_aux_parts

open Shared.Stable (CanReach Numbering)
open Shared.Terminals (Path pin pathMatrix)

private def endpoint (u : Option (Fin n × ℤˣ)) :=
  u.map fun a ↦ (a.1,decide (a.2 = 1))

private def path (y : Placement n) : Path n := endpoint ∘ y

private theorem balancesWithTables_aux_end {u : Option (Fin n × ℤˣ)} {v : Fin n} {a : Bool}
    (h : endpoint u = some (v,a)) :
    ∃ s, u = some (v,s) ∧ a = decide (s = 1) := by
  cases u with
  | none => contradiction
  | some z =>
    obtain ⟨v',s⟩ := z
    simp [endpoint] at h
    exact ⟨s,by rw [h.1],h.2.symm⟩

private theorem balancesWithTables_aux_pin_eq (v : Fin n) (s : ℤˣ) :
    Terminals.pin (endpoint (some (v,s))) = signedUnit v s := by
  ext w
  rcases Int.units_eq_one_or s with rfl|rfl <;>
    simp [endpoint,Terminals.pin,Gain.Reading.unit,Stable.Box.act,signedUnit]

private def touch (y : Placement n) (v : Fin n) := ∃ s, some (v,s) ∈ Set.range y

private theorem balancesWithTables_aux_touch (y : Placement n) (v : Fin n) :
    (∃ i, Terminals.pin (path y i) v ≠ 0) ↔ touch y v := by
  constructor
  · rintro ⟨i,h⟩
    change Terminals.pin (endpoint (y i)) v ≠ 0 at h
    cases he : y i with
    | none => rw [he] at h; exact (h rfl).elim
    | some z =>
      obtain ⟨w,s⟩ := z
      rw [he,balancesWithTables_aux_pin_eq] at h
      by_cases hv : v = w
      · exact ⟨s,i,hv.symm ▸ he⟩
      exact (h (by simp [signedUnit,hv])).elim
  rintro ⟨s,i,h⟩
  refine ⟨i,?_⟩
  change Terminals.pin (endpoint (y i)) v ≠ 0
  rw [h,balancesWithTables_aux_pin_eq]
  simp [signedUnit]

variable (y : Fin t → Placement n)

private def links := univ.filter fun p : Fin n × Fin n ↦ ∃ j, touch (y j) p.1 ∧ touch (y j) p.2

private theorem balancesWithTables_aux_rev {v w : Fin n} (h : CanReach (links y) v w) :
    CanReach (links y) w v := by
  unfold CanReach at *
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨j,hv,hw⟩ := (mem_filter.mp e).2
    exact ih.head (mem_filter.mpr ⟨mem_univ _,j,hw,hv⟩)

private def top (v : Fin n) := pick (show ∃ w, CanReach (links y) v w from ⟨v,.refl⟩)

private def owner (v : Fin n) := (top y v).succ

private theorem balancesWithTables_aux_top (v : Fin n) : CanReach (links y) v (top y v) :=
  pick_spec (show ∃ w, CanReach (links y) v w from ⟨v,.refl⟩)

private theorem balancesWithTables_aux_same {v w : Fin n} (e : owner y v = owner y w) :
    CanReach (links y) v w := by
  have h := balancesWithTables_aux_top y v
  rw [show top y v = top y w from Fin.succ_injective _ e] at h
  exact h.trans (balancesWithTables_aux_rev y (balancesWithTables_aux_top y w))

private theorem balancesWithTables_aux_owner (j : Fin t) {v w : Fin n}
    (hv : touch (y j) v) (hw : touch (y j) w) : owner y v = owner y w := by
  have le {v w} (hv : touch (y j) v) (hw : touch (y j) w) : top y v ≤ top y w := by
    refine le_pick _ ((balancesWithTables_aux_top y v).head ?_)
    exact mem_filter.mpr ⟨mem_univ _,j,hw,hv⟩
  exact congrArg Fin.succ (le_antisymm (le hv hw) (le hw hv))

private def site (j : Fin t) := pick (show ∃ p : Fin (n+1),
  p = 0 ∨ ∃ v, touch (y j) v ∧ owner y v = p from ⟨0,Or.inl rfl⟩)

private theorem balancesWithTables_aux_site (j : Fin t) (i : Fin 3) (v : Fin n) (a : Bool)
    (e : path (y j) i = some (v,a)) : owner y v = site y j := by
  obtain ⟨s,h,_⟩ := balancesWithTables_aux_end e
  have hv : touch (y j) v := ⟨s,i,h⟩
  have hsite : site y j = 0 ∨ ∃ w, touch (y j) w ∧ owner y w = site y j :=
    pick_spec (show ∃ p : Fin (n+1), p = 0 ∨ ∃ v, touch (y j) v ∧ owner y v = p from
      ⟨0,Or.inl rfl⟩)
  rcases hsite with hz|⟨w,hw,eq⟩
  · have le : owner y v ≤ site y j := le_pick _ (Or.inr ⟨v,hv,rfl⟩)
    exact le_antisymm le (hz.trans_le (Fin.zero_le _))
  exact (balancesWithTables_aux_owner y j hv hw).trans eq

private abbrev graph := linkGraph (0 : Matrix (Fin 0) (Fin n) ℤ) y

private theorem balancesWithTables_aux_link (j : Fin t) {v w : Fin n} {s u : ℤˣ}
    (hv : some (v,s) ∈ Set.range (y j)) (hw : some (w,u) ∈ Set.range (y j)) (ne : v ≠ w) :
    ∃ a, (graph y).Joins a v w ∧ (graph y).σ a = s * u := by
  have fwd {v w : Fin n} {s u : ℤˣ} (hv : some (v,s) ∈ Set.range (y j))
      (hw : some (w,u) ∈ Set.range (y j)) (lt : v < w) :
      ∃ a, (graph y).Joins a v w ∧ (graph y).σ a = s * u := by
    let a : Link n 0 t := ⟨.inr j,v,w,s,-u⟩
    have ha : IsLink 0 y a := ⟨lt,hv,by simpa [a] using hw⟩
    refine ⟨⟨a,ha⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
    change -(s * -u) = _
    rw [mul_neg,neg_neg]
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact fwd hv hw lt
  obtain ⟨a,h,e⟩ := fwd hw hv gt
  exact ⟨a,Or.symm h,e.trans (mul_comm ..)⟩

private theorem balancesWithTables_aux_connected {v w : Fin n} (same : owner y v = owner y w) :
    Relation.ReflTransGen (fun v w ↦ ∃ a, (graph y).Joins a v w) v w := by
  have h := balancesWithTables_aux_same y same
  clear same
  unfold CanReach at h
  induction h with
  | refl => exact .refl
  | @tail u w _ e ih =>
    by_cases ne : u = w
    · exact ne ▸ ih
    obtain ⟨j,⟨s,hv⟩,⟨a,hw⟩⟩ := (mem_filter.mp e).2
    obtain ⟨b,hb,_⟩ := balancesWithTables_aux_link y j hv hw ne
    exact ih.tail ⟨b,hb⟩

private theorem balancesWithTables_aux_colors (x z s u : ℤˣ) (e : s * u = x * z) :
    (decide (x = 1) == decide (s = 1)) = (decide (z = 1) == decide (u = 1)) := by
  rcases Int.units_eq_one_or x with rfl|rfl <;>
    rcases Int.units_eq_one_or z with rfl|rfl <;>
    rcases Int.units_eq_one_or s with rfl|rfl <;>
    rcases Int.units_eq_one_or u with rfl|rfl <;> revert e <;> decide

omit [AddCommGroup G] in
private theorem balancesWithTables_aux_obstruction (C : Fin t → TraceTable G)
    (placed : ∀ j, Placed (y j) (C j)) (p : Fin (n+1)) (J : Fin m → Fin t)
    (grouped : ∀ j, site y (J j) = p) (S : Finset (Fin n))
    (bad : ¬ Tables.balance (fun j ↦ path (y (J j))) S) :
    ∃ Z : (graph y).Cycle, Z.Unbalanced ∧ Set.range Z.vertex ⊆ {v | v ∈ S ∧ owner y v = p} := by
  let _ : Finite ℤˣ := Finite.of_injective (fun a ↦ decide (a = (1 : ℤˣ))) (by
    intro a b h
    rcases Int.units_eq_one_or a with rfl|rfl <;>
      rcases Int.units_eq_one_or b with rfl|rfl <;> first | rfl | (revert h; decide))
  let _ : Finite (Link n 0 t) :=
    Finite.of_injective (fun a ↦ (a.source,a.u,a.v,a.a,a.b)) (by
      rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ eq
      simpa only [Prod.mk.injEq,Link.mk.injEq] using eq)
  let _ : Fintype {a // IsLink (0 : Matrix (Fin 0) (Fin n) ℤ) y a} := Fintype.ofFinite _
  let L : Cut.PortGraph _ _ Empty (ZMod 2) :=
    ⟨graph y,fun a ↦ a.property.1.ne,Empty.elim,Empty.elim,∅,0,0⟩
  let X := {v | v ∈ S ∧ owner y v = p}
  by_contra no
  -- Lemma I.2 gives a compatible signing in the absence of an unbalanced cycle.
  obtain ⟨σ,sign⟩ := (Cut.unbalancedClosedWalks L).2.1 X no
  refine bad ⟨fun v ↦ if hv : v ∈ X then decide (σ ⟨v,hv⟩ = 1) else false,?_⟩
  intro j k l v a w b ev ew hv hw
  have vx : v ∈ X := ⟨hv,(balancesWithTables_aux_site y (J j) k v a ev).trans (grouped j)⟩
  have wx : w ∈ X := ⟨hw,(balancesWithTables_aux_site y (J j) l w b ew).trans (grouped j)⟩
  obtain ⟨s,hs,rfl⟩ := balancesWithTables_aux_end (u := y (J j) k) ev
  obtain ⟨u,hu,rfl⟩ := balancesWithTables_aux_end (u := y (J j) l) ew
  simp only [vx,wx,dite_true]
  by_cases ne : v = w
  · subst w
    have e := (placed (J j)).1 k l v s u hs hu
    subst l
    rw [show s = u by simpa using hs.symm.trans hu]
  obtain ⟨edge,h,he⟩ := balancesWithTables_aux_link y (J j) ⟨k,hs⟩ ⟨l,hu⟩ ne
  exact balancesWithTables_aux_colors _ _ _ _ (he.symm.trans (sign edge ⟨v,vx⟩ ⟨w,wx⟩ h))

omit [AddCommGroup G] in
private theorem balancesWithTables_aux_pack {q : ℕ} (C : Fin t → TraceTable G)
    (placed : ∀ j, Placed (y j) (C j)) (p : Fin (n+1)) (J : Fin m → Fin t)
    (grouped : ∀ j, site y (J j) = p) (bound : ComponentPacking (graph y) q) :
    Tables.pack (fun j ↦ path (y (J j))) q := by
  intro r B disj bad
  by_contra! h
  let e : Fin (q+1) ↪ Fin r := Fin.castLEEmb h
  choose Z neg sub using fun i ↦ balancesWithTables_aux_obstruction y C placed p J grouped
    (B (e i)) (bad (e i))
  have own (i j) : owner y ((Z i).vertex j) = p := (sub i (Set.mem_range_self j)).2
  refine bound ((Z 0).vertex ⟨0,(Z 0).positive⟩) ⟨Z,fun i ↦ ⟨neg i,fun j ↦
    balancesWithTables_aux_connected y ((own 0 _).trans (own i j).symm)⟩,?_⟩
  intro i j ne
  exact Set.disjoint_left.mpr fun _ hi hj ↦ Finset.disjoint_left.mp (disj (e.injective.ne ne))
    (sub i hi).1 (sub j hj).1

section Programs

open potentialsWithTablesStrong_aux_install

variable {Ω : Type} {E : Env Ω} {N T : Ω → ℕ}
  {Y : ∀ i, Fin (T i) → Placement (N i)}

private theorem balancesWithTables_aux_pin {b : ∀ u, Option (Fin (N u) × ℤˣ)}
    (dim : SP E fun i ↦ .idx (N i))
    (data : SP E fun u ↦ .ofList (fun (v,ε) ↦ .pair (.idx v.val) (.bit (decide (ε = -1))))
      (b u).toList) :
    SP E fun u ↦ .integerVector (Terminals.pin (endpoint (b u))) := by
  refine (data.len.eq (Run.zero E)).branchOn ?_ ?_
  · intro F l
    refine (zeroProgram (dim.pull l)).congr fun i ↦ ?_
    have e : b i.1 = none := by
      have he := i.2
      cases eq : b i.1 <;> simp_all only [Option.toList_none,Option.toList_some,List.length_nil,
        List.length_cons,zero_add,reduceCtorEq]
    rw [e]; rfl
  intro F l
  let k := fun i : {u // ¬ (b u).toList.length = 0} ↦
    (⟨0,Nat.pos_of_ne_zero i.2⟩ : Fin (b i.1).toList.length)
  let val := fun i ↦ (b i.val).toList.get (k i)
  have code := (data.pull l).get (i := k) (Run.zero F)
  refine (potentialsWithTablesStrong_aux_unit (E := F)
    (n' := fun i ↦ N i.val) (v := fun i ↦ (val i).1)
    (s := fun i ↦ (val i).2) (dim.pull l) code.fst code.snd).congr fun i ↦ ?_
  have e : b i.val = some (val i) := by
    have mem : val i ∈ (b i.val).toList := List.get_mem _ _
    simpa using mem
  rw [e,balancesWithTables_aux_pin_eq]

private theorem balancesWithTables_aux_incidence {v : ∀ i, Fin (N i)}
    {j : ∀ i, Fin (T i)}
    (rows : SP E fun i ↦ paths (path ∘ Y i))
    (idx : SP E fun i ↦ .idx (j i).val)
    (vert : SP E fun i ↦ .idx (v i).val) :
    SP E fun i ↦ .bit (decide (touch (Y i (j i)) (v i))) := by
  have row := rows.get (i := j) idx
  refine (row.len.any (R := fun i k ↦ Terminals.pin (path (Y i (j i)) k) (v i) ≠ 0)
    ?_).iff fun _ ↦ balancesWithTables_aux_touch _ _
  intro F l k
  have x := ((row.pull l).get (i := Sigma.snd) k).entry (j := fun i : Steps (fun _ : Ω ↦ 3) ↦ v i.1) (vert.pull l)
  exact (x.eqQ (Run.zeroQ F)).neg.iff fun _ ↦ by simp [pathMatrix]

set_option maxHeartbeats 600000 in
private theorem balancesWithTables_aux_owners
    (dim : SP E fun i ↦ .idx (N i)) (rows : SP E fun i ↦ paths (path ∘ Y i)) :
    SP E fun i ↦ .indices (fun v ↦ (owner (Y i) v).val) := by
  have edges : SP E fun i ↦ (Numbering.fin (N i)).edges (links (Y i)) := by
    refine dim.vec fun F l v ↦ (dim.pull l).vec fun H r w ↦ ?_
    refine ((rows.len.pull (r.trans l)).any
      (R := fun i j ↦ touch (Y i.1.1 j) i.1.2 ∧ touch (Y i.1.1 j) i.2) ?_).congr
      fun i ↦ by simp [links,Numbering.fin]; rfl
    intro W h j
    have P := rows.pull (h.trans (r.trans l))
    exact (balancesWithTables_aux_incidence (E := W) (Y := fun i ↦ Y i.1.1.1)
      (v := fun i ↦ i.1.1.2) (j := Sigma.snd) P j (v.pull (h.trans r))).conj
      (balancesWithTables_aux_incidence (E := W) (Y := fun i ↦ Y i.1.1.1)
        (v := fun i ↦ i.1.2) (j := Sigma.snd) P j (w.pull h))
  refine dim.vec fun F l v ↦ ?_
  have H := (dim.pull l).selectIndex
    (R := fun i : Steps N ↦ CanReach (links (Y i.1)) i.2)
    (fun i ↦ ⟨i.2,Relation.ReflTransGen.refl⟩)
  refine Run.add (H ?_) (Run.const F 1)
  intro H h w
  exact Numbering.canReachCode (E := H) (L := fun i ↦ Numbering.fin (N i.1.1))
    (D := fun i ↦ links (Y i.1.1)) (s := fun i ↦ i.1.2) (t := Sigma.snd)
    (edges.pull (h.trans l)) (v.pull h) w

set_option maxHeartbeats 600000 in
private theorem balancesWithTables_aux_sites
    (rows : SP E fun i ↦ paths (path ∘ Y i))
    (own : SP E fun i ↦ .indices (fun v ↦ (owner (Y i) v).val)) :
    SP E fun i ↦ .indices (fun j ↦ (site (Y i) j).val) := by
  refine rows.len.vec fun F l j ↦ ?_
  have H := ((own.len.pull l).add (Run.const F 1)).selectIndex
    (R := fun i p ↦ p = 0 ∨ ∃ v, touch (Y i.1 i.2) v ∧ owner (Y i.1) v = p)
    (fun _ ↦ ⟨0,Or.inl rfl⟩)
  refine H ?_
  intro H h p
  refine ((p.eq (Run.zero H)).iff (B := fun i ↦ i.2 = 0)
    (fun _ ↦ by simp)).disj ((own.len.pull (h.trans l)).any
      (R := fun i v ↦ touch (Y i.1.1 i.1.2) v ∧ owner (Y i.1.1) v = i.2) ?_)
  intro W r v
  have P := rows.pull (r.trans (h.trans l))
  have key := (own.pull (r.trans (h.trans l))).get (i := Sigma.snd) v
  exact (balancesWithTables_aux_incidence (E := W) (Y := fun i ↦ Y i.1.1.1)
    (j := fun i ↦ i.1.1.2) (v := Sigma.snd) P (j.pull (r.trans h)) v).conj
      ((key.eq (p.pull r)).iff fun _ ↦ Fin.ext_iff.symm)

end Programs
end balancesWithTables_aux_parts

private structure balancesWithTables_aux_instance (q g : ℕ) where
  n : ℕ
  t : ℕ
  L : Labelling.{0} 0
  y : Fin t → Placement n
  C : Fin t → TraceTable L.G
  b : Fin n → ℤ
  order : L.m ≤ g
  tables : ∀ j, IntegralCosts (C j) ∧ (C j).Exchange ∧ Placed (y j) (C j)
  packed : ComponentPacking (balancesWithTables_aux_parts.graph y) q

namespace balancesWithTables_aux_instance

variable {q : ℕ} (I : balancesWithTables_aux_instance q g)

private abbrev source := start (balanceInput I.L.e I.y I.C I.b I.L.r)

private abbrev goal := BalanceReply I.y I.C I.b I.L.r

private abbrev count := ∑ j, (I.C j).size

private abbrev dim := I.n + I.t + I.count

private abbrev ready := ∀ j, 0 < (I.C j).size

private theorem balancesWithTables_aux_order : Fintype.card I.L.G ≤ g := by
  rw [← Fintype.card_congr I.L.e,Fintype.card_fin]
  exact I.order

end balancesWithTables_aux_instance

private structure balancesWithTables_aux_ready (q g : ℕ) extends balancesWithTables_aux_instance q g where
  pos : ∀ j, 0 < (C j).size

namespace balancesWithTables_aux_ready

open TrimodularIP.PriceReduction balancesWithTables_aux_parts

variable {q : ℕ} (I : balancesWithTables_aux_ready q g)

private abbrev base (j : Fin I.t) := (⟨0,I.pos j⟩ : Fin (I.C j).size)

private abbrev X := (j : Fin I.t) → Fin (I.C j).size → ℤ

private abbrev Sel := balancesWithTables_aux_selection I.C

private abbrev serial := finSigmaFinEquiv (n := fun j ↦ (I.C j).size)

private def vector (x : I.X) (i : Fin I.count) := x (I.serial.symm i).1 (I.serial.symm i).2

private def prices : I.X := fun j i ↦ ((I.C j).entry i).c.num

private def F := balancesWithTables_aux_radius (27*g) (I.count+1)

private def M := I.count * I.F + 1

private def compressed := rounded (I.vector I.prices) I.M

private def rate : I.X := fun j i ↦ I.compressed (I.serial ⟨j,i⟩)

private def factor := (I.F.factorial : ℤ)^(27*g)

private def T (j : Fin I.t) :=
  balancesWithTables_aux_menu (I.C j) (I.base j) (fun k ↦ I.factor * I.rate j k)

private theorem balancesWithTables_aux_price (j i) : ((I.C j).entry i).c = I.prices j i := by
  obtain ⟨z,e⟩ := (I.tables j).1 i
  simp [prices,e]

/-- The common cutoff covers both differences of selections and the
bounded coefficients obtained by eliminating the step prices. -/
private theorem balancesWithTables_aux_compare (z : I.X) (small : ∀ j i, |z j i| ≤ I.F) :
    (0 ≤ ∑ j, I.rate j ⬝ᵥ z j) ↔ 0 ≤ ∑ j, I.prices j ⬝ᵥ z j := by
  have ok : 0 ≤ I.compressed ⬝ᵥ I.vector z ↔ 0 ≤ I.vector I.prices ⬝ᵥ I.vector z := by
    by_cases h : 0 < I.count
    · refine (rounded_spec (I.vector I.prices) h (show 0 < I.M from Nat.succ_pos _)).2 _ ?_
      have le : (∑ k, |I.vector z k|) ≤ ∑ _ : Fin I.count, (I.F : ℤ) :=
        sum_le_sum fun _ _ ↦ small _ _
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
      rw [M,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      omega
    have empty : IsEmpty (Fin I.count) := ⟨fun i ↦ h (Fin.pos i)⟩
    simp [dotProduct]
  unfold dotProduct at *
  rw [← Equiv.sum_comp I.serial,← Equiv.sum_comp I.serial
    (fun i ↦ I.vector I.prices i * I.vector z i),Fintype.sum_sigma,Fintype.sum_sigma] at ok
  have inv (u) : I.vector u ∘ I.serial = fun i ↦ u i.1 i.2 := by
    funext a
    dsimp only [Function.comp_apply,vector]
    rw [I.serial.symm_apply_apply]
  have ev (u) (a) : I.vector u (I.serial a) = u a.1 a.2 := congrFun (inv u) a
  simpa only [ev,rate] using ok

private theorem balancesWithTables_aux_menuExchange (j) : (I.T j).Exchange := by
  have le : (I.C j).size ≤ I.count := single_le_sum (f := fun k ↦ (I.C k).size)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  refine balancesWithTables_aux_exchange (I.base j) (I.tables j).2.1
    I.balancesWithTables_aux_order (I.balancesWithTables_aux_price j)
    (le.trans (Nat.le_succ _)) le_rfl ?_
  intro v hv h
  let z : I.X := fun k ↦ if e : k = j then e.symm ▸ v else 0
  have small (k i) : |z k i| ≤ I.F := by
    by_cases e : k = j
    · subst k; simpa [z] using hv i
    simp [z,e]
  have eq (w : I.X) : (∑ k, w k ⬝ᵥ z k) = w j ⬝ᵥ v := by
    rw [sum_eq_single j]
    · simp [z]
    · intro k _ ne; simp [z,ne]
    simp
  rw [← eq I.rate,I.balancesWithTables_aux_compare z small,eq]
  exact h

private def fee (x : I.Sel) := ∑ j, ((I.C j).entry (x j)).c

private theorem balancesWithTables_aux_opt (x y : I.Sel)
    (h : Tables.cost I.T x ≤ Tables.cost I.T y) : I.fee x ≤ I.fee y := by
  let ind := fun (a : I.Sel) ↦ (fun j i ↦ if i = a j then 1 else 0 : I.X)
  let z : I.X := fun j ↦ ind y j - ind x j
  have small (j i) : |z j i| ≤ I.F := by
    have he := balancesWithTables_aux_grow (27*g) (b := I.count+1) (by omega)
    change I.count+1 ≤ I.F at he
    simp only [z,ind,Pi.sub_apply]
    split_ifs <;> norm_num <;> omega
  have eq (w : I.X) :
      (∑ j, w j ⬝ᵥ z j) = (∑ j, w j (y j)) - ∑ j, w j (x j) := by
    simp [z,ind,dotProduct,mul_sub,sum_sub_distrib,mul_ite]
  have cost (u : I.Sel) : Tables.cost I.T u = I.factor * ∑ j, I.rate j (u j) := by
    rw [mul_sum]; rfl
  rw [cost,cost] at h
  have hp : 0 < I.factor := pow_pos (by exact_mod_cast Nat.factorial_pos I.F) _
  have hr := I.balancesWithTables_aux_compare z small
  rw [eq,eq,sub_nonneg,sub_nonneg] at hr
  have ok := hr.mp (le_of_mul_le_mul_left h hp)
  simp only [fee,I.balancesWithTables_aux_price]
  exact_mod_cast ok

private theorem balancesWithTables_aux_span {C : TraceTable G} (ex : C.Exchange)
    (i j : Fin C.size) (k : Fin 3) :
    |((C.entry j).q - (C.entry i).q) k| ≤ 27 * (C.size : ℤ) := by
  obtain ⟨m,z,h,c,a,hz,_,_,valid,zero,good⟩ := balancesWithTables_aux_shrink ex i j
  let _ : DecidableEq (Fin 3 → Fin 3) := Classical.typeDecidableEq _
  let tag := fun l r ↦ (⟨(z l r + 1).toNat,by
    have he := abs_le.mp ((valid l).1.2 r)
    omega⟩ : Fin 3)
  have same (l u) (eq : tag l = tag u) : z l = z u := by
    ext r
    have e : (z l r + 1).toNat = (z u r + 1).toNat := congrArg Fin.val (congrFun eq r)
    have el := abs_le.mp ((valid l).1.2 r)
    have eu := abs_le.mp ((valid u).1.2 r)
    omega
  have freq (t) : (univ.filter fun l ↦ tag l = t).card ≤ C.size := by
    have le := balancesWithTables_aux_freq z tag same zero (fun r ↦ (C.entry r).q)
      i a (fun J ↦ (good J).1) t
    rw [Fintype.card_fin] at le
    exact le
  have count : m ≤ 27 * C.size := by
    have le := sum_le_sum (s := univ) fun t _ ↦ freq t
    have eq := sum_fiberwise univ tag (fun _ ↦ (1 : ℕ))
    simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] at eq
    rw [eq] at le
    simpa [Fintype.card_fun] using le
  rw [← hz,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun l _ ↦ (valid l).1.2 k)).trans ?_)
  simpa using (show (m : ℤ) ≤ 27 * (C.size : ℤ) by exact_mod_cast count)

/-- Translate each table by an actual trace. The original traces may have
large coordinates, but the exchange sublists bound every difference. -/
private def shift := StableBox.balance I.y (fun j ↦ ((I.C j).entry (I.base j)).q)

private def demand := I.b - I.shift

private def bundle : balancesWithTables_aux_bundle where
  n := I.n
  t := I.t
  r := I.n + 1
  L := I.L
  A := path ∘ I.y
  T := I.T
  d := I.demand
  owner := owner I.y
  site := site I.y
  matchEnd := balancesWithTables_aux_site I.y

private theorem balancesWithTables_aux_valid (p : Fin (I.n+1)) :
    Tables.Valid (I.bundle.path p) (I.bundle.menusAt p) q := by
  let J := I.bundle.tab p
  refine ⟨fun j ↦ I.pos (J j),fun j ↦ I.balancesWithTables_aux_menuExchange (J j),?_,?_,
    balancesWithTables_aux_pack I.y I.C (fun j ↦ (I.tables j).2.2) p J
      (I.bundle.balancesWithTables_aux_at p) I.packed⟩
  · intro j k l v a b ev ew
    obtain ⟨s,hs,_⟩ := balancesWithTables_aux_end (u := I.y (J j) k) ev
    obtain ⟨u,hu,_⟩ := balancesWithTables_aux_end (u := I.y (J j) l) ew
    exact (I.tables (J j)).2.2.1 k l v s u hs hu
  intro j k hk i
  have h : I.y (J j) k = none := Option.map_eq_none_iff.mp hk
  have e := (I.tables (J j)).2.2.2 k h
  change ((I.C (J j)).entry i).q k - ((I.C (J j)).entry (I.base (J j))).q k = 0
  exact sub_eq_zero.mpr ((e i).trans (e _).symm)

private theorem balancesWithTables_aux_trace (y : Fin t → Placement n) (z : Fin t → Triple) :
    StableBox.balance y z = ∑ j, emit (path (y j)) (z j) := by
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  simp only [path,Function.comp_apply]
  cases h : y j k with
  | none => exact (smul_zero (z j k)).symm
  | some u => rw [balancesWithTables_aux_pin_eq]

private theorem balancesWithTables_aux_feas (x : I.Sel) :
    Tables.total I.bundle.A I.T x = I.demand ↔
      StableBox.balance I.y (fun j ↦ ((I.C j).entry (x j)).q) = I.b := by
  have eq : Tables.total I.bundle.A I.T x =
      StableBox.balance I.y (fun j ↦ ((I.C j).entry (x j)).q) - I.shift := by
    rw [shift,balancesWithTables_aux_trace,balancesWithTables_aux_trace]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold emit
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    exact sub_smul (((I.C j).entry (x j)).q k) (((I.C j).entry (I.base j)).q k)
      (Terminals.pin (path (I.y j) k))
  rw [eq,demand]
  exact sub_left_inj

private def limit := I.t * (3 * (27 * I.count))

private def fits := ∀ v, |I.demand v| ≤ (I.limit : ℤ)

private theorem balancesWithTables_aux_fits (x : I.Sel)
    (h : StableBox.balance I.y (fun j ↦ ((I.C j).entry (x j)).q) = I.b) : I.fits := by
  intro v
  rw [← (I.balancesWithTables_aux_feas x).mpr h]
  change |(Tables.total (path ∘ I.y) I.T x) v| ≤ _
  simp only [Tables.total,emit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have bound (j k) : |(I.T j).q (x j) k * Terminals.pin ((path ∘ I.y) j k) v| ≤
      27 * (I.count : ℤ) := by
    have hl : (I.C j).size ≤ I.count := single_le_sum (f := fun j ↦ (I.C j).size)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    have hb : |(I.T j).q (x j) k| ≤ 27 * ((I.C j).size : ℤ) :=
      balancesWithTables_aux_span (I.tables j).2.1 (I.base j) (x j) k
    have hp : |Terminals.pin ((path ∘ I.y) j k) v| ≤ 1 := by
      cases (path ∘ I.y) j k with
      | none => change |(0 : ℤ)| ≤ 1; simp
      | some a => simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]; split_ifs <;> simp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans (by omega)
  apply le_trans (abs_sum_le_sum_abs ..)
  refine (sum_le_sum (fun j _ ↦ (abs_sum_le_sum_abs (fun k ↦ (I.T j).q (x j) k * Terminals.pin ((path ∘ I.y) j k) v) univ).trans
    (sum_le_sum fun k _ ↦ bound j k))).trans ?_
  simp [limit]

/-- Failure of the per-label search excludes in particular the neighborhood
of an unlabeled optimum. Lemma 12.4 then certifies infeasibility. -/
private theorem balancesWithTables_aux_recover (out : Value) (res : I.bundle.result out) :
    I.goal out := by
  rcases res with ⟨eq,no⟩|⟨x,eq,hx,hr,opt⟩
  · apply balancesWithTables_aux_restore I.y I.C I.b I.L.r out
      I.balancesWithTables_aux_order I.tables
    let A := fun x : I.Sel ↦ StableBox.balance I.y (fun j ↦ ((I.C j).entry (x j)).q) = I.b
    by_cases h : ∃ x, A x
    · obtain ⟨x,hx⟩ := h
      obtain ⟨u,hu,le⟩ := exists_min_image (univ.filter A) I.fee
        ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      refine Or.inr ⟨u,(mem_filter.mp hu).2,fun k hk ↦ le k (mem_filter.mpr ⟨mem_univ _,hk⟩),
        Or.inl ⟨eq,fun k hk ↦ ?_⟩⟩
      exact no k ((I.balancesWithTables_aux_feas k).mpr hk.1) hk.2.1
    exact Or.inl ⟨eq,not_exists.mp h⟩
  refine Or.inr ⟨x,eq,⟨(I.balancesWithTables_aux_feas x).mp hx,hr⟩,?_⟩
  exact fun y hy ↦ I.balancesWithTables_aux_opt x y
    (opt y ((I.balancesWithTables_aux_feas y).mpr hy.1) hy.2)

section Encoding

open potentialsWithTablesStrong_aux_install

variable {Ω : Type} {E : Env Ω} {U : Ω → balancesWithTables_aux_ready q g}

private theorem balancesWithTables_aux_sizes (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ .indices (fun j ↦ ((U i).C j).size) := by
  have a := arg.snd.snd.fst
  exact a.len.vec fun _ l j ↦ ((a.pull l).get (i := Sigma.snd) j).snd.len

private theorem balancesWithTables_aux_boundCode (k : ℕ) {n : Ω → ℕ}
    (arg : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .idx (balancesWithTables_aux_radius k (n i)) := by
  induction k with
  | zero => exact arg
  | succ _ ih => exact ((Run.const E 2).mul ih).mul ih

private theorem balancesWithTables_aux_FCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ .idx (U i).F :=
  balancesWithTables_aux_boundCode (27*g)
    ((balancesWithTables_aux_sizes (U := U) arg).sumIdxArray.add (Run.const E 1))

private theorem balancesWithTables_aux_pricesCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ .integerVector ((U i).vector (U i).prices) := by
  have lengths := balancesWithTables_aux_sizes (U := U) arg
  refine lengths.sumIdxArray.vector fun H l i ↦ ?_
  obtain ⟨j,k⟩ := potentialsWithTablesStrong_aux_unflatten (E := H) (i := Sigma.snd) (lengths.pull l) i
  let entry := fun u : Steps (fun i ↦ (U i).count) ↦ (U u.1).serial.symm u.2
  have table := (arg.snd.snd.fst.pull l).get (i := fun u ↦ (entry u).1) j
  have price := (table.snd.get (i := fun u ↦ (entry u).2) k).snd.snd
  exact price.congr fun u ↦ congrArg Value.rat ((U u.1).balancesWithTables_aux_price _ _)

private theorem balancesWithTables_aux_roundCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ .integerVector (U i).compressed := by
  have prices := balancesWithTables_aux_pricesCode (U := U) arg
  have cutoff := (prices.len.mul (balancesWithTables_aux_FCode (U := U) arg)).add (Run.const E 1)
  refine ((Run.zero E).lt prices.len).branchOn ?_ ?_
  · intro H l
    exact roundCode (prices.pull l) (cutoff.pull l) (fun i ↦ i.2) (fun _ ↦ Nat.succ_pos _)
  intro H l
  refine (prices.pull l).congr fun i ↦ ?_
  exact congrArg Value.integerVector (funext fun j ↦ (i.2 (Fin.pos j)).elim)

private theorem balancesWithTables_aux_menusCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ menus (U i).T (U i).L.e := by
  have lengths := balancesWithTables_aux_sizes (U := U) arg
  have costs := balancesWithTables_aux_roundCode (U := U) arg
  have fact := TrimodularIP.UnitBox.Recovery.cramerFactorialCode
    (balancesWithTables_aux_FCode (U := U) arg)
  have factor := fact.powQ (Run.const E (27*g))
  refine lengths.len.vec fun H l j ↦ ?_
  have table := ((arg.snd.snd.fst.pull l).get (i := Sigma.snd) j).snd
  have b := table.get (i := fun i ↦ (U i.1).base i.2) (Run.zero H)
  refine table.len.vec fun W r k ↦ ?_
  have item := (table.pull r).get (i := Sigma.snd) k
  have key := potentialsWithTablesStrong_aux_flatIndex (E := W) (lengths.pull (r.trans l))
    (j := fun i ↦ i.1.2) (k := Sigma.snd) (j.pull r) k
  refine (potentialsWithTablesStrong_aux_subtract item.fst (b.fst.pull r)).both
    (item.snd.fst.both (Q := fun _ _ ↦ True) ?_)
  have val := Run.entry (E := W) (costs.pull (r.trans l))
    (j := fun i ↦ (U i.1.1).serial ⟨i.1.2,i.2⟩) key
  exact ((factor.pull (r.trans l)).mulQ val).congr fun i ↦ by
    simp [T,balancesWithTables_aux_menu,balancesWithTables_aux_ready.factor,rate]

private theorem balancesWithTables_aux_pathsCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ paths (path ∘ (U i).y) := by
  have a := arg.snd.snd.fst
  have dim := arg.snd.snd.snd.fst.len
  refine a.len.vec fun H l j ↦ (Run.const H 3).vec fun W r k ↦ ?_
  have d := ((a.pull l).get (i := Sigma.snd) j).fst
  exact balancesWithTables_aux_pin (E := W) (dim.pull (r.trans l))
    ((d.pull r).get (i := Sigma.snd) k)

private theorem balancesWithTables_aux_shiftCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ .integerVector (U i).shift := by
  have a := arg.snd.snd.fst
  have dim := arg.snd.snd.snd.fst.len
  have rows := balancesWithTables_aux_pathsCode (U := U) arg
  refine dim.vector fun H l v ↦ ?_
  simp only [shift,balancesWithTables_aux_trace,emit,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Int.cast_sum,Int.cast_mul]
  refine (a.len.pull l).sumQ fun W r j ↦ ?_
  have site := (rows.pull (r.trans l)).get (i := Sigma.snd) j
  have table := ((a.pull (r.trans l)).get (i := Sigma.snd) j).snd
  have b := table.get (i := fun i ↦ (U i.1.1).base i.2) (Run.zero W)
  refine (Run.const W 3).sumQ fun D d k ↦ ?_
  have c := (b.fst.pull d).entry (E := D) (j := Sigma.snd) k
  have pin := (site.pull d).get (i := Sigma.snd) k
  exact c.mulQ (pin.entry (E := D) (j := fun i ↦ i.1.1.2) (v.pull (d.trans r)))

private theorem balancesWithTables_aux_demandCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ .integerVector (U i).demand :=
  potentialsWithTablesStrong_aux_subtract arg.snd.snd.snd.fst
    (balancesWithTables_aux_shiftCode (U := U) arg)

private theorem balancesWithTables_aux_testCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ .bit (decide (U i).fits) := by
  have dem := balancesWithTables_aux_demandCode (U := U) arg
  have lengths := balancesWithTables_aux_sizes (U := U) arg
  have lim := lengths.len.mul ((Run.const E 3).mul ((Run.const E 27).mul lengths.sumIdxArray))
  refine (dem.len.all (R := fun i v ↦ |(U i).demand v| ≤ ((U i).limit : ℤ)) ?_).congr
    fun i ↦ by by_cases e : (U i).fits <;> simp [show (∀ v, |(U i).demand v| ≤ ((U i).limit : ℤ)) = (U i).fits from rfl,e]
  intro H l v
  have x := (dem.pull l).entry (E := H) (j := Sigma.snd) v
  exact (x.absQ.leQ (lim.castQ.pull l)).iff fun i ↦ by
    change |((U i.1).demand i.2 : ℚ)| ≤ ((U i.1).limit : ℚ) ↔ _
    exact_mod_cast Iff.rfl

private theorem balancesWithTables_aux_tabCode {B : Ω → balancesWithTables_aux_bundle}
    (sites : SP E fun i ↦ .indices (fun j ↦ ((B i).site j).val))
    {p : ∀ i, Fin (B i).r} (hp : SP E fun i ↦ .idx (p i).val) :
    SP E fun i ↦ .indices fun j ↦ ((B i).tab (p i) j).val := by
  have mask : SP E fun i ↦ .mask ((B i).members (p i)) := by
    refine sites.len.mask fun H l j ↦ ?_
    have key := (sites.pull l).get (i := Sigma.snd) j
    exact (key.eq (hp.pull l)).iff fun _ ↦ by simp [balancesWithTables_aux_bundle.members,Fin.ext_iff]
  exact mask.orderedIndices fun _ ↦ rfl

private theorem balancesWithTables_aux_slotsCode {B : Ω → balancesWithTables_aux_bundle}
    (sites : SP E fun i ↦ .indices (fun j ↦ ((B i).site j).val)) :
    SP E fun i ↦ .vec (B i).t fun j ↦ .pair (.idx ((B i).site j).val)
      (.idx ((B i).slot j).val) := by
  refine sites.len.vec fun H l j ↦ ?_
  have key := (sites.pull l).get (i := Sigma.snd) j
  have tabs := balancesWithTables_aux_tabCode (E := H) (B := fun i ↦ B i.1)
    (p := fun i ↦ (B i.1).site i.2) (sites.pull l) key
  refine key.both (Q := fun _ _ ↦ True) ?_
  let R := fun i : Steps (fun i ↦ (B i).t) ↦ fun k ↦
    (B i.1).tab ((B i.1).site i.2) k = i.2
  have hit (i) : ∃ k, R i k := ⟨_,(B i.1).balancesWithTables_aux_tab_slot i.2⟩
  refine (tabs.len.selectIndex (R := R) hit ?_).congr fun i ↦ ?_
  · intro W r k
    exact ((tabs.pull r).get (i := Sigma.snd) k).eqFin (j.pull r)
  rw [show pick (hit i) = (B i.1).slot i.2 from
    ((B i.1).tab _).injective ((pick_spec (hit i)).trans
      ((B i.1).balancesWithTables_aux_tab_slot i.2).symm)]

end Encoding

section Code

variable {Ω : Type} {E : Env Ω} {U : Ω → balancesWithTables_aux_ready q g}

private theorem balancesWithTables_aux_partsCode {B : Ω → balancesWithTables_aux_bundle}
    (r : SP E fun i ↦ .idx (B i).r)
    (sites : SP E fun i ↦ .indices (fun j ↦ ((B i).site j).val))
    (owners : SP E fun i ↦ .indices (fun v ↦ ((B i).owner v).val))
    (rows : SP E fun i ↦ paths (B i).A)
    (data : SP E fun i ↦ menus (B i).T (B i).L.e)
    (dem : SP E fun i ↦ .integerVector (B i).d) :
    SP E fun i ↦ .vec (B i).r (B i).partData := by
  refine r.vec fun F l p ↦ ?_
  have tab := balancesWithTables_aux_tabCode (E := F) (B := fun i ↦ B i.1)
    (p := Sigma.snd) (sites.pull l) p
  have a : SP F fun i ↦ paths ((B i.1).path i.2) := by
    refine tab.len.vec fun H h j ↦ ?_
    exact (rows.pull (h.trans l)).get (i := fun i ↦ (B i.1.1).tab i.1.2 i.2)
      ((tab.pull h).get (i := Sigma.snd) j)
  have b : SP F fun i ↦ menus ((B i.1).menusAt i.2) (B i.1).L.e := by
    refine tab.len.vec fun H h j ↦ ?_
    exact (data.pull (h.trans l)).get (i := fun i ↦ (B i.1.1).tab i.1.2 i.2)
      ((tab.pull h).get (i := Sigma.snd) j)
  refine a.both (b.both (Q := fun _ _ ↦ True) ?_)
  refine (dem.len.pull l).vector fun H h v ↦ ?_
  have site := (owners.pull (h.trans l)).get (i := Sigma.snd) v
  have d := (dem.pull (h.trans l)).entry (E := H) (j := Sigma.snd) v
  exact ((site.eq (p.pull h)).iteQ d (Run.zeroQ H)).congr fun _ ↦ by
    simp [balancesWithTables_aux_bundle.load,Fin.ext_iff]

private theorem balancesWithTables_aux_inputCode (arg : SP E fun i ↦ (U i).source) :
    SP E fun i ↦ (U i).bundle.input := by
  have dim := arg.snd.snd.snd.fst.len
  have a := balancesWithTables_aux_pathsCode (U := U) arg
  have b := balancesWithTables_aux_menusCode (U := U) arg
  have d := balancesWithTables_aux_demandCode (U := U) arg
  have owners := balancesWithTables_aux_owners (Y := fun i ↦ (U i).y) dim a
  have sites := balancesWithTables_aux_sites (Y := fun i ↦ (U i).y) a owners
  have parts := balancesWithTables_aux_partsCode (B := fun i ↦ (U i).bundle)
    (dim.add (Run.const E 1)) sites owners a b d
  have slots := balancesWithTables_aux_slotsCode (B := fun i ↦ (U i).bundle) sites
  have lab : SP E fun i ↦ (U i).L.input := by
    refine arg.snd.fst.both (Run.both (P := fun _ _ ↦ True) ?_ arg.snd.snd.snd.snd)
    refine (Run.zero E).vec fun H _ _ ↦ (Run.zero H).congr fun i ↦ ?_
    exact Fin.elim0 i.2
  exact arg.fst.both (lab.both (parts.both slots))

end Code
open RationalTape OAI.Optimization.LinearProgramming.Lattice

private def digits := 27*g * (I.F * I.F + 1) + 1 + radixWidth I.count I.M * I.count

private def budget := I.digits + 27 * I.count + I.limit + 3

private theorem balancesWithTables_aux_cbits (j i) :
    ((I.T j).c i).natAbs.size ≤ I.digits := by
  have hn : 0 < I.count := (I.pos j).trans_le (single_le_sum
    (f := fun k ↦ (I.C k).size) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
  have rate : (I.rate j i).natAbs.size ≤ radixWidth I.count I.M * I.count :=
    Nat.size_le.mpr ((rounded_spec (I.vector I.prices) hn
      (show 0 < I.M from Nat.succ_pos _)).1 (I.serial ⟨j,i⟩))
  have fac : I.F.factorial.size ≤ I.F * I.F + 1 :=
    (Nat.size_factorial_le _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.size_le_self _)) _)
  change (I.factor * I.rate j i).natAbs.size ≤ _
  rw [Int.natAbs_mul,factor,Int.natAbs_pow,Int.natAbs_natCast]
  exact (Nat.size_mul_le _ _).trans (Nat.add_le_add ((Nat.size_pow_le _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ fac) _)) rate)

private theorem balancesWithTables_aux_bits {x : ℤ} {d : ℕ} (h : |x| ≤ (d : ℤ)) :
    ratSize (x : ℚ) ≤ d + 3 := by
  rw [← Int.natCast_natAbs] at h
  have le := Nat.size_le_self x.natAbs
  simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
  omega

private theorem balancesWithTables_aux_width (fits : I.fits) :
    I.bundle.input.width ≤ I.budget := by
  have min : 3 ≤ I.budget := Nat.le_add_left ..
  have seed : (Value.pair (.idx 1) (.rat 1)).width ≤ 3 := by decide
  have lab : I.L.input.width = 0 := by
    simp [Labelling.input,Value.width,Value.fixedTable,Value.groupIndex,Value.labels]
  have pin (j k v) : ratSize ((Terminals.pin (path (I.y j) k) v : ℤ) : ℚ) ≤ I.budget := by
    apply le_trans _ min
    cases path (I.y j) k with
    | none => change ratSize ((0 : ℤ) : ℚ) ≤ 3; decide
    | some a =>
      simp only [Terminals.pin,Gain.Reading.unit,Stable.Box.act]
      split_ifs <;> decide
  have menu (j i) : ratSize (((I.T j).c i : ℤ) : ℚ) ≤ I.budget := by
    have h := I.balancesWithTables_aux_cbits j i
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide,budget]
    omega
  have trace (j i k) : ratSize (((I.T j).q i k : ℤ) : ℚ) ≤ I.budget := by
    have le : (I.C j).size ≤ I.count := single_le_sum (f := fun k ↦ (I.C k).size)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    have h : |(I.T j).q i k| ≤ 27 * ((I.C j).size : ℤ) :=
      balancesWithTables_aux_span (I.tables j).2.1 (I.base j) i k
    apply le_trans (balancesWithTables_aux_bits (d := 27*I.count) (by rw [Nat.cast_mul]; norm_num; exact h.trans (by exact_mod_cast Nat.mul_le_mul_left _ le)))
    unfold budget; omega
  have load (p v) : ratSize ((I.bundle.load p v : ℤ) : ℚ) ≤ I.budget := by
    have le : |I.bundle.load p v| ≤ (I.limit : ℤ) := by
      unfold balancesWithTables_aux_bundle.load
      split
      · exact fits v
      simp
    exact (balancesWithTables_aux_bits le).trans (by unfold budget; omega)
  refine max_le (seed.trans min) (max_le (lab.trans_le (Nat.zero_le _)) (max_le ?_ ?_))
  · refine Finset.sup_le fun p _ ↦ max_le ?_ (max_le ?_ (Value.rats_width (load p)))
    · refine Finset.sup_le fun j _ ↦ Finset.sup_le fun k _ ↦ Value.rats_width ?_
      exact pin (I.bundle.tab p j) k
    refine Finset.sup_le fun j _ ↦ Finset.sup_le fun i _ ↦ max_le (Value.rats_width ?_) (max_le
      (Nat.zero_le _) (menu (I.bundle.tab p j) i))
    exact trace (I.bundle.tab p j) i
  exact Finset.sup_le fun _ _ ↦ max_le (Nat.zero_le _) (Nat.zero_le _)

private theorem balancesWithTables_aux_costTime {Ω : Type} {E : Env Ω}
    {U : Ω → balancesWithTables_aux_ready q g} (arg : Act E fun i ↦ (U i).source) :
    Time E.N fun i ↦ (U i).budget := by
  have lengths : Act E (fun i ↦ .indices (fun j ↦ ((U i).C j).size)) :=
    mapAct arg.fst arg fun _ a ↦ balancesWithTables_aux_sizes (U := U) a
  have t : Time E.N (fun i ↦ (U i).t) := indexBound lengths.len
  have n : Time E.N (fun i ↦ (U i).count) :=
    indexBound (mapAct arg.fst lengths fun _ a ↦ a.sumIdxArray)
  have f : Time E.N (fun i ↦ (U i).F) :=
    indexBound (mapAct arg.fst arg fun _ a ↦ balancesWithTables_aux_FCode (U := U) a)
  have w := radixTime n ((n.mul f).add (.const 1))
  have d := (((Small.const (27*g)).mul ((f.mul f).add (.const 1))).add (.const 1)).add w
  have m := (Small.const 27).mul n
  exact ((d.add m).add (t.mul ((Small.const 3).mul m))).add (.const 3)

/-- Charge the bit-time solver on the translated and compressed data.
The demand check handles infeasibility before any such call. -/
private theorem balancesWithTables_aux_run {Ω : Type} {E : Env Ω}
    (U : Ω → balancesWithTables_aux_ready q g) (arg : Act E fun i ↦ (U i).source) :
    Computes E fun i ↦ (U i).goal := by
  let active := fun i ↦ (U i).fits
  have test : Act E (fun i ↦ .bit (decide (active i))) :=
    mapAct arg.fst arg fun _ a ↦ balancesWithTables_aux_testCode (U := U) a
  refine branchAct (C := active) test ?_ ?_
  · let V := fun i : {i // active i} ↦ U i.1
    let B := fun i ↦ (V i).bundle
    have a := actOn arg active
    have inp : Act (E.on active) fun i ↦ (B i).input :=
      mapAct a.fst a fun _ h ↦ balancesWithTables_aux_inputCode (U := V) h
    have time : Time (E.on active).N (fun i ↦ TrimodularIP.Margin.size (B i).input) :=
      (wordBound inp).add ((balancesWithTables_aux_costTime (U := V) a).mono
        fun i ↦ (V i).balancesWithTables_aux_width i.2)
    obtain ⟨p,d,e,run⟩ := balancesWithTables_aux_bundle.balancesWithTables_aux_solve B
      (q := q) (g := g) (fun i ↦ (V i).order) (fun i ↦ (V i).balancesWithTables_aux_valid)
    obtain ⟨z,hz,ok⟩ := subroutine inp time run
    exact ⟨z,hz,fun i ↦ (V i).balancesWithTables_aux_recover (z i) (ok i)⟩
  have a := actOn arg (fun i ↦ ¬ active i)
  refine ⟨fun _ ↦ .pair (.bit false) (.bit false),
    mapAct a.fst a fun D _ ↦ (Run.no D).both (Run.no D),fun i ↦ Or.inl ⟨rfl,?_⟩⟩
  rintro ⟨x,hx,_⟩
  exact i.2 ((U i.1).balancesWithTables_aux_fits x hx)

end balancesWithTables_aux_ready

namespace balancesWithTables_aux_instance

variable {q : ℕ} {Ω : Type} (U : Ω → balancesWithTables_aux_instance q g)

private theorem balancesWithTables_aux_words :
    Time (fun i ↦ (U i).dim) (fun i ↦ (U i).source.words) := by
  let N := fun i ↦ (U i).dim
  have n : Time N (fun i ↦ (U i).n) := Small.base.mono fun i ↦ by unfold N dim; omega
  have t : Time N (fun i ↦ (U i).t) := Small.base.mono fun i ↦ by unfold N dim; omega
  have m : Time N (fun i ↦ (U i).L.m) := (Small.const g).mono fun i ↦ (U i).order
  have total : Time N (fun i ↦ (U i).count) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have cell (i) (a : (U i).L.G) : (Value.groupIndex (U i).L.e a).words ≤ (U i).L.m :=
    ((U i).L.e.symm a).isLt
  have table : Time N fun i ↦ (Value.fixedTable (U i).L.e).words := by
    refine (((m.mul (((m.mul m).add m).add (.const 1))).add m).add (.const 1)).mono fun i ↦ ?_
    simp only [Value.fixedTable,Value.words]
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    refine (sum_le_sum (g := fun _ ↦ (U i).L.m * (U i).L.m + (U i).L.m + 1)
      (fun j _ ↦ ?_)).trans (by simp)
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    simpa only [Value.groupIndex,Value.words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      using sum_le_sum (s := univ) fun k _ ↦ cell i ((U i).L.e j + (U i).L.e k)
  let r := fun i ↦ (U i).t
  have site : Time (fun i : Steps r ↦ N i.1) (fun i ↦ (placementInput ((U i.1).y i.2)).words) :=
    (((((Small.const 3).mul (n.add (.const 5))).add (.const 3)).add (.const 1)).pull
      Sigma.fst).mono fun _ ↦ potentialsWithTablesStrong_aux_placement _
  have cnt : Time (fun i : Steps r ↦ N i.1) (fun i ↦ ((U i.1).C i.2).size) :=
    (total.pull Sigma.fst).mono fun i ↦ single_le_sum (f := fun j ↦ ((U i.1).C j).size)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i.2)
  have entry := ((Small.const (3+3+1)).add (((m.pull (Sigma.fst : Steps r → Ω)).add
    (.const 1)).add (.const 1))).add (.const 1)
  have fields := (site.add (((cnt.mul entry).add cnt).add (.const 1))).add (.const 1)
  have rows := (Small.sum (f := fun i j ↦ (placementInput ((U i).y j)).words +
    (((U i).C j).size * (3+3+1+((U i).L.m+1+1)+1) + ((U i).C j).size + 1) + 1)
      fields t)
  have vec := (n.add n).add (.const 1)
  have cost := (vec.add m).add (.const 1)
  have rest := ((((rows.add t).add (.const 1)).add cost).add (.const 1))
  refine (((Small.const (1+1+1+1)).add ((table.add rest).add (.const 1))).add
    (.const 1)).mono fun i ↦ ?_
  simp only [source,start,balanceInput,Value.words,Value.integerVector,Value.rats_words]
  have target := cell i (U i).L.r
  gcongr with j hj
  · refine (sum_le_sum (g := fun _ ↦ 3+3+1+((U i).L.m+1+1)+1) (fun k _ ↦ ?_)).trans
      (by simp)
    gcongr
    exact cell i _

private theorem balancesWithTables_aux_compute {E : Env Ω}
    (arg : Act E fun i ↦ (U i).source) : Computes E fun i ↦ (U i).goal := by
  let C := fun i ↦ (U i).ready
  have test : Act E (fun i ↦ .bit (decide (C i))) := by
    refine mapAct arg.fst arg fun D a ↦ ?_
    have rows := a.snd.snd.fst
    refine (rows.len.all (R := fun i j ↦ 0 < ((U i).C j).size) ?_).congr ?_
    · intro H l j
      exact (Run.zero H).lt (((rows.pull l).get (i := Sigma.snd) j).snd.len)
    intro i
    by_cases e : ∀ j, 0 < ((U i).C j).size <;> simp [C,ready,e]
  refine branchAct (C := C) test ?_ ?_
  · exact balancesWithTables_aux_ready.balancesWithTables_aux_run
      (fun i : {i // C i} ↦ ⟨U i.1,i.2⟩) (actOn arg C)
  have a := actOn arg (fun i ↦ ¬ C i)
  refine ⟨fun _ ↦ .pair (.bit false) (.bit false),
    mapAct a.fst a fun D _ ↦ (Run.no D).both (Run.no D),fun i ↦ Or.inl ⟨rfl,?_⟩⟩
  rintro ⟨x,_⟩
  exact i.2 (fun j ↦ Fin.pos (x j))

private theorem balancesWithTables_aux_family :
    ∃ (p : ICode) (d e : ℕ), ∀ i, GroupConstrainedIP.Runs p d e (U i).dim
      (U i).source (U i).goal := by
  let words := balancesWithTables_aux_words U
  let E := make (fun i ↦ (U i).dim) (fun i ↦ (U i).source) words
  have arg : Act E (fun i ↦ (U i).source) := Act.arg _ rfl
  obtain ⟨x,hx,ok⟩ := balancesWithTables_aux_compute U arg
  exact Act.finish (h := words) hx ok

/-- Uniformity over the possible ambient types of the finite group.
A counterexample to each program with its two exponents would form a
single family indexed by the programs and these exponents. -/
private theorem balancesWithTables_aux_uniform (q g : ℕ) :
    ∃ (p : ICode) (d e : ℕ), ∀ I : balancesWithTables_aux_instance q g,
      GroupConstrainedIP.Runs p d e I.dim I.source I.goal := by
  by_contra! h
  let K := ICode × ℕ × ℕ
  choose V bad using fun k : K ↦ h k.1 k.2.1 k.2.2
  obtain ⟨p,d,e,run⟩ := balancesWithTables_aux_family V
  exact bad (p,d,e) (run (p,d,e))

end balancesWithTables_aux_instance
end balancesWithTables_aux_data
open balancesWithTables_aux_data

/-- Theorem 16.2 (Balances with tables on signed graphs). For integral costs and
the exchange property, find a cheapest selection of prescribed balance and label
or report infeasibility in strongly polynomial time. The packing bound is per component. -/
theorem balancesWithTables (q g : ℕ) (hg : 2 ≤ g) :
    ∃ (program : Program) (d e : ℕ), ∀ {n t m : ℕ} {G : Type} [AddCommGroup G]
      (a : Fin m ≃ G) (y : Fin t → Placement n) (C : Fin t → TraceTable G) (b : Fin n → ℤ)
      (r : G), m ≤ g → (∀ j, IntegralCosts (C j) ∧ (C j).Exchange ∧ Placed (y j) (C j)) →
      ComponentPacking (linkGraph (0 : Matrix (Fin 0) (Fin n) ℤ) y) q →
      StrongRun program d e (n + t + ∑ j, (C j).size) (balanceInput a y C b r)
        (BalanceReply y C b r) := by
  clear hg
  obtain ⟨p,d,e,run⟩ := balancesWithTables_aux_instance.balancesWithTables_aux_uniform q g
  refine ⟨.code p,d,e,?_⟩
  intro n t m G inst a y C b r hm tables packed
  let L : GroupSFM.Labelling.{0} 0 := ⟨m,G,inst,a,Fin.elim0,r⟩
  obtain ⟨cost,out,exec,calls,time,bits,ok⟩ :=
    run ⟨n,t,L,y,C,b,hm,tables,packed⟩
  rw [one_mul] at time bits
  exact ⟨cost,out,.code exec,calls,time,bits,ok⟩

end GroupOptimization.DeltaModularIP.StableBox
end
