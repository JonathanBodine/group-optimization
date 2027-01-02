import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

namespace oddCyclePackingLP_aux_Proof

open Finset Shared GroupConstrainedIP
open Matrix Polyhedra IP

variable {T : Fin m → Piece H} {w : Fin n → ℤ} {x : Fin m → ℚ}

def visits (I : Piece H) (v : Fin n) := v ∈ Set.range I.vertex

def charge (p : Fin n → ℚ) (I : Piece H) : ℚ :=
  ∑ v, if visits I v then p v else 0

abbrev Line (n m : ℕ) := Fin m ⊕ Fin n ⊕ Fin n

abbrev count (n m : ℕ) := m + (n+n)

abbrev lines (n m : ℕ) : Stable.Numbering (Line n m) :=
  (Stable.Numbering.fin m).sum ((Stable.Numbering.fin n).sum (Stable.Numbering.fin n))

def coeff (T : Fin m → Piece H) : Line n m → Fin m → ℤ
  | .inl j, k => if j = k then -1 else 0
  | .inr (.inl v), k => if visits (T k) v then 1 else 0
  | .inr (.inr v), k => if visits (T k) v then -1 else 0

def limit (w : Fin n → ℤ) : Line n m → ℤ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim w (-w))

def mat (T : Fin m → Piece H) : Mat ℤ (count n m) m :=
  Matrix.of fun i ↦ coeff T ((lines n m).e i)

def rhs (m : ℕ) (w : Fin n → ℤ) : Vec ℤ (count n m) :=
  fun i ↦ limit w ((lines n m).e i)

def gain (T : Fin m → Piece H) : Vec ℤ m := fun j ↦ if Odd (T j).length then 1 else 0

def fill (T : Fin m → Piece H) (x : Fin m → ℚ) (v : Fin n) :=
  ∑ j, if visits (T j) v then x j else 0

def price (y : Fin (count n m) → ℚ) (v : Fin n) :=
  y ((lines n m).e.symm (.inr (.inl v))) - y ((lines n m).e.symm (.inr (.inr v)))

theorem oddCyclePackingLP_aux_coeff_small (T : Fin m → Piece H) (i j) :
    ((mat T) i j).natAbs.size ≤ 1 := by
  rw [mat,of_apply]
  rcases (lines n m).e i with i|⟨i⟩|⟨i⟩ <;> rw [coeff] <;> split <;> decide

theorem oddCyclePackingLP_aux_dot_rhs (T : Fin m → Piece H) (x : Fin m → ℚ) :
    intVec ℚ (gain T) ⬝ᵥ x = ∑ j, if Odd (T j).length then x j else 0 := by
  simp [dotProduct,gain,intVec,ite_mul]

theorem oddCyclePackingLP_aux_coeff_eval (T : Fin m → Piece H) (i : Line n m) (j) :
    overQ (mat T) ((lines n m).e.symm i) j = coeff T i j := by
  change (coeff T ((lines n m).e ((lines n m).e.symm i)) j : ℚ) = _
  rw [Equiv.apply_symm_apply]

theorem oddCyclePackingLP_aux_sum_lines (n m) (f : Fin (count n m) → ℚ) :
    ∑ i, f i = ∑ i, f ((lines n m).e.symm i) :=
  ((lines n m).e.symm.sum_comp f).symm

theorem oddCyclePackingLP_aux_mat_eval (T : Fin m → Piece H) (x : Fin m → ℚ) (i : Line n m) :
    (overQ (mat T) *ᵥ x) ((lines n m).e.symm i) =
      Sum.elim (-x) (Sum.elim (fill T x) (-(fill T x))) i := by
  rcases i with j|v|v <;>
    simp [mulVec,dotProduct,oddCyclePackingLP_aux_coeff_eval,coeff,fill,ite_mul,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by split <;> simp

theorem oddCyclePackingLP_aux_rhs_eval (w : Fin n → ℤ) (i : Line n m) :
    intVec ℚ (rhs m w) ((lines n m).e.symm i) = limit w i := by
  simp [intVec,rhs]

theorem oddCyclePackingLP_aux_tr_eval (T : Fin m → Piece H) (i : Line n m) (j) :
    (overQ (mat T))ᵀ j ((lines n m).e.symm i) = coeff T i j := oddCyclePackingLP_aux_coeff_eval T i j

theorem oddCyclePackingLP_aux_transpose_eval (T : Fin m → Piece H) (y : Fin (count n m) → ℚ) (j : Fin m) :
    ((overQ (mat T))ᵀ *ᵥ y) j = charge (price y) (T j) - y ((lines n m).e.symm (.inl j)) := by
  rw [mulVec,dotProduct,oddCyclePackingLP_aux_sum_lines n m,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp [oddCyclePackingLP_aux_tr_eval,coeff,charge,price,ite_mul]
  rw [sub_eq_add_neg,add_comm,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by split <;> ring

theorem oddCyclePackingLP_aux_weighted (w : Fin n → ℤ) (y : Fin (count n m) → ℚ) :
    intVec ℚ (rhs m w) ⬝ᵥ y = ∑ v, price y v * w v := by
  rw [dotProduct,oddCyclePackingLP_aux_sum_lines n m,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp [oddCyclePackingLP_aux_rhs_eval,limit,price]
  rw [← sub_eq_add_neg,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem oddCyclePackingLP_aux_full (T : Fin m → Piece H) : (overQ (mat T)).rank = m := by
  have inj : Function.Injective (overQ (mat T)).mulVecLin := by
    intro u v h
    funext j
    have z := congrFun h ((lines n m).e.symm (.inl j))
    simpa [oddCyclePackingLP_aux_mat_eval] using z
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

theorem oddCyclePackingLP_aux_feasible (h : overQ (mat T) *ᵥ x ≤ intVec ℚ (rhs m w)) :
    0 ≤ x ∧ ∀ v, fill T x v = w v := by
  constructor
  · intro j
    simpa [oddCyclePackingLP_aux_mat_eval,oddCyclePackingLP_aux_rhs_eval,limit] using h ((lines n m).e.symm (.inl j))
  intro v
  exact le_antisymm
    (by simpa [oddCyclePackingLP_aux_mat_eval,oddCyclePackingLP_aux_rhs_eval,limit] using h ((lines n m).e.symm (.inr (.inl v))))
    (by simpa [oddCyclePackingLP_aux_mat_eval,oddCyclePackingLP_aux_rhs_eval,limit] using h ((lines n m).e.symm (.inr (.inr v))))

theorem oddCyclePackingLP_aux_stiff (h : Vertex (mat T) (intVec ℚ (rhs m w)) x)
    {d : Fin m → ℚ} (zeros : ∀ i, x i = 0 → d i = 0)
    (null : ∀ v, fill T d v = 0) : d = 0 := by
  apply h.2
  intro i tight
  obtain ⟨j,rfl⟩ := (lines n m).e.symm.surjective i
  rw [oddCyclePackingLP_aux_mat_eval,oddCyclePackingLP_aux_rhs_eval] at tight
  rw [oddCyclePackingLP_aux_mat_eval]
  rcases j with j|v|v
  · simpa using zeros j (by simpa [limit] using tight)
  · exact null v
  simp [null]

theorem oddCyclePackingLP_aux_sparse (h : Vertex (mat T) (intVec ℚ (rhs m w)) x) :
    (univ.filter fun j ↦ x j ≠ 0).card ≤ n := by
  let S := univ.filter fun j ↦ x j ≠ 0
  let lift := fun (u : S → ℚ) (j : Fin m) ↦ if a : j ∈ S then u ⟨j,a⟩ else 0
  let F : (S → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun u ↦ fill T (lift u)
      map_add' := by
        intro u v
        funext i
        rw [Pi.add_apply,fill,fill,fill,← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by unfold lift; split_ifs <;> simp
      map_smul' := by
        intro a u
        funext i
        simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,fill,mul_sum]
        exact sum_congr rfl fun j _ ↦ by unfold lift; split_ifs <;> simp }
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro u hu
    have eq : lift u = 0 := by
      refine oddCyclePackingLP_aux_stiff h (fun i hi ↦ ?_) (fun v ↦ congrFun (LinearMap.mem_ker.mp hu) v)
      simp [lift,S,hi]
    change u = 0
    funext j
    simpa [lift,j.property] using congrFun eq j.val
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

theorem oddCyclePackingLP_aux_bounded (h : overQ (mat T) *ᵥ x ≤ 0) : intVec ℚ (gain T) ⬝ᵥ x ≤ 0 := by
  have hi (i : Line n m) : (overQ (mat T) *ᵥ x) ((lines n m).e.symm i) ≤ 0 := h _
  have nn (j) : 0 ≤ x j := by simpa [oddCyclePackingLP_aux_mat_eval] using hi (.inl j)
  rw [oddCyclePackingLP_aux_dot_rhs]
  refine sum_nonpos fun j _ ↦ ?_
  split
  · next a =>
      have ht : 0 < (T j).length := by rcases (T j).kind with h | h <;> omega
      let v := (T j).vertex ⟨0, ht⟩
      have hv : visits (T j) v := ⟨_, rfl⟩
      have low : fill T x v ≤ 0 := by
        simpa [oddCyclePackingLP_aux_mat_eval] using hi (.inr (.inl v))
      have comp := single_le_sum (s := univ)
        (f := fun j ↦ if visits (T j) v then x j else 0)
        (fun j _ ↦ by split; exacts [nn j,le_rfl]) (mem_univ j)
      exact (by simpa [hv,fill] using comp : x j ≤ fill T x v).trans low
  exact le_rfl

def graph (H : SimpleGraph (Fin n)) : Stable.Graph (Fin n) := ⟨H.Adj, fun _ _ h ↦ h.symm⟩

theorem oddCyclePackingLP_aux_loads {ω : Fin n → IP.Fractions n} (hω : Saturates H w ω) :
    Stable.Supported (graph H) univ w := by
  refine ⟨fun i j ↦ (ω i).val j / 2, ⟨fun i j ↦ div_nonneg (hω.1 i j).1 (by norm_num), ?_⟩, ?_⟩
  · intro i j h
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    by_contra he
    exact h (by rw [(hω.1 i j).2.2 he, zero_div])
  · intro i
    rw [← (hω.2 i).2, Stable.mass]
    exact sum_congr rfl fun j _ ↦ by rw [(hω.1 j i).2.1, add_halves]

def edge {i j : Fin n} (h : H.Adj i j) : Piece H where
  length := 2
  kind := Or.inl rfl
  vertex := ⟨![i,j], by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp [h.ne, h.ne.symm] at *⟩
  edges := by
    intro a
    fin_cases a
    · exact h
    · exact h.symm

theorem oddCyclePackingLP_aux_edge_charge {i j : Fin n} (h : H.Adj i j) (p : Fin n → ℚ) :
    charge p (edge h) = p i + p j := by
  have mem (v) : visits (edge h) v ↔ v ∈ ({i,j} : Finset (Fin n)) := by
    simp [visits, edge, Set.mem_range, Fin.exists_fin_two, eq_comm]
    change v = i ∨ v = j ↔ i = v ∨ j = v
    simp [eq_comm]
  simp only [charge, mem, ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp [h.ne]

theorem oddCyclePackingLP_aux_no_farkas (all : Function.Surjective T)
    (s : Stable.Supported (graph H) univ w) {y} :
    ¬ Farkas (mat T) (intVec ℚ (rhs m w)) y := by
  rintro ⟨nn,eq,bad⟩
  obtain ⟨μ,oddCyclePackingLP_aux_loads,hw⟩ := s
  rw [oddCyclePackingLP_aux_weighted] at bad
  have bound : 0 ≤ ∑ v, Stable.mass μ v * price y v := by
    rw [Stable.chargeSum]
    refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
    by_cases zero : μ u v = 0
    · simp [zero]
    have adj : H.Adj u v := (oddCyclePackingLP_aux_loads.supported u v zero).2.2
    obtain ⟨j,hj⟩ := all (edge adj)
    have t := congrFun eq j
    rw [oddCyclePackingLP_aux_transpose_eval,hj,oddCyclePackingLP_aux_edge_charge,Pi.zero_apply,sub_eq_zero] at t
    exact mul_nonneg (oddCyclePackingLP_aux_loads.nonneg u v) ((nn _).trans_eq t.symm)
  simp_rw [hw] at bound
  exact bad.not_ge (by simpa [mul_comm] using bound)

theorem oddCyclePackingLP_aux_enumerate (H : SimpleGraph (Fin n)) : ∃ m, ∃ T : Fin m → Piece H, Function.Surjective T := by
  let code (I : Piece H) : Σ l : Fin (n+1), Fin l.val ↪ Fin n :=
    ⟨⟨I.length, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_embedding I.vertex)⟩, I.vertex⟩
  have inj : Function.Injective code := by
    rintro ⟨l, t, v, e⟩ ⟨l', t', v', e'⟩ he
    have hl : l = l' := congrArg (fun x ↦ x.1.val) he
    subst l'
    have hv : v = v' := eq_of_heq (Sigma.mk.inj he).2
    subst v'
    rfl
  let _ := Fintype.ofInjective code inj
  exact ⟨_, _, (Fintype.equivFin (Piece H)).symm.surjective⟩

def covers (H : SimpleGraph (Fin n)) (p : Fin n → ℚ) :=
  ∀ I : Piece H, (if Odd I.length then 1 else 0) ≤ charge p I

theorem oddCyclePackingLP_aux_optimum (H : SimpleGraph (Fin n)) {ω : Fin n → IP.Fractions n}
    (hω : Saturates H w ω) :
    ∃ (Q : Packing H ℚ) (p : Fin n → ℚ), Q.Feasible w ∧ Q.size ≤ n ∧
      covers H p ∧ Q.total = ∑ v, p v * w v := by
  obtain ⟨m, T, all⟩ := oddCyclePackingLP_aux_enumerate H
  obtain ⟨_, _, _, solve⟩ := linearProgramming
  obtain ⟨_, _, _, _, _, _, ans⟩ := solve _ _ 1 (mat T)
    (Gain.PriceLP.rhs (rhs m w)) (Gain.PriceLP.rhs (gain T)) (oddCyclePackingLP_aux_coeff_small _)
  rw [Gain.PriceLP.rhs_val, Gain.PriceLP.rhs_val] at ans
  rcases ans with ⟨_, _, h⟩ | ⟨_, _, _, _, ray, pos⟩ | ⟨a, b, _, pr, nn, du, tight, vertex⟩
  · exact (oddCyclePackingLP_aux_no_farkas all (oddCyclePackingLP_aux_loads hω) h).elim
  · exact (pos.not_ge (oddCyclePackingLP_aux_bounded ray)).elim
  obtain ⟨pos, balance⟩ := oddCyclePackingLP_aux_feasible pr
  rw [oddCyclePackingLP_aux_dot_rhs, oddCyclePackingLP_aux_weighted] at tight
  let J := univ.filter fun j ↦ a.val j ≠ 0
  let e := (Fintype.equivFin J).symm
  let Q : Packing H ℚ := ⟨_, fun i ↦ T (e i).val, fun i ↦ a.val (e i).val⟩
  have keep (g : Fin m → Prop) [DecidablePred g] :
      (∑ i, if g (e i).val then a.val (e i).val else 0) =
        ∑ j, if g j then a.val j else 0 := by
    let f := fun j ↦ if g j then a.val j else 0
    refine (Equiv.sum_comp e (fun j ↦ f j.val)).trans ((sum_attach J f).trans ?_)
    apply sum_subset (subset_univ J)
    intro i hi hn
    have h : a.val i = 0 := by simpa [J] using hn
    simp [f,h]
  refine ⟨Q, price b.val, ⟨fun i ↦ pos _, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      ((keep (fun j ↦ visits (T j) i)).trans (balance i))
    dsimp [Q, visits]
    congr 1
  · change Fintype.card J ≤ n
    rw [Fintype.card_coe]
    exact oddCyclePackingLP_aux_sparse (vertex (oddCyclePackingLP_aux_full T))
  · intro I
    obtain ⟨j, rfl⟩ := all I
    have h := congrFun du j
    rw [oddCyclePackingLP_aux_transpose_eval] at h
    have he : intVec ℚ (gain T) j = if Odd (T j).length then 1 else 0 := by
      simp [intVec, gain]
    exact he.symm.trans_le (h.symm.trans_le (sub_le_self _ (nn _)))
  · exact (keep (fun j ↦ Odd (T j).length)).trans tight

theorem oddCyclePackingLP_aux_upper {p : Fin n → ℚ} (hc : covers H p)
    (P : Packing H ℝ) (h : P.Feasible w) : P.total ≤ ↑(∑ i, p i * w i) := by
  calc
    P.total ≤ ∑ j, (charge p (P.piece j) : ℝ) * P.coeff j := by
      apply sum_le_sum
      intro j _
      have hh := hc (P.piece j)
      have hh' : (if Odd (P.piece j).length then (1 : ℝ) else 0) ≤
          (charge p (P.piece j) : ℝ) := by exact_mod_cast hh
      simpa [ite_mul] using mul_le_mul_of_nonneg_right hh' (h.1 j)
    _ = _ := by
      simp only [charge, visits, Rat.cast_sum, sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Rat.cast_mul, Rat.cast_intCast, ← h.2 i, mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hmem : i ∈ Set.range (P.piece j).vertex <;>
        simp only [hmem, ↓reduceIte, Rat.cast_zero, zero_mul, mul_zero]

theorem oddCyclePackingLP_aux_sharp {p : Fin n → ℚ} (hc : covers H p)
    {P : Packing H ℚ} (h : P.Feasible w) (he : P.total = ∑ i, p i * w i) :
    IsGreatest {a | ∃ Q : Packing H ℝ, Q.Feasible w ∧ Q.total = a} (P.total : ℝ) := by
  let Q : Packing H ℝ := ⟨P.size, P.piece, fun j ↦ P.coeff j⟩
  refine ⟨⟨Q, ⟨fun j ↦ Rat.cast_nonneg.mpr (h.1 j), ?_⟩, ?_⟩, ?_⟩
  · intro i
    rw [← Rat.cast_intCast, ← h.2 i, Rat.cast_sum]
    apply sum_congr rfl
    intro j _
    dsimp [Q]
    split_ifs <;> simp
  · simp only [Q, Packing.total, Rat.cast_sum]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  · rintro _ ⟨R, hr, rfl⟩
    rw [he]
    exact oddCyclePackingLP_aux_upper hc R hr

variable {a : Fin n → ℤ} {A : Finset (Fin n)} {x y : Fin n} {b : Bool} {t : ℕ}

private theorem stableSetGap_aux_path (ha : Stable.Nonneg (graph H) univ a)
    (h : Stable.Walk (graph H) A a x y b t) :
    ∃ L : List (Fin n), (∃ l, L ++ [y] = x :: l) ∧ (L ++ [y]).IsChain H.Adj ∧
      (∀ v ∈ L, v ∈ A) ∧ (Odd L.length ↔ b = true) ∧
      (t : ℤ) = 2 * (L.map a).sum - a x + a y := by
  induction h with
  | nil => exact ⟨[], ⟨[], rfl⟩, by simp, by simp, by simp, by simp⟩
  | @step x z y b t mem adj _ ih =>
    obtain ⟨L, ⟨l, hl⟩, chain, sub, odd, eq⟩ := ih
    have e : (Stable.length a x z : ℤ) = a x + a z :=
      Int.toNat_of_nonneg (ha (mem_univ _) (mem_univ _) adj)
    refine ⟨x :: L, ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.cons_append, hl, List.isChain_cons_cons]
      exact ⟨adj, hl ▸ chain⟩
    · simp only [List.mem_cons]
      rintro v (rfl | hv)
      · exact mem
      · exact sub _ hv
    · rw [List.length_cons, Nat.odd_add_one, odd]
      cases b <;> simp
    · rw [Nat.cast_add, e, eq, List.map_cons, List.sum_cons]
      ring

private theorem stableSetGap_aux_nonneg (ha : Stable.Nonneg (graph H) univ a)
    (L : List (Fin n)) (head : ∃ l, L ++ [y] = x :: l) (h : (L ++ [y]).IsChain H.Adj) :
    0 ≤ 2 * (L.map a).sum - a x + a y := by
  induction L generalizing x with
  | nil =>
    have : y = x := by simpa using congrArg List.head? head.choose_spec
    simp [this]
  | cons z L ih =>
    have : z = x := by simpa using congrArg List.head? head.choose_spec
    subst z
    obtain ⟨w, l, hl⟩ : ∃ w l, L ++ [y] = w :: l := by
      cases L <;> exact ⟨_, _, rfl⟩
    rw [List.cons_append, hl, List.isChain_cons_cons] at h
    have step := ha (mem_univ x) (mem_univ w) h.1
    have rest := ih (x := w) ⟨l, hl⟩ (hl.symm ▸ h.2)
    rw [List.map_cons, List.sum_cons]
    linarith

private theorem stableSetGap_aux_repeat (L : List (Fin n)) (h : ¬ L.Nodup) :
    ∃ l v m r, L = l ++ v :: (m ++ v :: r) := by
  induction L with
  | nil => simp at h
  | cons v L ih =>
    by_cases hv : v ∈ L
    · obtain ⟨m, r, he⟩ := List.mem_iff_append.mp hv
      exact ⟨[], v, m, r, by simp [he]⟩
    obtain ⟨l, w, m, r, he⟩ := ih (by simpa [hv] using h)
    exact ⟨v :: l, w, m, r, by rw [he, List.cons_append]⟩

private theorem stableSetGap_aux_simple {x : Fin n} (ha : Stable.Nonneg (graph H) univ a)
    (L : List (Fin n)) (head : ∃ l, L ++ [x] = x :: l) (h : (L ++ [x]).IsChain H.Adj)
    (odd : Odd L.length) :
    ∃ (y : Fin n) (D : List (Fin n)), (∃ r, D ++ [y] = y :: r) ∧
      (D ++ [y]).IsChain H.Adj ∧ Odd D.length ∧ D.Nodup ∧ D ⊆ L ∧
      (D.map a).sum ≤ (L.map a).sum := by
  by_cases hn : L.Nodup
  · exact ⟨x, L, head, h, odd, hn, List.Subset.refl _, le_rfl⟩
  obtain ⟨l, v, m, r, hL⟩ := stableSetGap_aux_repeat L hn
  rw [hL] at h head odd ⊢
  simp only [List.append_assoc, List.cons_append] at h head
  obtain ⟨hl, hr⟩ := List.isChain_split.mp h
  obtain ⟨hi, he⟩ := List.isChain_cons_split.mp hr
  have ho : ((l ++ v :: r) ++ [x]).IsChain H.Adj := by
    rw [List.append_assoc, List.cons_append]
    exact List.isChain_split.mpr ⟨hl, he⟩
  have ho' : ∃ t, (l ++ v :: r) ++ [x] = x :: t := by
    cases l <;> simp at head ⊢ <;> exact head
  have hi' : ∃ t, (v :: m) ++ [v] = v :: t := ⟨_, rfl⟩
  have sum : ((l ++ v :: (m ++ v :: r)).map a).sum =
      ((l ++ v :: r).map a).sum + ((v :: m).map a).sum := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  rw [sum]
  by_cases hp : Odd (v :: m).length
  · obtain ⟨y, D, hd, hc, hp', hn', hs, hw⟩ :=
      stableSetGap_aux_simple ha (v :: m) hi' hi hp
    refine ⟨y, D, hd, hc, hp', hn', ?_, ?_⟩
    · intro z hz
      have hm := hs hz
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      tauto
    · have := stableSetGap_aux_nonneg ha _ ho' ho
      omega
  · have hp' : Odd (l ++ v :: r).length := by
      simp only [List.length_append, List.length_cons, Nat.odd_iff] at odd hp ⊢
      omega
    obtain ⟨y, D, hd, hc, hp'', hn', hs, hw⟩ :=
      stableSetGap_aux_simple ha (l ++ v :: r) ho' ho hp'
    refine ⟨y, D, hd, hc, hp'', hn', ?_, ?_⟩
    · intro z hz
      have hm := hs hz
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      tauto
    · have := stableSetGap_aux_nonneg ha _ hi' hi
      omega
termination_by L.length
decreasing_by all_goals rw [hL]; simp only [List.length_append, List.length_cons]; omega

private theorem stableSetGap_aux_cycle (ha : Stable.Nonneg (graph H) univ a)
    (h : Stable.Walk (graph H) A a x x true t) :
    ∃ I : Piece H, Odd I.length ∧ Set.range I.vertex ⊆ (A : Set (Fin n)) ∧
      2 * (∑ i, if visits I i then a i else 0) ≤ (t : ℤ) := by
  obtain ⟨L, head, chain, sub, odd, cost⟩ := stableSetGap_aux_path ha h
  obtain ⟨y, D, hd, hc, hp, hn, hs, hw⟩ :=
    stableSetGap_aux_simple ha L head chain (odd.mpr rfl)
  have pos : 0 < D.length := hp.pos
  have first : D[0] = y := by
    cases D with
    | nil => simp at pos
    | cons z D => simpa using hd
  have edges (i : Fin D.length) : H.Adj (D.get i) (D.get (SignedGraph.next i)) := by
    have step := List.isChain_iff_getElem.mp hc i.val (by simp)
    rw [List.getElem_append_left i.isLt] at step
    simp only [List.get_eq_getElem, SignedGraph.next]
    by_cases ht : i.val + 1 < D.length
    · rw [List.getElem_append_left ht] at step
      simpa [Nat.mod_eq_of_lt ht] using step
    · have he : i.val + 1 = D.length := by omega
      rw [List.getElem_append_right (by omega)] at step
      simpa [he, first] using step
  have three : 3 ≤ D.length := by
    by_contra bad
    have one : D.length = 1 := by rw [Nat.odd_iff] at hp; omega
    let i : Fin D.length := ⟨0, pos⟩
    have same : SignedGraph.next i = i := Fin.ext (by simp [SignedGraph.next, i, one])
    exact (edges i).ne (congrArg D.get same.symm)
  let I : Piece H := ⟨D.length, .inr ⟨three, hp⟩, ⟨D.get, List.nodup_iff_injective_get.mp hn⟩, edges⟩
  have mem (z) : visits I z ↔ z ∈ D := by
    change (∃ i, D.get i = z) ↔ z ∈ D
    exact List.mem_iff_get.symm
  refine ⟨I, hp, fun z hz ↦ sub z (hs ((mem z).mp hz)), ?_⟩
  have hfilter : univ.filter (visits I) = D.toFinset := by ext; simp [mem]
  rw [← sum_filter, hfilter, List.sum_toFinset _ hn]
  change 2 * (D.map a).sum ≤ (t : ℤ)
  omega

theorem stableSetGap_aux_pack {q : ℕ} (hH : OddPackingAtMost H q) :
    Stable.Pack (graph H) univ q := by
  intro m B _ dis odd
  have ha : Stable.Nonneg (graph H) univ 0 := by intro i _ j _ _; simp
  have get (i : Fin m) : ∃ I : Piece H, Odd I.length ∧ Set.range I.vertex ⊆ (B i : Set (Fin n)) := by
    obtain ⟨_, _, walk⟩ := odd i
    obtain ⟨I, hI, sub, _⟩ := stableSetGap_aux_cycle ha walk
    exact ⟨I, hI, sub⟩
  choose I hI sub using get
  by_contra! lt
  let e : Fin (q+1) ↪ Fin m := Fin.castLEEmb lt
  apply hH
  refine ⟨fun i ↦ I (e i), fun i ↦ hI _, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
  exact fun _ hi hj ↦ Finset.disjoint_left.mp (dis (e.injective.ne hij))
    (sub _ hi) (sub _ hj)

private theorem stableSetGap_aux_clear (p : Fin n → ℚ) :
    ∃ (d : ℕ) (a : Fin n → ℤ), 0 < d ∧ ∀ i, (a i : ℚ) = d * p i := by
  let b := fun i ↦ (p i).den
  let c := fun i ↦ ∏ j ∈ univ.erase i, b j
  refine ⟨∏ i, b i, fun i ↦ (p i).num * (c i : ℤ),
    prod_pos (fun i _ ↦ Rat.den_pos _), fun i ↦ ?_⟩
  have eq : ∏ j, b j = b i * c i := (mul_prod_erase univ b (mem_univ i)).symm
  simp only [eq, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [mul_comm (b i : ℚ), mul_assoc, mul_comm (b i : ℚ), Rat.mul_den_eq_num, mul_comm]

theorem stableSetGap_aux_dual {q : ℕ} {S : Finset (Fin n)} {ω : Fin n → IP.Fractions n}
    (hH : OddPackingAtMost H q) (hω : Saturates H w ω) (hS : MaximumStable H w S)
    {p : Fin n → ℚ} (hc : covers H p) :
    (∑ i, (w i : ℚ)) - 2 * weight w S ≤ 16 * q * ∑ i, p i * w i := by
  obtain ⟨d, a, hd, he⟩ := stableSetGap_aux_clear p
  have dp : 0 < (d : ℚ) := by exact_mod_cast hd
  have nn : Stable.Nonneg (graph H) univ a := by
    intro i _ j _ adj
    change H.Adj i j at adj
    have lo := hc (edge adj)
    rw [oddCyclePackingLP_aux_edge_charge] at lo
    have le : 0 ≤ p i + p j := le_trans (by split <;> norm_num) lo
    have hp : 0 ≤ (a i : ℚ) + a j := by
      rw [he, he, ← mul_add]
      exact mul_nonneg dp.le le
    exact_mod_cast hp
  have girth : Stable.Girth (graph H) univ a (2*d) := by
    intro x t walk
    obtain ⟨I, ho, _, ht⟩ := stableSetGap_aux_cycle nn walk
    have lo := hc I
    rw [ite_eq_left ho] at lo
    have hsum : (d : ℚ) ≤ ∑ i, if visits I i then (a i : ℚ) else 0 := by
      have le := mul_le_mul_of_nonneg_left lo dp.le
      simpa only [charge, mul_one, mul_sum, mul_ite, mul_zero, he] using le
    have hsum' : (d : ℤ) ≤ ∑ i, if visits I i then a i else 0 := by exact_mod_cast hsum
    omega
  obtain ⟨μ, load, sat⟩ := oddCyclePackingLP_aux_loads hω
  obtain ⟨U, _, ind, le⟩ := Stable.weightedGap (graph H) univ q (stableSetGap_aux_pack hH)
    a d hd nn girth μ load
  rw [load.eval sat nn] at le
  have eq : ((w ⬝ᵥ a : ℤ) : ℚ) = d * ∑ i, p i * w i := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, he, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have best := hS.2 U (fun _ hi _ hj _ ↦ ind hi hj)
  have hu : (∑ i ∈ U, (w i : ℚ)) ≤ weight w S := by
    unfold weight at best
    exact_mod_cast best
  rw [eq] at le
  simp only [Stable.total, sat] at le
  apply le_of_mul_le_mul_left _ dp
  calc
    _ ≤ (d : ℚ) * ((∑ i, (w i : ℚ)) - 2 * ∑ i ∈ U, (w i : ℚ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (by gcongr) _) dp.le
    _ ≤ _ := le.trans_eq (by ring)

end oddCyclePackingLP_aux_Proof
end GroupOptimization.DeltaModularIP.StableBox
end
