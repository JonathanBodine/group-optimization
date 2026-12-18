import GroupOptimization.GroupConstrainedIP.ConstraintsBoundedOnCircuits
import GroupOptimization.IP.Image

/-!
# Corollary 10.4. Constraints bounded on circuit directions

Pivoting on the rows of T produces a TU presentation of its image and an
integral decoder D. In the coordinates y = Tx the equations are (I − TD)y = 0,
including zero rows in place of the pivot rows. Corollary 1.2 then handles
the extra rows wD. The final substitution x = Dy applies both to the point
and to the improving direction.
-/

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra Matrix GroupConstrainedIP

variable {p n : ℕ}

/-- Corollary 10.4 specializes the circuit direction of Section 10 to an integral TU
matrix T. A nonzero primitive v is a circuit direction if the rows annihilating it
have rank n − 1 over ℚ. The test also applies to the blocks of Claim 15.C. -/
def CircuitDirection (T : Mat ℤ p n) (v : Vec ℤ n) : Prop :=
  GroupConstrainedIP.IndexedCircuitDirection T v

namespace RowIntervalProblem

variable (I : RowIntervalProblem) (Q : AdditionalRows I.n)

/-- Corollary 10.4 bounds each wᵢ on every circuit direction of T. -/
def BoundedOnCircuitDirections (β : ℕ) : Prop :=
  ∀ i v, CircuitDirection I.T v → |(Q.w *ᵥ v) i| ≤ (β : ℤ)

/-- Corollary 10.4 gives the three outcomes of Theorem 1.1 for the intervals on
Tx and the extra forms wᵢx, with the label constraint on x. -/
def Correct : Answer I.n → Prop :=
  Outcome
    (fun x ↦ Within I.lower I.upper (I.T *ᵥ x) ∧ Q.Allows x ∧ evaluate I.L.γ x = I.L.r)
    (fun d ↦ Recedes I.lower I.upper (I.T *ᵥ d) ∧ Q.Direction d ∧ evaluate I.L.γ d = 0)
    (evaluate I.c.val)

end RowIntervalProblem
end IP

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

open Matrix IP.Elimination GroupSFM
open Certificates hiding decode

section
variable {p n : ℕ} {T : Mat ℤ p n}

/-- A primitive kernel vector in reading coordinates pulls back to a primitive
direction. At a nonzero coordinate of the circuit, one further vanishing
condition kills the entire rational nullspace. -/
private theorem constraintsBoundedOnCircuitDirections_aux_direction
    (ht : TotallyUnimodular T) (hr : (overQ T).rank = n) {f : Vec ℤ p}
    (hf : Polyhedra.Circuit (presentation T) f) :
    CircuitDirection T (decode T *ᵥ f) := by
  let d := decode T *ᵥ f
  have he : T *ᵥ d = f := encode_decode ht hf.2.1
  have hn : d ≠ 0 := fun h ↦ hf.1 (by rw [← he, h, mulVec_zero])
  refine ⟨hn, ?_, ?_⟩
  · apply Nat.eq_one_of_dvd_one
    have hg := hf.2.2.1
    rw [← he] at hg
    rw [← hg]
    apply Finset.dvd_gcd
    intro i _
    rw [← Int.natCast_dvd]
    change _ ∣ ∑ j, T i j * d j
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr
      (Finset.gcd_dvd (f := fun k ↦ (d k).natAbs) (Finset.mem_univ j))) _
  let S := {i // (T *ᵥ d) i = 0}
  let A := overQ (T.submatrix (Subtype.val : S → Fin p) id)
  let U := LinearMap.ker A.mulVecLin
  have cast (z : Vec ℤ n) : overQ T *ᵥ intVec ℚ z = intVec ℚ (T *ᵥ z) :=
    funext fun i ↦ ((Int.castRingHom ℚ).map_mulVec T z i).symm
  have mem (x : Vec ℚ n) : x ∈ U ↔ ∀ i, f i = 0 → (overQ T *ᵥ x) i = 0 := by
    rw [← he]
    exact ⟨fun h i hi ↦ congrFun (show A *ᵥ x = 0 from h) ⟨i,hi⟩,
      fun h ↦ show A *ᵥ x = 0 from funext fun i ↦ h i i.2⟩
  have hd : intVec ℚ d ∈ U := by
    rw [mem, cast, he]
    exact fun i hi ↦ Int.cast_eq_zero.mpr hi
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf.1
  have hi' : (f i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hi
  have kill (x : Vec ℚ n) (hx : x ∈ U) (hz : (overQ T *ᵥ x) i = 0) : x = 0 := by
    let v : Fractions n := ⟨fun j ↦ (x j).num, fun j ↦ (x j).den, fun j ↦ (x j).den_pos⟩
    have hv : v.val = x := funext fun j ↦ Rat.num_div_den _
    have hq := cleared v
    rw [hv] at hq
    have zero (j) (hj : (overQ T *ᵥ x) j = 0) : (T *ᵥ clearVec v) j = 0 := by
      apply (Int.cast_eq_zero (α := ℚ)).mp
      change intVec ℚ (T *ᵥ clearVec v) j = 0
      rw [← cast, hq, mulVec_smul, Pi.smul_apply, hj, smul_zero]
    have hy : T *ᵥ clearVec v = 0 := by
      by_contra h
      have hs := hf.2.2.2 _ h (present ht _) (fun j hj h0 ↦ hj (zero j ((mem x).mp hx j h0)))
      have hmem : i ∈ Function.support (T *ᵥ clearVec v) := hs.symm ▸
        (show i ∈ Function.support f from hi)
      exact hmem (zero i hz)
    have h := full_injective hr (hy.trans (mulVec_zero T).symm)
    rw [h, show intVec ℚ (0 : Vec ℤ n) = 0 by ext; simp [intVec]] at hq
    exact (smul_eq_zero.mp hq.symm).resolve_left (posQ v).ne'
  have hu : U = Submodule.span ℚ {intVec ℚ d} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd))
    let a := (overQ T *ᵥ x) i / (f i : ℚ)
    rw [Submodule.mem_span_singleton]
    refine ⟨a, sub_eq_zero.mp (kill _ (U.sub_mem (U.smul_mem a hd) hx) ?_)⟩
    rw [mulVec_sub, mulVec_smul, cast, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi')
  have hne : intVec ℚ d ≠ 0 := by
    simpa only [intVec, Ne, funext_iff, Pi.zero_apply, Int.cast_eq_zero] using hn
  have eq : A.rank + Module.finrank ℚ U = n := by
    rw [Matrix.rank, show U = LinearMap.ker A.mulVecLin from rfl,
      LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin]
  rw [hu, finrank_span_singleton hne] at eq
  exact eq

/-- Substitute the decoder into the objective using the product of the
displayed denominators as a common denominator. -/
private def constraintsBoundedOnCircuitDirections_aux_cost
    (T : Mat ℤ p n) (v : Fractions n) : Fractions p :=
  ⟨clearVec v ᵥ* decode T, fun _ ↦ factor v, fun _ ↦ positive v⟩

private theorem constraintsBoundedOnCircuitDirections_aux_cost_val (v : Fractions n) (j : Fin p) :
    (constraintsBoundedOnCircuitDirections_aux_cost T v).val j = evaluate v.val ((decode T).col j) := by
  rw [evaluate_eq_dot]
  change ((clearVec v ⬝ᵥ (decode T).col j : ℤ) : ℚ) / factor v =
    v.val ⬝ᵥ intVec ℚ ((decode T).col j)
  have he : ((clearVec v ⬝ᵥ (decode T).col j : ℤ) : ℚ) =
      intVec ℚ (clearVec v) ⬝ᵥ intVec ℚ ((decode T).col j) :=
    (Int.castRingHom ℚ).map_dotProduct _ _
  rw [he, cleared, smul_dotProduct, smul_eq_mul, mul_div_cancel_left₀ _ (posQ v).ne']

private theorem constraintsBoundedOnCircuitDirections_aux_pull {G : Type} [AddCommGroup G]
    (γ : Vec G n) (D : Mat ℤ n p) (y : Vec ℤ p) :
    evaluate (fun j ↦ evaluate γ (D.col j)) y = evaluate γ (D *ᵥ y) := by
  simp only [evaluate, mulVec, dotProduct, col_apply, Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end

private def constraintsBoundedOnCircuitDirections_aux_base (I : RowIntervalProblem) : Center.Data :=
  ⟨I.p, I.p, ⟨I.L.m, I.L.G, I.L.add, I.L.e,
      fun j ↦ evaluate I.L.γ ((decode I.T).col j), I.L.r⟩,
    ⟨presentation I.T, 0, I.lower, I.upper⟩,
    constraintsBoundedOnCircuitDirections_aux_cost I.T I.c⟩

private def constraintsBoundedOnCircuitDirections_aux_extra
    (I : RowIntervalProblem) (Q : AdditionalRows I.n) : AdditionalRows I.p :=
  ⟨Q.count, Q.w * decode I.T, Q.lower, Q.upper⟩

private def constraintsBoundedOnCircuitDirections_aux_recover
    (I : RowIntervalProblem) : Answer I.p → Answer I.n
  | .infeasible => .infeasible
  | .optimal y => .optimal (decode I.T *ᵥ y)
  | .unbounded y z => .unbounded (decode I.T *ᵥ y) (decode I.T *ᵥ z)

local notation "rowBase" => constraintsBoundedOnCircuitDirections_aux_base
local notation "rowExtra" => constraintsBoundedOnCircuitDirections_aux_extra
local notation "rowRecover" => constraintsBoundedOnCircuitDirections_aux_recover

section
variable (I : RowIntervalProblem) (Q : AdditionalRows I.n)

private theorem constraintsBoundedOnCircuitDirections_aux_bound {β : ℕ}
    (ht : TotallyUnimodular I.T) (hr : (overQ I.T).rank = I.n)
    (hb : I.BoundedOnCircuitDirections Q β) :
    (rowExtra I Q).BoundedOnCircuits (rowBase I).sys.T β := by
  intro i f hf
  change |((Q.w * decode I.T) *ᵥ f) i| ≤ _
  rw [← mulVec_mulVec]
  exact hb i _ (constraintsBoundedOnCircuitDirections_aux_direction ht hr hf)

private theorem constraintsBoundedOnCircuitDirections_aux_correct
    (ht : TotallyUnimodular I.T) (hr : (overQ I.T).rank = I.n)
    (a : Answer I.p) (ha : (rowExtra I Q).Correct (rowBase I).problem a) :
    I.Correct Q (rowRecover I a) := by
  let D := decode I.T
  let F := fun x ↦ Within I.lower I.upper (I.T *ᵥ x) ∧ Q.Allows x ∧ evaluate I.L.γ x = I.L.r
  let H := fun y ↦ (rowBase I).problem.Feasible y ∧ (rowExtra I Q).Allows y
  have cost (y : Vec ℤ I.p) : evaluate (rowBase I).problem.c y = evaluate I.c.val (D *ᵥ y) := by
    change evaluate (constraintsBoundedOnCircuitDirections_aux_cost I.T I.c).val y = _
    rw [funext (constraintsBoundedOnCircuitDirections_aux_cost_val (T := I.T) I.c)]
    exact constraintsBoundedOnCircuitDirections_aux_pull I.c.val D y
  have forward (x) (h : F x) : H (I.T *ᵥ x) := by
    refine ⟨⟨⟨present ht x, h.1⟩, ?_⟩, ?_⟩
    · exact (constraintsBoundedOnCircuitDirections_aux_pull I.L.γ D _).trans
        ((congrArg (evaluate I.L.γ) (decode_encode ht hr x)).trans h.2.2)
    change Within Q.lower Q.upper ((Q.w * decode I.T) *ᵥ I.T *ᵥ x)
    rw [← mulVec_mulVec, decode_encode ht hr]
    exact h.2.1
  have back (y : Vec ℤ I.p) (h : H y) : F (D *ᵥ y) := by
    refine ⟨?_, ?_, (constraintsBoundedOnCircuitDirections_aux_pull I.L.γ D y).symm.trans h.1.2⟩
    · rw [show I.T *ᵥ D *ᵥ y = y from encode_decode ht h.1.1.1]
      exact h.1.1.2
    rw [AdditionalRows.Allows, mulVec_mulVec]
    exact h.2
  cases a with
  | infeasible => exact fun x hx ↦ ha _ (forward x hx)
  | optimal y =>
    obtain ⟨hy, ho⟩ := ha
    refine ⟨back y hy, fun x hx ↦ ?_⟩
    have h := ho _ (forward x hx)
    exact (cost y).symm.le.trans (h.trans ((cost _).trans
      (congrArg (evaluate I.c.val) (decode_encode ht hr x))).le)
  | unbounded y z =>
    obtain ⟨hy, ⟨⟨hz,hw⟩, hq, hg⟩, hc⟩ := ha
    refine ⟨back y hy, ⟨?_, ?_,
      (constraintsBoundedOnCircuitDirections_aux_pull I.L.γ D z).symm.trans hg⟩, (cost z) ▸ hc⟩
    · rw [encode_decode ht hz]
      exact hw
    rw [AdditionalRows.Direction, mulVec_mulVec]
    exact hq

end

/- The pivot scan stores four blocks. Every prefix is TU, so the register
width of the stored tableau is bounded independently of the number of pivots. -/
section
open GroupSFM.Machine.Run

private def constraintsBoundedOnCircuitDirections_aux_tableau {p n : ℕ} (M : Tableau p n) :=
  Value.pair (.pair (.mat (overQ (M.submatrix Sum.inl Sum.inl)))
    (.mat (overQ (M.submatrix Sum.inl Sum.inr))))
    (.pair (.mat (overQ (left M))) (.mat (overQ (right M))))

local notation "rowTableau" => constraintsBoundedOnCircuitDirections_aux_tableau

variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ} {M : ∀ u, Tableau (p u) (n u)}
  {T : ∀ u, Mat ℤ (p u) (n u)} {r : ∀ u, Fin (p u)} {c : ∀ u, Fin (n u)}

private theorem constraintsBoundedOnCircuitDirections_aux_identityZ (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (overQ (1 : Mat ℤ (n u) (n u)))) :=
  hn.identityMatrix.congr fun _ ↦ congrArg Value.mat (by ext; simp [overQ, Matrix.one_apply])

private theorem constraintsBoundedOnCircuitDirections_aux_tableauStart
    (ht : SP E (fun u ↦ .mat (overQ (T u))))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ rowTableau (IP.Elimination.start (T u))) := by
  have hz : SP E (fun u ↦ .mat (overQ (0 : Mat ℤ (n u) (p u)))) :=
    hn.vec fun _ l _ ↦ (ht.len.pull l).zeroHeights
  exact (ht.both (constraintsBoundedOnCircuitDirections_aux_identityZ ht.len)).both
    ((constraintsBoundedOnCircuitDirections_aux_identityZ hn).both hz)

private theorem constraintsBoundedOnCircuitDirections_aux_rankOneZ
    {v : ∀ u, Vec ℤ (p u)} {w : ∀ u, Vec ℤ (n u)} {d : Ω → ℤ}
    (ht : SP E (fun u ↦ .mat (overQ (T u))))
    (hv : SP E (fun u ↦ .heights (v u))) (hd : SP E (fun u ↦ .rat (d u)))
    (hw : SP E (fun u ↦ .heights (w u))) :
    SP E (fun u ↦ .mat (overQ fun i j ↦ T u i j - v u i * d u * w u j)) := by
  refine ht.len.vec fun _ l hi ↦ ?_
  have hy := (ht.pull l).line hi
  have hx := ((hv.pull l).entry hi).mulQ (hd.pull l)
  refine hw.len.pull l |>.vector fun _ k hj ↦ ?_
  have hz := (hx.pull k).mulQ ((hw.pull (k.trans l)).entry hj)
  exact (((hy.pull k).entry hj).subQ hz).congr fun _ ↦ by simp [overQ, Matrix.map]

private theorem constraintsBoundedOnCircuitDirections_aux_tableauReduce (hm : SP E (fun u ↦ rowTableau (M u)))
    (hr : SP E (fun u ↦ .idx (r u).val)) (hc : SP E (fun u ↦ .idx (c u).val)) :
    SP E (fun u ↦ rowTableau (reduce (M u) (r u) (c u))) := by
  have hx : SP E (fun u ↦ .heights fun i ↦ M u (.inl i) (.inl (c u))) :=
    hm.fst.fst.matrixColumn hc
  have hy : SP E (fun u ↦ .heights fun i ↦ M u (.inr i) (.inl (c u))) :=
    hm.snd.fst.matrixColumn hc
  have ha : SP E (fun u ↦ .heights fun j ↦ M u (.inl (r u)) (.inl j)) :=
    hm.fst.fst.line hr
  have hb : SP E (fun u ↦ .heights fun j ↦ M u (.inl (r u)) (.inr j)) :=
    hm.fst.snd.line hr
  have hp : SP E (fun u ↦ .rat (M u (.inl (r u)) (.inl (c u)))) := ha.entry hc
  have ul := constraintsBoundedOnCircuitDirections_aux_rankOneZ hm.fst.fst hx hp ha
  have ur := constraintsBoundedOnCircuitDirections_aux_rankOneZ hm.fst.snd hx hp hb
  have ll := constraintsBoundedOnCircuitDirections_aux_rankOneZ hm.snd.fst hy hp ha
  have lr := constraintsBoundedOnCircuitDirections_aux_rankOneZ hm.snd.snd hy hp hb
  exact (ul.both ur).both (ll.both lr)

private def constraintsBoundedOnCircuitDirections_aux_first {n : ℕ} (v : Vec ℤ n) (xs : List (Fin n)) :=
  xs.find? fun j ↦ decide (v j ≠ 0)

private def constraintsBoundedOnCircuitDirections_aux_choiceIndex
    {n : ℕ} (v : Vec ℤ n) (xs : List (Fin n)) :=
  Value.idx (((constraintsBoundedOnCircuitDirections_aux_first v xs).map Fin.val).getD 0)

local notation "pivotIndex" => constraintsBoundedOnCircuitDirections_aux_choiceIndex

private theorem constraintsBoundedOnCircuitDirections_aux_first_selects {n : ℕ} (v : Vec ℤ n) :
    Selects (fun j ↦ .idx j.val) (pivotIndex v) := by
  intro j xs
  by_cases hj : v j = 0
  · exact .inl (by simp [constraintsBoundedOnCircuitDirections_aux_choiceIndex,
      constraintsBoundedOnCircuitDirections_aux_first, hj])
  · exact .inr (by simp [constraintsBoundedOnCircuitDirections_aux_choiceIndex,
      constraintsBoundedOnCircuitDirections_aux_first, hj])

private theorem constraintsBoundedOnCircuitDirections_aux_first_index
    {v : ∀ u, Vec ℤ (n u)} (h : SP E (fun u ↦ .heights (v u))) :
    SP E (fun u ↦ pivotIndex (v u) (List.finRange (n u))) := by
  refine h.len.finRange.select (g := fun u ↦ pivotIndex (v u)) (zero E)
    (fun _ ↦ constraintsBoundedOnCircuitDirections_aux_first_selects _) ?_
  intro D l a xs h₁ h₂
  have hp := ((h.pull l).entry (j := a) h₁).eqQ (zeroQ D)
  refine (hp.ite h₂ h₁).congr fun i ↦ ?_
  by_cases he : v i.1 (a i) = 0 <;>
    simp [constraintsBoundedOnCircuitDirections_aux_choiceIndex,
      constraintsBoundedOnCircuitDirections_aux_first, he]

private theorem constraintsBoundedOnCircuitDirections_aux_tableauAdvance
    (hm : SP E (fun u ↦ rowTableau (M u)))
    (hr : SP E (fun u ↦ .idx (r u).val)) :
    SP E (fun u ↦ rowTableau (IP.Elimination.advance (M u) (r u))) := by
  let v := fun u (j : Fin (n u)) ↦ M u (.inl (r u)) (.inl j)
  let c := fun u ↦ constraintsBoundedOnCircuitDirections_aux_first (v u) (List.finRange (n u))
  have hv : SP E (fun u ↦ .heights (v u)) := hm.fst.fst.line hr
  have ha := hv.len.any (R := fun u j ↦ v u j ≠ 0) fun D l hi ↦
    (((hv.pull l).entry hi).eqQ (zeroQ D)).neg.iff fun _ ↦ by simp
  have hb := ha.iff (B := fun u ↦ (c u).isSome) fun _ ↦ by
    simp [c, constraintsBoundedOnCircuitDirections_aux_first]
  refine hb.branchOn ?_ ?_
  · intro D l
    let j := fun i : {u // (c u).isSome} ↦ (c i.1).get i.2
    have hc : SP D (fun i ↦ .idx (j i).val) := by
      refine ((constraintsBoundedOnCircuitDirections_aux_first_index hv).pull l).congr fun i ↦ ?_
      change Value.idx (((c i.1).map Fin.val).getD 0) = _
      rw [← Option.some_get i.2]
      rfl
    have step := constraintsBoundedOnCircuitDirections_aux_tableauReduce (hm.pull l) (hr.pull l) hc
    refine step.congr fun i ↦ ?_
    unfold IP.Elimination.advance
    rw [show (List.finRange (n i.1)).find?
        (fun j ↦ decide (M i.1 (.inl (r i.1)) (.inl j) ≠ 0)) = some (j i) from
      (Option.some_get i.2).symm]
  · intro _ l
    refine (hm.pull l).congr fun i ↦ ?_
    unfold IP.Elimination.advance
    rw [show (List.finRange (n i.1)).find?
        (fun j ↦ decide (M i.1 (.inl (r i.1)) (.inl j) ≠ 0)) = none from
      Option.not_isSome_iff_eq_none.mp i.2]

private theorem constraintsBoundedOnCircuitDirections_aux_tu_width
    {p n : ℕ} {A : Mat ℤ p n} (ha : TotallyUnimodular A) :
    (Value.mat (overQ A)).width ≤ 3 := by
  refine Value.mat_width fun i j ↦ ?_
  have hv : (A i j).natAbs ≤ 1 := by
    obtain ⟨_, _⟩ := abs_le.mp ((sign_iff_abs_le _).mp (ha.apply i j))
    omega
  change RationalTape.ratSize ((A i j : ℤ) : ℚ) ≤ 3
  simp only [RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size hv) 1) (Nat.size 1)

private theorem constraintsBoundedOnCircuitDirections_aux_tableau_width
    {p n : ℕ} {M : Tableau p n} (hm : TotallyUnimodular M) :
    (rowTableau M).width ≤ 3 :=
  max_le
    (max_le (constraintsBoundedOnCircuitDirections_aux_tu_width (hm.submatrix _ _))
      (constraintsBoundedOnCircuitDirections_aux_tu_width (hm.submatrix _ _)))
    (max_le (constraintsBoundedOnCircuitDirections_aux_tu_width (hm.submatrix _ _))
      (constraintsBoundedOnCircuitDirections_aux_tu_width (hm.submatrix _ _)))

private def constraintsBoundedOnCircuitDirections_aux_stage {p n : ℕ} (T : Mat ℤ p n) (k : ℕ) :=
  ((List.finRange p).take k).foldl advance (start T)

private theorem constraintsBoundedOnCircuitDirections_aux_next_stage {p n : ℕ} (T : Mat ℤ p n) (i : Fin p) :
    constraintsBoundedOnCircuitDirections_aux_stage T (i.val + 1) =
      advance (constraintsBoundedOnCircuitDirections_aux_stage T i.val) i := by
  have hi : i.val < (List.finRange p).length := by simp
  simp [constraintsBoundedOnCircuitDirections_aux_stage,List.take_succ_eq_append_getElem hi,List.foldl_append]

end

section
variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ} {T : ∀ u, Mat ℤ (p u) (n u)}

local notation "rowTableau" => constraintsBoundedOnCircuitDirections_aux_tableau
local notation "rowStage" => constraintsBoundedOnCircuitDirections_aux_stage

private theorem constraintsBoundedOnCircuitDirections_aux_storage (hp : Time E.N p) (hn : Time E.N n)
    (ht : ∀ u, TotallyUnimodular (T u)) :
    Storage E p (fun u k ↦ rowTableau (rowStage (T u) k)) (fun _ _ _ ↦ True) := by
  constructor
  · have hr := (hn.add hn).add (.const 1)
    have hs := (hp.add hp).add (.const 1)
    have ha := ((hp.mul hr).add hp).add (.const 1)
    have hb := ((hp.mul hs).add hp).add (.const 1)
    have hc := ((hn.mul hr).add hn).add (.const 1)
    have hd := ((hn.mul hs).add hn).add (.const 1)
    simp only [constraintsBoundedOnCircuitDirections_aux_tableau, Value.words, Value.mat_words]
    exact ((((ha.add hb).add (.const 1)).add ((hc.add hd).add (.const 1))).add
      (.const 1)).pull Sigma.fst
  · refine (Small.const 3).mono fun i ↦ constraintsBoundedOnCircuitDirections_aux_tableau_width ?_
    exact ((good_start (ht i.1)).scan _).tu

private theorem constraintsBoundedOnCircuitDirections_aux_scan (ha : SP E (fun u ↦ .mat (overQ (T u))))
    (hn : SP E (fun u ↦ .idx (n u))) (ht : ∀ u, TotallyUnimodular (T u)) :
    SP E (fun u ↦ rowTableau (finish (T u))) := by
  have hh := ha.len.fold (constraintsBoundedOnCircuitDirections_aux_tableauStart ha hn)
    (constraintsBoundedOnCircuitDirections_aux_storage (E := E) ha.len.idx_time hn.idx_time ht)
  refine (hh ?_).congr fun u ↦ ?_
  · intro _ _ hi hm
    exact (constraintsBoundedOnCircuitDirections_aux_tableauAdvance hm hi).congr fun i ↦
      congrArg rowTableau (constraintsBoundedOnCircuitDirections_aux_next_stage _ _).symm
  · rw [constraintsBoundedOnCircuitDirections_aux_stage, List.take_of_length_le (by simp), finish]

private theorem constraintsBoundedOnCircuitDirections_aux_prices {v : ∀ u, Fractions (n u)}
    (hv : SP E (fun u ↦ .fractions (v u)))
    (hd : SP E (fun u ↦ .mat (overQ (decode (T u)))))
    (hp : SP E (fun u ↦ .idx (p u))) :
    SP E (fun u ↦ .fractions (constraintsBoundedOnCircuitDirections_aux_cost (T u) (v u))) := by
  have h := clearProgram hv
  refine Run.both (P := fun _ _ ↦ True) ?_ (hp.vector fun _ l _ ↦ (factors hv).pull l)
  refine hp.vector fun _ l hj ↦ ?_
  exact ((h.pull l).dot ((hd.pull l).matrixColumn hj)).congr fun i ↦
    congrArg Value.rat ((Int.castRingHom ℚ).map_dotProduct
      (clearVec (v i.1)) ((decode (T i.1)).col i.2)).symm

private theorem constraintsBoundedOnCircuitDirections_aux_product
    {k : Ω → ℕ} {W : ∀ u, Mat ℤ (k u) (n u)}
    (hw : SP E (fun u ↦ .mat (overQ (W u))))
    (hd : SP E (fun u ↦ .mat (overQ (decode (T u)))))
    (hp : SP E (fun u ↦ .idx (p u))) :
    SP E (fun u ↦ .integerMatrix (W u * decode (T u))) := by
  have f : SP E (fun u ↦ .mat (overQ (W u) * overQ (decode (T u)))) := by
    refine hw.len.vec fun _ l hi ↦ (hp.pull l).vector fun _ r hj ↦ ?_
    exact (((hw.pull l).line hi).pull r).dot ((hd.pull (r.trans l)).matrixColumn hj)
  exact f.congr fun i ↦ congrArg Value.mat (castMM _ _).symm

private theorem constraintsBoundedOnCircuitDirections_aux_labels {L : ∀ u, Labelling.{0} (n u)}
    (hl : SP E (fun u ↦ (L u).input))
    (hd : SP E (fun u ↦ .mat (overQ (decode (T u)))))
    (hp : SP E (fun u ↦ .idx (p u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .labels (L u).e fun j ↦ evaluate (L u).γ ((decode (T u)).col j)) := by
  refine (hp.integer hs).vec fun D l hj ↦ ?_
  have h : SP D (fun i ↦ .heights ((decode (T i.1)).col i.2)) :=
    (hd.pull l).matrixColumn hj
  exact (hl.pull l).evaluateZ h (l.silent hs)

variable {I : Ω → RowIntervalProblem} {Q : ∀ u, AdditionalRows (I u).n}

private theorem constraintsBoundedOnCircuitDirections_aux_prepare
    (h : SP E (fun u ↦ (Q u).input (I u).input))
    (ht : ∀ u, TotallyUnimodular (I u).T) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ (rowExtra (I u) (Q u)).input (rowBase (I u)).input) := by
  have hb := h.fst
  have hl := hb.fst
  have hc := hb.snd.snd.snd.snd
  have hm := constraintsBoundedOnCircuitDirections_aux_scan (T := fun u ↦ (I u).T) hb.snd.fst hc.fst.len ht
  have hd : SP E (fun u ↦ .mat (overQ (decode (I u).T))) :=
    minus (A := fun u ↦ shift (I u).T) hm.snd.snd
  have hp := hb.snd.fst.len
  have hg := constraintsBoundedOnCircuitDirections_aux_labels hl hd hp hs
  have cost := constraintsBoundedOnCircuitDirections_aux_prices hc hd hp
  have w := constraintsBoundedOnCircuitDirections_aux_product (W := fun u ↦ (Q u).w) h.snd.fst hd hp
  have sys := hm.fst.snd.both (hp.zeroHeights.both
    (hb.snd.snd.fst.both (hb.snd.snd.snd.fst.both cost)))
  have lab := (hl.fst.integer hs).pair (hg.pair (hl.snd.snd.integer hs))
  exact (lab.pair (sys.integer hs)).pair ((w.both h.snd.snd).integer hs)

end

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → RowIntervalProblem} {a : ∀ u, Answer (I u).p}

/-- Recover the point and, when present, the improving direction. Neither
payload is inspected on an infeasible reply. -/
private theorem constraintsBoundedOnCircuitDirections_aux_restore
    (h : SP E (fun u ↦ (I u).input))
    (ha : SP E (fun u ↦ .ipAnswer (a u)))
    (ht : ∀ u, TotallyUnimodular (I u).T) :
    SP E (fun u ↦ .ipAnswer (rowRecover (I u) (a u))) := by
  have hm := constraintsBoundedOnCircuitDirections_aux_scan (T := fun u ↦ (I u).T)
    h.snd.fst h.snd.snd.snd.snd.fst.len ht
  have hd : SP E (fun u ↦ .integerMatrix (decode (I u).T)) :=
    minus (A := fun u ↦ shift (I u).T) hm.snd.snd
  have shape (u) : ∃ (b c : Bool) (y z : Vec ℤ (I u).p),
      a u = if b then (if c then .unbounded y z else .optimal y) else .infeasible := by
    cases a u with
    | infeasible => exact ⟨false,false,0,0,rfl⟩
    | optimal y => exact ⟨true,false,y,0,rfl⟩
    | unbounded y z => exact ⟨true,true,y,z,rfl⟩
  choose b c y z e using shape
  let payload := fun u ↦ if c u then (Value.integerVector (y u)).pair (.integerVector (z u))
    else Value.integerVector (y u)
  have reply : SP E (fun u ↦ .pair (.bit (b u))
      (if b u then .pair (.bit (c u)) (payload u) else .bit false)) :=
    ha.congr fun u ↦ by rw [e]; unfold payload; cases b u <;> cases c u <;> rfl
  apply reply.fst.holds.branchOn
  · intro D l
    have ok : SP D (fun i ↦ .pair (.bit (c i.val)) (payload i.val)) :=
      (reply.snd.pull l).congr fun i ↦ ite_eq_left i.2
    apply ok.fst.holds.branchOn
    · intro F r
      have pair : SP F (fun i ↦ .pair (.integerVector (y i.val.val)) (.integerVector (z i.val.val))) :=
        (ok.snd.pull r).congr fun i ↦ ite_eq_left i.2
      have mat := hd.pull (r.trans l)
      have v := (mat.matrixVecZ pair.fst).both (mat.matrixVecZ pair.snd)
      exact ((Run.yes F).both ((Run.yes F).both v)).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    intro F r
    have point : SP F (fun i ↦ .integerVector (y i.val.val)) :=
      (ok.snd.pull r).congr fun i ↦ ite_eq_right i.2
    have v := (hd.pull (r.trans l)).matrixVecZ point
    exact ((Run.yes F).both ((Run.no F).both v)).congr fun i ↦ by
      rw [e, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  intro D l
  exact ((Run.no D).both (Run.no D)).congr fun i ↦ by rw [e, ite_eq_right i.2]; rfl

end

private structure constraintsBoundedOnCircuitDirections_aux_Data where
  I : RowIntervalProblem
  Q : AdditionalRows I.n
  tu : TotallyUnimodular I.T

local notation "RowData" => constraintsBoundedOnCircuitDirections_aux_Data

private def constraintsBoundedOnCircuitDirections_aux_size (u : RowData) := u.I.size + u.Q.count
private def constraintsBoundedOnCircuitDirections_aux_input (u : RowData) := u.Q.input u.I.input
private def constraintsBoundedOnCircuitDirections_aux_query (u : RowData) :=
  (rowExtra u.I u.Q).input (rowBase u.I).input

local notation "rowSize" => constraintsBoundedOnCircuitDirections_aux_size
local notation "rowSource" => constraintsBoundedOnCircuitDirections_aux_input
local notation "rowQuery" => constraintsBoundedOnCircuitDirections_aux_query

private theorem constraintsBoundedOnCircuitDirections_aux_words :
    Time rowSize (fun u ↦ (rowSource u).words) := by
  have hp : Time rowSize (fun u ↦ u.I.p) :=
    Small.base.mono fun u ↦ by
      unfold constraintsBoundedOnCircuitDirections_aux_size RowIntervalProblem.size
      omega
  have hn : Time rowSize (fun u ↦ u.I.n) :=
    Small.base.mono fun u ↦ by
      unfold constraintsBoundedOnCircuitDirections_aux_size RowIntervalProblem.size
      omega
  have hm : Time rowSize (fun u ↦ u.I.L.m) :=
    Small.base.mono fun u ↦ by
      unfold constraintsBoundedOnCircuitDirections_aux_size RowIntervalProblem.size
      omega
  have hk : Time rowSize (fun u ↦ u.Q.count) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have pair := fun {x y : RowData → ℕ} (a : Time rowSize x) (b : Time rowSize y) ↦
    (a.add b).add (.const 1)
  have v := pair hn hn
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  have mat := ((hp.mul v).add hp).add (.const 1)
  have extra := ((hk.mul v).add hk).add (.const 1)
  have ends := ((hp.mul (.const 3)).add hp).add (.const 1)
  have more := ((hk.mul (.const 3)).add hk).add (.const 1)
  refine (pair (pair lab (pair mat (pair ends (pair ends (pair v v)))))
    (pair extra (pair more more))).mono fun u ↦ ?_
  have eq {n : ℕ} (f : Fin n → Option ℤ) : (Value.ends f).words = n * 3 + n + 1 := by
    simp [Value.ends, Value.words, Value.endpoint]
  have ma {p n : ℕ} (A : Mat ℤ p n) : (Value.integerMatrix A).words = p * (n+n+1)+p+1 :=
    Value.mat_words (overQ A)
  simp only [constraintsBoundedOnCircuitDirections_aux_input, AdditionalRows.input,
    RowIntervalProblem.input, rowInput,
    Value.fractions, Value.integerVector, Value.words, ma, eq, Value.rats_words]
  have := labelWords u.I.L
  omega

private def constraintsBoundedOnCircuitDirections_aux_env :=
  make rowSize rowSource constraintsBoundedOnCircuitDirections_aux_words
local notation "rowEnv" => constraintsBoundedOnCircuitDirections_aux_env

/- With no variables, the fractions array can be empty. Test the endpoints
against zero using subtraction and locate the identity in the group table. -/
section
open scoped Classical

private def constraintsBoundedOnCircuitDirections_aux_nil (u : RowData) : Answer u.I.n :=
  if Within u.I.lower u.I.upper 0 ∧ Within u.Q.lower u.Q.upper 0 ∧ (0 : u.I.L.G) = u.I.L.r
  then .optimal u.I.c.num else .infeasible

private theorem constraintsBoundedOnCircuitDirections_aux_nil_correct (u : RowData) (hn : u.I.n = 0) :
    u.I.Correct u.Q (constraintsBoundedOnCircuitDirections_aux_nil u) := by
  have eq (x : Vec ℤ u.I.n) : x = 0 := funext fun i ↦ by have := i.isLt; omega
  unfold constraintsBoundedOnCircuitDirections_aux_nil
  split
  next h =>
    refine ⟨?_,fun y _ ↦ by rw [eq y, eq u.I.c.num]⟩
    simpa only [eq u.I.c.num, AdditionalRows.Allows, mulVec_zero, evaluate,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero] using h
  next h =>
    intro x hx
    apply h
    simpa only [eq x, AdditionalRows.Allows, mulVec_zero, evaluate,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero] using hx

theorem testZeroEndpoints {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
    {l r : ∀ u, Vec (Option ℤ) (n u)}
    (hl : Seed.SP E (fun u ↦ .ends (l u))) (hr : Seed.SP E (fun u ↦ .ends (r u))) :
    Seed.SP E (fun u ↦ .bit (decide (Within (l u) (r u) 0))) := by
  have lo := hl.len.all (R := fun u i ↦ (l u i).getD 0 ≤ 0) fun _ f hi ↦ by
    have b := ((hl.pull f).get (i := fun i ↦ i.2) hi).snd
    exact (b.leQ (b.subQ b)).iff fun _ ↦ by simp
  have hi := hr.len.all (R := fun u i ↦ 0 ≤ (r u i).getD 0) fun _ f hi ↦ by
    have b := ((hr.pull f).get (i := fun i ↦ i.2) hi).snd
    exact ((b.subQ b).leQ b).iff fun _ ↦ by simp
  refine (lo.conj hi).iff fun u ↦ and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
  · cases l u i <;> simp
  · cases r u i <;> simp

private theorem constraintsBoundedOnCircuitDirections_aux_nil_program :
    Act rowEnv (fun u ↦ .ipAnswer (constraintsBoundedOnCircuitDirections_aux_nil u)) := by
  have h : Seed.SP rowEnv rowSource := Seed.Run.arg _
  have ends := testZeroEndpoints h.fst.snd.snd.fst h.fst.snd.snd.snd.fst
  have extra := testZeroEndpoints h.snd.snd.fst h.snd.snd.snd
  have label : Seed.SP rowEnv (fun u ↦ .bit (decide ((0 : u.I.L.G) = u.I.L.r))) :=
    ((Seed.labellingGroup h.fst.fst).fst.eq h.fst.fst.snd.snd).iff fun _ ↦ by
      simp [← Fin.ext_iff]
  have opt := (Seed.Run.yes rowEnv).both
    ((Seed.Run.no rowEnv).both h.fst.snd.snd.snd.snd.fst)
  have fail := (Seed.Run.no rowEnv).both (Seed.Run.no rowEnv)
  have program : Seed.SP rowEnv (fun u ↦ .ipAnswer (constraintsBoundedOnCircuitDirections_aux_nil u)) := by
    refine ((ends.conj (extra.conj label)).ite opt fail).congr fun u ↦ ?_
    unfold constraintsBoundedOnCircuitDirections_aux_nil
    split <;> rfl
  have src : Act rowEnv rowSource := Act.arg _ rfl
  obtain ⟨_,tab⟩ := src.fst.fst.fst
  obtain ⟨_,same⟩ := src
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ (u.I.L.e.symm 0).pos) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) program
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

end

private abbrev constraintsBoundedOnCircuitDirections_aux_Pos := {u : RowData // 0 < u.I.n}
local notation "RowPos" => constraintsBoundedOnCircuitDirections_aux_Pos
private abbrev constraintsBoundedOnCircuitDirections_aux_Reply := (u : RowPos) × Answer u.val.I.p
local notation "RowReply" => constraintsBoundedOnCircuitDirections_aux_Reply

private def constraintsBoundedOnCircuitDirections_aux_arg (v : RowReply) :=
  Value.pair (rowSource v.1.val) (.ipAnswer v.2)
local notation "rowArg" => constraintsBoundedOnCircuitDirections_aux_arg

private theorem constraintsBoundedOnCircuitDirections_aux_arg_words :
    Time (fun v : RowReply ↦ rowSize v.1.val) (fun v ↦ (rowArg v).words) := by
  have h := constraintsBoundedOnCircuitDirections_aux_words.pull (fun v : RowReply ↦ v.1.val)
  have hp : Time (fun v : RowReply ↦ rowSize v.1.val) (fun v ↦ v.1.val.I.p) :=
    Small.base.mono fun _ ↦ by
      unfold constraintsBoundedOnCircuitDirections_aux_size RowIntervalProblem.size
      omega
  refine ((h.add ((hp.mul (.const 4)).add (.const 7))).add (.const 1)).mono ?_
  rintro ⟨u,a⟩
  cases a <;> simp only [constraintsBoundedOnCircuitDirections_aux_arg, Value.ipAnswer,
    Value.words, Value.integerVector, Value.rats_words] <;> omega

private def constraintsBoundedOnCircuitDirections_aux_positive := (rowEnv).on (fun u ↦ 0 < u.I.n)
private def constraintsBoundedOnCircuitDirections_aux_post :=
  make (fun v : RowReply ↦ rowSize v.1.val) rowArg
    constraintsBoundedOnCircuitDirections_aux_arg_words
local notation "rowPosEnv" => constraintsBoundedOnCircuitDirections_aux_positive
local notation "rowPostEnv" => constraintsBoundedOnCircuitDirections_aux_post

private theorem constraintsBoundedOnCircuitDirections_aux_pre_act :
    Act rowPosEnv (fun u ↦ rowQuery u.val) := by
  have h : Act rowPosEnv (fun u ↦ rowSource u.val) := Act.arg _ rfl
  have a : SP rowPosEnv (fun u ↦ rowSource u.val) := Run.arg _
  exact Act.beginInteger (E := rowPosEnv) h h.fst.snd.snd.snd.snd (fun u ↦ u.2)
    (constraintsBoundedOnCircuitDirections_aux_prepare (E := rowPosEnv)
      (I := fun u ↦ u.val.I) (Q := fun u ↦ u.val.Q)
      a (fun u ↦ u.val.tu) (fun _ ↦ rfl))

private theorem constraintsBoundedOnCircuitDirections_aux_post_act :
    Act rowPostEnv (fun v ↦ .ipAnswer (rowRecover v.1.val.I v.2)) := by
  have h : Act rowPostEnv rowArg := Act.arg _ rfl
  have a : SP rowPostEnv rowArg := Run.arg _
  exact Act.begin (E := rowPostEnv) (fun _ ↦ rfl) h h.fst.fst.snd.snd.snd.snd (fun v ↦ v.1.2)
    (constraintsBoundedOnCircuitDirections_aux_restore (E := rowPostEnv)
      (I := fun v ↦ v.1.val.I) (a := fun v ↦ v.2)
      a.fst.fst a.snd (fun v ↦ v.1.val.tu))

private def constraintsBoundedOnCircuitDirections_aux_dimension (u : RowData) :=
  (rowBase u.I).size + (rowExtra u.I u.Q).count
local notation "rowDim" => constraintsBoundedOnCircuitDirections_aux_dimension
local notation "rowNil" => constraintsBoundedOnCircuitDirections_aux_nil

/-- Charge the call on the transformed instance exactly once. Its output has
polynomially many words even if the integers in those words have large width. -/
private theorem constraintsBoundedOnCircuitDirections_aux_program (q : ICode) :
    ∃ (p : ICode) (l : ℕ), 0 < l ∧
      (∀ u : RowData, u.I.n = 0 →
        ∃ b, IExec p (rowSource u) b (.ipAnswer (rowNil u)) ∧
          b.time ≤ (rowSize u + 2)^l ∧ b.bits ≤ (rowSize u + (rowSource u).width + 2)^l) ∧
      (∀ (u : RowPos) (a : Answer u.val.I.p) (t : Cost),
        IExec q (rowQuery u.val) t (.ipAnswer a) →
        ∃ b, IExec p (rowSource u.val) b (.ipAnswer (rowRecover u.val.I a)) ∧
          rowDim u.val + 2 ≤ (rowSize u.val + 2)^l ∧
          rowDim u.val + (rowQuery u.val).width + 2 ≤
            (rowSize u.val + (rowSource u.val).width + 2)^l ∧
          b.time ≤ (rowSize u.val + 2)^l + t.time ∧
          b.bits ≤ ((rowSize u.val + (rowSource u.val).width + 2)^l + t.bits)^l) := by
  have arg : Act rowEnv rowSource := Act.arg _ rfl
  have test : Act rowEnv (fun u ↦ .bit (decide (u.I.n = 0))) :=
    arg.fst.snd.snd.snd.snd.fst.len.empty
  obtain ⟨check, f, hf, ft, fw⟩ := test
  obtain ⟨nil, g, hg, gt, gw⟩ := constraintsBoundedOnCircuitDirections_aux_nil_program
  obtain ⟨same, i, hi, it, iw⟩ := arg
  obtain ⟨prep, j, hj, jt, jw⟩ := constraintsBoundedOnCircuitDirections_aux_pre_act
  obtain ⟨post, k, hk, kt, kw⟩ := constraintsBoundedOnCircuitDirections_aux_post_act
  let code := ICode.branch check nil (.comp (.pair same (.comp prep q)) post)
  obtain ⟨l₀,h₀⟩ := Time.bound ((ft.add gt).add (.const 1))
  obtain ⟨l₁,h₁⟩ := fw.max gw
  have dims : Time (rowPosEnv).N (fun u ↦ rowDim u.val) :=
    (Small.base.add Small.base).mono fun u ↦ by
      change u.val.I.p + u.val.I.p + u.val.I.L.m + u.val.Q.count ≤
        rowSize u.val + rowSize u.val
      unfold constraintsBoundedOnCircuitDirections_aux_size RowIntervalProblem.size
      omega
  have pairCost : Time (rowPostEnv).N (fun v ↦
      (Cost.formPair (rowSource v.1.val) (.ipAnswer v.2)).time) := by
    have h := constraintsBoundedOnCircuitDirections_aux_arg_words
    refine ((h.add h).pow 2).mono fun v ↦ Nat.pow_le_pow_left ?_ _
    simp only [constraintsBoundedOnCircuitDirections_aux_arg, Value.words]
    omega
  let π := fun v : RowReply ↦ v.1.val
  -- Include the joins and the additive constant in the dimension bound.
  have stageTime := (((ft.add it).pull π).add (jt.pull Sigma.fst)).add kt
  obtain ⟨l₂,h₂⟩ := Time.bound (((stageTime.add pairCost).add (dims.pull Sigma.fst)).add (.const 6))
  have stageBits := (((fw.max iw).max (rowEnv).width).pull
    (Subtype.val : RowPos → RowData)).max jw
  obtain ⟨l₃,h₃⟩ := ((stageBits.add dims.of_time).add Small.base).add (.const 2)
  obtain ⟨l₄,h₄⟩ := kw
  let l := l₀ + l₁ + l₂ + l₃ + l₄ + 1
  have hl : 0 < l := Nat.succ_pos _
  refine ⟨code, l, hl, ?_, ?_⟩
  · intro u hn
    have flag := hf u
    simp only [decide_eq_true hn] at flag
    refine ⟨_, .branchT flag (hg u), (h₀ u).trans ?_, (h₁ u (rowSource u).width le_rfl).trans ?_⟩
    · exact Nat.pow_le_pow_right (by omega) (show l₀ ≤ l by unfold l; omega)
    · exact Nat.pow_le_pow_right (by omega) (show l₁ ≤ l by unfold l; omega)
  intro u a t ht
  let v : RowReply := ⟨u,a⟩
  have flag := hf u.val
  simp only [decide_eq_false (Nat.ne_of_gt u.property)] at flag
  have run : IExec code (rowSource u.val) _
      (.ipAnswer (rowRecover u.val.I a)) :=
    .branchF flag (.comp (.pair (hi u.val) (.comp (hj u) ht)) (hk v))
  have time : (f u.val).time + (i u.val).time + (j u).time + (k v).time +
      (Cost.formPair (rowSource u.val) (.ipAnswer a)).time + rowDim u.val + 6 ≤
      (rowSize u.val + 2)^l :=
    (h₂ v).trans (Nat.pow_le_pow_right (by omega) (show l₂ ≤ l by unfold l; omega))
  have bits : max (max (max (f u.val).bits (i u.val).bits) (rowSource u.val).width) (j u).bits +
      rowDim u.val + rowSize u.val + 2 ≤ (rowSize u.val + (rowSource u.val).width + 2)^l :=
    (h₃ u (rowSource u.val).width le_rfl).trans
      (Nat.pow_le_pow_right (by omega) (show l₃ ≤ l by unfold l; omega))
  have queryWidth : (rowQuery u.val).width ≤ (j u).bits :=
    (Seed.Euclidean.integer_sized (hj u)).2.2.2.2
  have replyWidth : (Value.ipAnswer a).width ≤ t.bits :=
    (Seed.Euclidean.integer_sized ht).2.2.2.2
  refine ⟨_,run,by omega,by omega,?_,?_⟩
  · simp only [Cost.join, Cost.pair]
    omega
  let B := (rowSize u.val + (rowSource u.val).width + 2)^l + t.bits
  have small : rowSize u.val + (rowArg v).width + 2 ≤ B := by
    simp only [B, constraintsBoundedOnCircuitDirections_aux_arg, v, Value.width]
    omega
  have last : (k v).bits ≤ B^l :=
    (h₄ v (rowArg v).width le_rfl).trans
      ((Nat.pow_le_pow_left small l₄).trans
        (Nat.pow_le_pow_right (by omega) (show l₄ ≤ l by unfold l; omega)))
  refine max_le ?_ (max_le ?_ last)
  · apply le_trans _ (Nat.le_self_pow hl.ne' B)
    unfold B
    omega
  simp only [Cost.pair, Cost.join, Cost.formPair, Value.width]
  apply le_trans _ (Nat.le_self_pow hl.ne' B)
  unfold B
  omega

private theorem constraintsBoundedOnCircuitDirections_aux_charge
    {x y t l d C : ℕ} (hx : 0 < x) (hy : y ≤ x^l) (ht : t ≤ C * y^d) :
    x^l + t ≤ (1 + C) * x^(l + l * d) := by
  have h : y^d ≤ x^(l + l * d) := by
    refine (Nat.pow_le_pow_left hy d).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hx (Nat.le_add_left ..)
  rw [add_mul, one_mul]
  exact Nat.add_le_add (Nat.pow_le_pow_right hx (Nat.le_add_right ..))
    (ht.trans (Nat.mul_le_mul_left C h))

/-- Corollary 10.4 (Constraints bounded on circuit directions).
For full-column-rank TU T, impose intervals on Tx and up to k integral forms bounded by β on
circuit directions of T. One deterministic program gives the outputs of Theorem 1.1
in strongly polynomial time for each fixed G. The time and register-size
degrees are computable functions of |G|. -/
theorem constraintsBoundedOnCircuitDirections (k β : ℕ) :
    ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (I : RowIntervalProblem) (Q : AdditionalRows I.n),
        (I.L.G ≃+ G) → Q.count ≤ k → TotallyUnimodular I.T →
        (overQ I.T).rank = I.n → I.BoundedOnCircuitDirections Q β →
        Solves q (d I.L.m) (e I.L.m) (I.size + Q.count) (Q.input I.input) (I.Correct Q) C := by
  obtain ⟨q,d,e,hd,he,hq⟩ := constraintsBoundedOnCircuits k β
  obtain ⟨p,l,hl,empty,call⟩ := constraintsBoundedOnCircuitDirections_aux_program q
  refine ⟨p, fun m ↦ l + l * d m, fun m ↦ (l + l * e m) * l, ?_, ?_, ?_⟩
  · exact Primrec.nat_add.to_comp.comp (.const l) (Primrec.nat_mul.to_comp.comp (.const l) hd)
  · exact Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (.const l)
      (Primrec.nat_mul.to_comp.comp (.const l) he)) (.const l)
  intro G _ _
  obtain ⟨C,hC⟩ := hq G
  let K := (1 + C) + (1 + C)^l
  refine ⟨K, ?_⟩
  intro I Q iso hk ht hr hb
  let u : RowData := ⟨I,Q,ht⟩
  by_cases hn : I.n = 0
  · obtain ⟨b,run,bt,bw⟩ := empty u hn
    have hK : 0 < K := by unfold K; omega
    refine ⟨b,_,run,(Seed.Integral.noCalls run).1,?_,?_,rowNil u,rfl,
      constraintsBoundedOnCircuitDirections_aux_nil_correct u hn⟩
    · exact bt.trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right l (l * d I.L.m))).trans
        (Nat.le_mul_of_pos_left _ hK))
    have hle : l ≤ (l + l * e I.L.m) * l :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact bw.trans ((Nat.pow_le_pow_right (by omega) hle).trans (Nat.le_mul_of_pos_left _ hK))
  have solve := hC (rowBase I) (rowExtra I Q) iso hk (presentation_tu ht)
    (constraintsBoundedOnCircuitDirections_aux_bound I Q ht hr hb)
  obtain ⟨t,_,run,_,tt,tw,a,rfl,ha⟩ := solve
  obtain ⟨b,exec,dim,width,bt,bw⟩ := call ⟨u,Nat.pos_of_ne_zero hn⟩ a t run
  refine ⟨b,_,exec,(Seed.Integral.noCalls exec).1,?_,?_,rowRecover I a,rfl,
    constraintsBoundedOnCircuitDirections_aux_correct I Q ht hr a ha⟩
  · have h := constraintsBoundedOnCircuitDirections_aux_charge (x := rowSize u + 2) (by omega) dim
      (show t.time ≤ C * (rowDim u + 2)^(d I.L.m) from tt)
    exact bt.trans (h.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  have h := constraintsBoundedOnCircuitDirections_aux_charge
    (x := rowSize u + (rowSource u).width + 2) (by omega) width
    (show t.bits ≤ C * (rowDim u + (rowQuery u).width + 2)^(e I.L.m) from tw)
  have z := bw.trans (Nat.pow_le_pow_left h l)
  rw [mul_pow, ← pow_mul] at z
  exact z.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

end GroupConstrainedIP

end GroupOptimization
