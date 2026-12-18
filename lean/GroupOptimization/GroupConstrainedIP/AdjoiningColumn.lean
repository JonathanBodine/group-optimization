import GroupOptimization.GroupConstrainedIP.Lemmas.AdjoiningAColumnAndRankOneChanges

/-!
# Theorem 15.1. Adjoining a column
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- Data for Theorem 15.1. L contains the original labels γ and target r.
Fₜ, γₜ and cₜ describe the appended variable. Its cost is the sole entry of a
one-element fraction array. The two optional integral endpoints need not be ordered. -/
structure Column (p n : ℕ) where
  L : Labelling.{0} n
  F : Matrix (Fin p) (Fin n) ℤ
  b : Fin p → ℤ
  c : Fractions n
  Fₜ : Fin p → ℤ
  γₜ : L.G
  cₜ : Fractions 1
  ℓₜ : Option ℤ
  uₜ : Option ℤ
  D : ℕ

/-- Theorem 15.1 uses the same input and answer for (1.2) as Theorems 1.4 and 1.5. -/
def ordinary (L : Labelling.{0} n) (F : Matrix (Fin p) (Fin n) ℤ)
    (b : Fin p → ℤ) (c : Fractions n) : StrictIP.Data :=
  ⟨p, n, L, F, b, c⟩

namespace Column

variable (X : Column p n)

/-- Theorem 15.1 gives a positive bound on minors of order rank(F). -/
def Bounded : Prop :=
  1 ≤ X.D ∧ RankMinors X.F X.D

/-- Theorem 15.1 appends the new column, label, cost and endpoints to (1.2).
The final input is the unary index D occupying D + 1 words. -/
def input : Value :=
  .pair (.pair (ordinary X.L X.F X.b X.c).input
    (.pair (.integerVector X.Fₜ) (.pair (.groupIndex X.L.e X.γₜ)
      (.pair (.fractions X.cₜ) (.pair (.endpoint X.ℓₜ) (.endpoint X.uₜ)))))) (.idx X.D)

/-- Theorem 15.1 outputs. In y = (x,t) the first n entries are x and the last is t.
The same convention splits each improving direction into (z,w). -/
def Correct : Answer (n + 1) → Prop :=
  Outcome (fun y ↦
      let x := fun i : Fin n ↦ y i.castSucc
      let t := y (Fin.last n)
      (∀ i, (X.F *ᵥ x) i + t * X.Fₜ i ≤ X.b i) ∧
        (∀ l, X.ℓₜ = some l → l ≤ t) ∧ (∀ u, X.uₜ = some u → t ≤ u) ∧
        evaluate X.L.γ x + t • X.γₜ = X.L.r)
    (fun y ↦
      let z := fun i : Fin n ↦ y i.castSucc
      let w := y (Fin.last n)
      (∀ i, (X.F *ᵥ z) i + w * X.Fₜ i ≤ 0) ∧
        (∀ l, X.ℓₜ = some l → 0 ≤ w) ∧ (∀ u, X.uₜ = some u → w ≤ 0) ∧
        evaluate X.L.γ z + w • X.γₜ = 0)
    (fun y ↦ evaluate X.c.val (fun i ↦ y i.castSucc) + y (Fin.last n) • X.cₜ.val 0)

/-- Theorem 15.1 treats a solver for (1.2) as a hypothesis. Each call can change b, c
and r. The solver always uses the original F and γ. -/
abbrev Solver := (Fin p → ℤ) → Fractions n → X.L.G → Answer n

/-- The solver in Theorem 15.1 must supply exactly the outputs of Theorem 1.1.
No tie-breaking rule or optimal value is assumed. -/
def IsSolver (solve : X.Solver) : Prop :=
  ∀ b c r, (ordinary { X.L with r := r } X.F b c).problem.Correct (solve b c r)

/-- Theorem 15.1. An `ask` takes a complete (1.2) input with the original F and γ.
Only the solver's internal work is external. Charge the request and answer words,
count the call and record the reply width. Bound each request using only the original
dimensions, D, group order and input width, even after receiving large replies. -/
def solverCall (solve : X.Solver) (width : ℕ) (request : Value) (cost : Cost)
    (reply : Value) : Prop :=
  request.width ≤ width ∧
  ∃ b c r, request = (ordinary { X.L with r := r } X.F b c).input ∧
    reply = .ipAnswer (solve b c r) ∧ cost = .answer request reply

/-- Theorem 15.1. The integer program computes every loop count, forms any pair of
saved data and a reply, and returns a correct answer. `cost.calls` counts actual requests,
and `cost.seen` is the largest register width in their replies. -/
def Reduces (P : ICode) (d e : ℕ) (solve : X.Solver) : Prop :=
  let s := (overQ X.F).rank
  let size := p + n + X.L.m + X.D
  let requestWidth := (size + X.input.width + 2)^e
  IWithRequests (X.solverCall solve requestWidth) P X.input fun cost out ↦
    cost.calls ≤ 2 * (s + X.L.m) * X.D + 1 ∧
    cost.time ≤ (size + 2)^d ∧
    cost.bits ≤ (size + X.input.width + cost.seen + 2)^e ∧
    ∃ a, out = .ipAnswer a ∧ X.Correct a

end Column

/-- Theorem 15.1. The same two programs work for every finite abelian group.
For each fixed G and family H of matrices and labels, the bounds may depend on G.
The additive equivalence translates the numbered labels. -/
def Preserves (base enlarged : ICode) (G : Type) [AddCommGroup G] [Fintype G] (a : ℕ)
    (H : ∀ {p n : ℕ}, Matrix (Fin p) (Fin n) ℤ → (Fin n → G) → Prop) : Prop :=
  (∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (g : L.G ≃+ G)
    (F : Matrix (Fin p) (Fin n) ℤ) (b : Fin p → ℤ) (c : Fractions n), H F (g ∘ L.γ) →
      let I := ordinary L F b c
      Solves base d e I.size I.input I.problem.Correct) →
  ∃ d e : ℕ, ∀ {p n : ℕ} (X : Column p n) (g : X.L.G ≃+ G),
    H X.F (g ∘ X.L.γ) → X.Bounded → X.D ≤ (p + n + 2)^a →
    Solves enlarged d e (p + n + X.L.m) X.input X.Correct

open Polyhedra GroupOptimization.GroupConstrainedIP.Localization Certificates
open scoped Classical

/-! ### From Claim 15.A to a list of integer slices

The localization program supplies an optimum for the working objective and,
when the objective has changed, an improving direction for the original cost.
Only the integer points in the clipped last-coordinate interval need be queried. -/

private def adjoiningColumn_aux_radius (X : Column p n) := ((overQ X.F).rank + X.L.m) * X.D

private def adjoiningColumn_aux_feas (X : Column p n) (x : Vec ℤ n) (t : ℤ) :=
  (∀ i, (X.F *ᵥ x) i + t * X.Fₜ i ≤ X.b i) ∧
  (∀ l, X.ℓₜ = some l → l ≤ t) ∧ (∀ u, X.uₜ = some u → t ≤ u) ∧
  evaluate X.L.γ x + t • X.γₜ = X.L.r

private def adjoiningColumn_aux_dir (X : Column p n) (z : Vec ℤ n) (r : ℤ) :=
  (∀ i, (X.F *ᵥ z) i + r * X.Fₜ i ≤ 0) ∧
  (∀ l, X.ℓₜ = some l → 0 ≤ r) ∧ (∀ u, X.uₜ = some u → r ≤ 0) ∧
  evaluate X.L.γ z + r • X.γₜ = 0

private def adjoiningColumn_aux_price (X : Column p n) (x : Vec ℤ n) (t : ℤ) :=
  evaluate X.c.val x + t • X.cₜ.val 0

private theorem adjoiningColumn_aux_cast (X : Column p n) (x : Vec ℤ n) (t : ℤ) :
    good X.F X.Fₜ X.b X.ℓₜ X.uₜ X.L X.γₜ x t ↔ adjoiningColumn_aux_feas X x t := by
  have e : overQ X.F *ᵥ intVec ℚ x = intVec ℚ (X.F *ᵥ x) := (cast_mulVec _ _).symm
  simp only [good, ColumnRelaxed, e, Pi.le_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    intVec, ← Int.cast_mul, ← Int.cast_add, Int.cast_le, adjoiningColumn_aux_feas]
  tauto

private theorem adjoiningColumn_aux_value (X : Column p n) (x : Vec ℤ n) (t : ℤ) :
    cost X.c X.cₜ (intVec ℚ x) t = adjoiningColumn_aux_price X x t := by
  rw [cost, adjoiningColumn_aux_price, evaluate_eq_dot, zsmul_eq_mul, mul_comm (t : ℚ)]
  rfl

/-- Iterate the translation in the localization certificate. The homogeneous inequalities
follow even when the starting point has slack. -/
private theorem adjoiningColumn_aux_direction (X : Column p n) (z : Vec ℤ n) (r : ℤ)
    (hg : evaluate X.L.γ z + r • X.γₜ = 0)
    (move : ∀ x t, ColumnRelaxed X.F X.Fₜ X.b X.ℓₜ X.uₜ x t →
      ColumnRelaxed X.F X.Fₜ X.b X.ℓₜ X.uₜ (x + intVec ℚ z) (t+r))
    (x : Vec ℤ n) (t : ℤ) (hx : adjoiningColumn_aux_feas X x t) : adjoiningColumn_aux_dir X z r := by
  have step (y : Vec ℤ n) (s : ℤ) (hy : adjoiningColumn_aux_feas X y s) : adjoiningColumn_aux_feas X (y+z) (s+r) := by
    obtain ⟨ha,hb⟩ := (adjoiningColumn_aux_cast X y s).mpr hy
    apply (adjoiningColumn_aux_cast _ _ _).mp
    refine ⟨?_, ?_⟩
    · have he : intVec ℚ (y+z) = intVec ℚ y + intVec ℚ z := by ext; simp [intVec]
      rw [he, Int.cast_add]
      exact move _ _ ha
    have he : evaluate X.L.γ (y+z) = evaluate X.L.γ y + evaluate X.L.γ z := by
      simp [evaluate,add_smul,Finset.sum_add_distrib]
    rw [he,add_smul,add_add_add_comm,hb,hg,add_zero]
  have iterate (k : ℕ) : adjoiningColumn_aux_feas X (x + (k : ℤ) • z) (t + k * r) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      simpa only [Nat.cast_succ,add_smul,one_smul,add_mul,one_mul,← add_assoc] using step _ _ ih
  have slope (a d b : ℤ) (h : ∀ k : ℕ, a + k*d ≤ b) : d ≤ 0 := by
    by_contra! hd
    specialize h ((b-a).toNat+1)
    have : (↑((b-a).toNat+1 : ℕ) : ℤ) ≤ ↑((b-a).toNat+1 : ℕ) * d :=
      le_mul_of_one_le_right (by omega) (by omega)
    omega
  refine ⟨fun i ↦ slope ((X.F *ᵥ x) i + t * X.Fₜ i) _ (X.b i) ?_, ?_, ?_, hg⟩
  · intro k
    have h := (iterate k).1 i
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  · intro l hl
    have h := slope (-t) (-r) (-l) (fun k ↦ by
      have := (iterate k).2.1 l hl
      linarith)
    omega
  exact fun u hu ↦ slope t r u (fun k ↦ (iterate k).2.2.1 u hu)

/-- The two flags record success of the relaxation and the switch to zero cost.
The encoding omits the unused fields in the infeasible and bounded cases. -/
private structure adjoiningColumn_aux_Plan (X : Column p n) where
  ok : Bool
  v : Fractions n
  s : Fractions 1
  zero : Bool
  z : Vec ℤ n
  r : ℤ

section
variable {X : Column p n} (S : adjoiningColumn_aux_Plan X)

private def adjoiningColumn_aux_saved :=
  if S.zero then Value.pair (.integerVector S.z) (.rat S.r) else .bit false

private def adjoiningColumn_aux_raw :=
  Value.pair (.bit S.ok) (if S.ok then
    .pair (.bit S.zero) (.pair (.pair (.fractions S.v) (.fractions S.s)) (adjoiningColumn_aux_saved S))
    else .bit false)

private def adjoiningColumn_aux_work :=
  if S.zero then (⟨0,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩ : Fractions n) else X.c

private def adjoiningColumn_aux_score (x : Vec ℤ n) (t : ℤ) :=
  if S.zero then (0 : ℚ) else adjoiningColumn_aux_price X x t

private def adjoiningColumn_aux_window : Window 1 :=
  let a := ⌈S.s.val 0⌉ - (adjoiningColumn_aux_radius X : ℤ)
  let b := ⌊S.s.val 0⌋ + (adjoiningColumn_aux_radius X : ℤ)
  ⟨fun _ ↦ max a (X.ℓₜ.getD a), fun _ ↦ min b (X.uₜ.getD b)⟩

private def adjoiningColumn_aux_ticks : List ℤ :=
  if S.ok then ((adjoiningColumn_aux_window S).choices (2 * adjoiningColumn_aux_radius X) 0).map (fun v ↦ v 0) else []

private theorem adjoiningColumn_aux_count :
    (adjoiningColumn_aux_ticks S).length ≤ 2 * ((overQ X.F).rank + X.L.m) * X.D + 1 := by
  rw [mul_assoc 2, adjoiningColumn_aux_ticks]
  split
  · rw [List.length_map]; exact Window.choices_length ..
  exact Nat.zero_le _

private theorem adjoiningColumn_aux_mem (t : ℤ) :
    t ∈ adjoiningColumn_aux_ticks S ↔ S.ok = true ∧ |(t : ℚ) - S.s.val 0| ≤ (adjoiningColumn_aux_radius X : ℚ) ∧
      (∀ l, X.ℓₜ = some l → l ≤ t) ∧ (∀ u, X.uₜ = some u → t ≤ u) := by
  have h : (adjoiningColumn_aux_window S).Short (2 * adjoiningColumn_aux_radius X) := by
    intro i
    have := Int.floor_le_ceil (S.s.val 0)
    simp only [adjoiningColumn_aux_window]
    omega
  rw [adjoiningColumn_aux_ticks]
  split
  next ho =>
    have he : t ∈ ((adjoiningColumn_aux_window S).choices (2 * adjoiningColumn_aux_radius X) 0).map (fun v ↦ v 0) ↔
        (adjoiningColumn_aux_window S).lo 0 ≤ t ∧ t ≤ (adjoiningColumn_aux_window S).hi 0 := by
      constructor
      · intro ht
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
        obtain ⟨z,hl,hu,rfl⟩ := (Window.mem_choices h).mp hy
        simpa using And.intro hl hu
      exact fun ⟨hl,hu⟩ ↦ List.mem_map.mpr ⟨_, (Window.mem_choices h).mpr
        ⟨t,hl,hu,rfl⟩, Pi.single_eq_same ..⟩
    have eq : |(t : ℚ) - S.s.val 0| ≤ (adjoiningColumn_aux_radius X : ℚ) ↔
        ⌈S.s.val 0⌉ - (adjoiningColumn_aux_radius X : ℤ) ≤ t ∧
          t ≤ ⌊S.s.val 0⌋ + (adjoiningColumn_aux_radius X : ℤ) := by
      rw [abs_le, sub_le_iff_le_add (a := ⌈_⌉), Int.ceil_le,
        ← sub_le_iff_le_add (a := t), Int.le_floor]
      push_cast
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [he, eq, and_iff_right ho]
    cases hl : X.ℓₜ <;> cases hu : X.uₜ <;>
      simp [adjoiningColumn_aux_window,hl,hu,max_le_iff,le_min_iff] <;> tauto
  next ho => simp [ho]

private def adjoiningColumn_aux_Valid : Prop :=
  (S.ok = false → S.zero = false) ∧
  (S.zero = true → adjoiningColumn_aux_price X S.z S.r < 0 ∧
    ∀ x t, adjoiningColumn_aux_feas X x t → adjoiningColumn_aux_dir X S.z S.r) ∧
  (S.ok = true → ∀ z, X.F *ᵥ z ≤ 0 → 0 ≤ evaluate (adjoiningColumn_aux_work S).val z) ∧
  ((∃ x t, adjoiningColumn_aux_feas X x t) → ∃ x t, adjoiningColumn_aux_feas X x t ∧ t ∈ adjoiningColumn_aux_ticks S ∧
    ∀ y r, adjoiningColumn_aux_feas X y r → adjoiningColumn_aux_score S x t ≤ adjoiningColumn_aux_score S y r)

/-- A negative-cost direction on a slice could be added to the relaxation
optimum without changing its last coordinate. -/
private theorem adjoiningColumn_aux_nonneg (hp : ColumnRelaxed X.F X.Fₜ X.b X.ℓₜ X.uₜ S.v.val (S.s.val 0))
    (hm : ∀ x t, ColumnRelaxed X.F X.Fₜ X.b X.ℓₜ X.uₜ x t →
      (if S.zero then 0 else cost X.c X.cₜ S.v.val (S.s.val 0)) ≤
        (if S.zero then 0 else cost X.c X.cₜ x t))
    (z : Vec ℤ n) (hz : X.F *ᵥ z ≤ 0) : 0 ≤ evaluate (adjoiningColumn_aux_work S).val z := by
  have he : overQ X.F *ᵥ intVec ℚ z ≤ 0 := by
    rw [show overQ X.F *ᵥ intVec ℚ z = intVec ℚ (X.F *ᵥ z) from (cast_mulVec _ _).symm]
    intro i
    change ((X.F *ᵥ z) i : ℚ) ≤ 0
    exact_mod_cast (show (X.F *ᵥ z) i ≤ (0 : ℤ) from hz i)
  have hf : ColumnRelaxed X.F X.Fₜ X.b X.ℓₜ X.uₜ (S.v.val + intVec ℚ z) (S.s.val 0) := by
    refine ⟨?_,hp.2⟩
    rw [mulVec_add]
    exact (add_le_add_left (add_le_of_nonpos_right he) _).trans hp.1
  specialize hm _ _ hf
  cases hs : S.zero
  · simp only [hs, Bool.false_eq_true, ite_false, cost, dotProduct_add,
      add_le_add_iff_right, le_add_iff_nonneg_right] at hm
    simp only [adjoiningColumn_aux_work,hs,Bool.false_eq_true,ite_false,evaluate_eq_dot]
    exact hm
  simp [adjoiningColumn_aux_work, hs, evaluate, Fractions.val]

private theorem adjoiningColumn_aux_plan {out : Value}
    (h : LocalizationWithDirection X.L X.γₜ
      (ColumnRelaxed X.F X.Fₜ X.b X.ℓₜ X.uₜ) (cost X.c X.cₜ) (adjoiningColumn_aux_radius X) out) :
    ∃ T : adjoiningColumn_aux_Plan X, out = adjoiningColumn_aux_raw T ∧ adjoiningColumn_aux_Valid T := by
  rcases h with ⟨rfl,he⟩ | ⟨v,s,b,w,rfl,hp,hd,hm,hn⟩
  · refine ⟨⟨false,X.c,X.cₜ,false,0,0⟩,rfl,fun _ ↦ rfl,by simp,by simp,?_⟩
    rintro ⟨x,t,hx⟩
    exact (he ⟨_,_,((adjoiningColumn_aux_cast _ _ _).mpr hx).1⟩).elim
  obtain ⟨z,r,hw,hr⟩ : ∃ z : Vec ℤ n, ∃ r : ℤ,
      w = (if b then Value.pair (.integerVector z) (.rat r) else .bit false) ∧
      (b = true → adjoiningColumn_aux_price X z r < 0 ∧
        ∀ x t, adjoiningColumn_aux_feas X x t → adjoiningColumn_aux_dir X z r) := by
    split at hd
    · obtain ⟨z,r,hw,hg,hc,ht⟩ := hd
      rw [adjoiningColumn_aux_value] at hc
      exact ⟨z,r,by rw [ite_eq_left ‹b = true›]; exact hw,fun _ ↦ ⟨hc,adjoiningColumn_aux_direction X z r hg ht⟩⟩
    · exact ⟨0,0,by rw [ite_eq_right ‹¬ b = true›]; exact hd,fun e ↦ (‹¬ b = true› e).elim⟩
  let T : adjoiningColumn_aux_Plan X := ⟨true,v,s,b,z,r⟩
  refine ⟨T,by rw [hw]; rfl, by simp [T],hr,fun _ ↦ adjoiningColumn_aux_nonneg T hp hm,?_⟩
  rintro ⟨y,k,hy⟩
  obtain ⟨x,t,hx,ht,ho⟩ := hn ⟨_,_,(adjoiningColumn_aux_cast X y k).mpr hy⟩
  have f := (adjoiningColumn_aux_cast X x t).mp hx
  refine ⟨x,t,f,(adjoiningColumn_aux_mem T t).mpr ⟨rfl,ht,f.2.1,f.2.2.1⟩,fun a d ha ↦ ?_⟩
  have h' := ho a d ((adjoiningColumn_aux_cast X a d).mpr ha)
  simp only [adjoiningColumn_aux_value] at h'
  exact h'
end

section
variable {X : Column p n} (S : adjoiningColumn_aux_Plan X)

/-! ### Correctness for arbitrary choices of slice minimizers -/

private abbrev adjoiningColumn_aux_Index := Fin (adjoiningColumn_aux_ticks S).length

private def adjoiningColumn_aux_rhs (X : Column p n) (t : ℤ) : Vec ℤ p := fun i ↦ X.b i - t * X.Fₜ i

private def adjoiningColumn_aux_query (t : ℤ) :=
  ordinary { X.L with r := X.L.r - t • X.γₜ } X.F (adjoiningColumn_aux_rhs X t) (adjoiningColumn_aux_work S)

private def adjoiningColumn_aux_reply (y : Option (Vec ℤ n)) : Answer n :=
  match y with
  | none => .infeasible
  | some x => .optimal x

private theorem adjoiningColumn_aux_reduce (hv : adjoiningColumn_aux_Valid S) (t : ℤ)
    (ht : t ∈ adjoiningColumn_aux_ticks S)
    (a : Answer n) (ha : (adjoiningColumn_aux_query S t).problem.Correct a) :
    ∃ y : Option (Vec ℤ n), a = adjoiningColumn_aux_reply y := by
  cases a with
  | infeasible => exact ⟨none,rfl⟩
  | optimal x => exact ⟨some x,rfl⟩
  | unbounded x z =>
    have h := hv.2.2.1 ((adjoiningColumn_aux_mem S t).mp ht).1 z ha.2.1.1
    exact (h.not_gt ha.2.2).elim

private theorem adjoiningColumn_aux_slice (t : ℤ) (ht : t ∈ adjoiningColumn_aux_ticks S) (x : Vec ℤ n) :
    (adjoiningColumn_aux_query S t).problem.Feasible x ↔ adjoiningColumn_aux_feas X x t := by
  obtain ⟨_,_,hl,hu⟩ := (adjoiningColumn_aux_mem S t).mp ht
  simp [adjoiningColumn_aux_query,ordinary,StrictIP.Data.problem,Inequalities.plain,Inequalities.Feasible,
    Within,adjoiningColumn_aux_feas,eq_sub_iff_add_eq]
  exact ⟨fun ⟨h,g⟩ ↦ ⟨fun i ↦ le_sub_iff_add_le.mp (h i),hl,hu,g⟩,
    fun ⟨h,_,_,g⟩ ↦ ⟨fun i ↦ le_sub_iff_add_le.mpr (h i),g⟩⟩

private def adjoiningColumn_aux_pick (f : adjoiningColumn_aux_Index S → Option (Vec ℤ n)) :=
  Graphic.cheapest (fun i ↦ (f i).isSome = true)
    (fun i ↦ adjoiningColumn_aux_score S ((f i).getD 0) ((adjoiningColumn_aux_ticks S).get i))

private def adjoiningColumn_aux_result (f : adjoiningColumn_aux_Index S → Option (Vec ℤ n)) : Answer (n+1) :=
  match adjoiningColumn_aux_pick S f with
  | none => .infeasible
  | some i =>
    let w := attach ((f i).getD 0) ((adjoiningColumn_aux_ticks S).get i)
    if S.zero then .unbounded w (attach S.z S.r) else .optimal w

private def adjoiningColumn_aux_replies (f : adjoiningColumn_aux_Index S → Option (Vec ℤ n)) :=
  ∀ i, (adjoiningColumn_aux_query S ((adjoiningColumn_aux_ticks S).get i)).problem.Correct
    (adjoiningColumn_aux_reply (f i))

private theorem adjoiningColumn_aux_correct (hv : adjoiningColumn_aux_Valid S)
    (f : adjoiningColumn_aux_Index S → Option (Vec ℤ n))
    (hf : adjoiningColumn_aux_replies S f) : X.Correct (adjoiningColumn_aux_result S f) := by
  have witness (a : Vec ℤ n) (b : ℤ) (ha : adjoiningColumn_aux_feas X a b) :
      ∃ i, (f i).isSome = true ∧
        adjoiningColumn_aux_score S ((f i).getD 0) ((adjoiningColumn_aux_ticks S).get i) ≤
          adjoiningColumn_aux_score S a b := by
    obtain ⟨x,t,hx,ht,ho⟩ := hv.2.2.2 ⟨a,b,ha⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    have h := hf i
    have hx' := (adjoiningColumn_aux_slice S _ ((adjoiningColumn_aux_ticks S).get_mem i) x).mpr hx
    cases hfi : f i with
    | none =>
      rw [hfi] at h
      exact (h x hx').elim
    | some y =>
      rw [hfi] at h
      refine ⟨i, by rw [hfi]; rfl, le_trans ?_ (ho _ _ ha)⟩
      rw [hfi]
      have hc : evaluate (adjoiningColumn_aux_work S).val y ≤ evaluate (adjoiningColumn_aux_work S).val x := h.2 x hx'
      cases he : S.zero
      · simp only [adjoiningColumn_aux_work,he,Bool.false_eq_true,ite_false] at hc
        simp only [adjoiningColumn_aux_score,he,Bool.false_eq_true,ite_false,
          adjoiningColumn_aux_price,Option.getD_some]
        exact add_le_add_left hc _
      simp [adjoiningColumn_aux_score,he]
  unfold adjoiningColumn_aux_result
  cases he : adjoiningColumn_aux_pick S f with
  | none =>
    intro y hy
    obtain ⟨i,hi,_⟩ := witness (drop y) (y (Fin.last n)) hy
    exact Graphic.cheapest_none (show Graphic.cheapest _ _ = none from he) i hi
  | some i =>
    obtain ⟨hi,hc⟩ := Graphic.cheapest_some (show Graphic.cheapest _ _ = some i from he)
    let x := (f i).getD 0
    let t := (adjoiningColumn_aux_ticks S).get i
    have hx : adjoiningColumn_aux_feas X x t := by
      have h := hf i
      apply (adjoiningColumn_aux_slice S _ ((adjoiningColumn_aux_ticks S).get_mem i) x).mp
      have eq : f i = some x := by
        unfold x
        change (f i).isSome = true at hi
        cases e : f i <;> simp_all only [Option.isSome_none, Bool.false_eq_true,
          Option.getD_some]
      rw [eq] at h
      exact h.1
    change X.Correct (if S.zero then .unbounded (attach x t) (attach S.z S.r)
      else .optimal (attach x t))
    split
    next hz =>
      obtain ⟨hn,hd⟩ := hv.2.1 hz
      simp only [Column.Correct,Outcome,first,last]
      exact ⟨hx, hd x t hx, hn⟩
    next hz =>
      simp only [Column.Correct,Outcome,first,last]
      refine ⟨hx,fun y hy ↦ ?_⟩
      obtain ⟨j,hj,hw⟩ := witness (drop y) (y (Fin.last n)) hy
      have h : adjoiningColumn_aux_score S x t ≤ adjoiningColumn_aux_score S (drop y) (y (Fin.last n)) :=
        (hc j hj).trans hw
      simp only [adjoiningColumn_aux_score,ite_eq_right hz] at h
      exact h
end

/-! ### Preparing all solver inputs before any reply is read -/

private def adjoiningColumn_aux_scalar (z : ℤ) := Value.rat z

section
variable {X : Column p n} (S : adjoiningColumn_aux_Plan X)

private def adjoiningColumn_aux_header :=
  Value.pair X.input (.pair (.pair (.bit S.zero) (adjoiningColumn_aux_saved S))
    (.list adjoiningColumn_aux_scalar (adjoiningColumn_aux_ticks S)))

private def adjoiningColumn_aux_requests (i : adjoiningColumn_aux_Index S) :=
  (adjoiningColumn_aux_query S ((adjoiningColumn_aux_ticks S).get i)).input

private def adjoiningColumn_aux_packet :=
  Value.pair (adjoiningColumn_aux_header S)
    (.vec (adjoiningColumn_aux_ticks S).length (adjoiningColumn_aux_requests S))

private def adjoiningColumn_aux_answers (f : adjoiningColumn_aux_Index S → Option (Vec ℤ n)) :=
  Value.vec (adjoiningColumn_aux_ticks S).length fun i ↦ .ipAnswer (adjoiningColumn_aux_reply (f i))

end

section
variable {Ω : Type*} {E : Env Ω} {m k : Ω → ℕ}
  {X : ∀ u, Column (m u) (k u)} {S : ∀ u, adjoiningColumn_aux_Plan (X u)}

private theorem adjoiningColumn_aux_locInput (hx : SP E (fun u ↦ (X u).input)) :
    SP E (fun u ↦ localizationInput (X u).L (X u).F (X u).Fₜ (X u).b (X u).D
      (X u).c (X u).cₜ (X u).γₜ (X u).ℓₜ (X u).uₜ) := by
  have a := hx.fst.fst
  have b := a.snd.snd.fst
  have lo : SP E (fun u ↦ .ends (fun _ : Fin (m u) ↦ none)) := by
    refine b.len.vec fun D _ _ ↦ (Run.no D).both (Q := fun _ _ ↦ True) ?_
    exact (Run.zeroQ D).congr fun _ ↦ by simp
  have hi : SP E (fun u ↦ .ends (some ∘ (X u).b)) :=
    b.len.vec fun D l i ↦ (Run.yes D).both ((b.pull l).entry i)
  have h := hx.fst.snd
  exact (a.fst.both (a.snd.fst.both (lo.both (hi.both a.snd.snd.snd)))).both
    (hx.snd.both (h.fst.both (h.snd.snd.fst.both (h.snd.fst.both h.snd.snd.snd))))

private theorem adjoiningColumn_aux_round {s : Ω → Fractions 1} (hs : ∀ u, E.oracle u = silent)
    (hf : SP E (fun u ↦ .fractions (s u))) :
    ISP E (fun u ↦ .integerPair ⌈(s u).val 0⌉ ⌊(s u).val 0⌋) := by
  have hn := hf.fst.entry (j := fun _ ↦ 0) (Run.zero E)
  have hd : SP E (fun u ↦ .rat ((s u).den 0 : ℤ)) :=
    (hf.snd.entry (j := fun _ ↦ 0) (Run.zero E)).congr fun _ ↦ by simp
  have hp (u) : (0 : ℤ) < (s u).den 0 := by exact_mod_cast (s u).pos 0
  have neg : SP E (fun u ↦ .rat (-(s u).num 0 : ℤ)) :=
    hn.negQ.congr fun _ ↦ by simp
  have ha := ((neg.both hd).integer hs).divMod hp
  have hb := ((hn.both hd).integer hs).divMod hp
  refine (ha.pair hb).post hs fun D _ _ he _ ↦ ?_
  have c := (Run.arg D).congr fun u ↦ congrFun he u
  refine (c.fst.fst.negQ.both c.snd.fst).congr fun u ↦ ?_
  have hh : ⌈(s u).val 0⌉ = -⌊-(s u).val 0⌋ := by rw [Int.floor_neg,neg_neg]
  rw [Value.integerPair,hh,Fractions.val,← neg_div,Int.floor_div_natCast,Int.floor_div_natCast]
  simp only [← Int.cast_neg,Int.floor_intCast]

private theorem adjoiningColumn_aux_points (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ (X u).input)) (h : SP E (fun u ↦ .fractions (S u).s))
    (hok : ∀ u, (S u).ok = true) :
    ISP E (fun u ↦ .list adjoiningColumn_aux_scalar (adjoiningColumn_aux_ticks (S u))) := by
  have mat : SP E (fun u ↦ .mat (overQ (X u).F)) := hx.fst.fst.snd.fst
  have rad := (mat.matrixRank.add hx.fst.fst.fst.fst.len).mul hx.snd
  refine (adjoiningColumn_aux_round hs h).share hs fun D l a ↦ ?_
  have q := rad.castQ.pull l
  have ends := hx.fst.snd.snd.snd.snd.pull l
  have b := a.fst.subQ q
  have c := a.snd.addQ q
  have lo := b.maxQ (ends.fst.fst.holds.iteQ ends.fst.snd b)
  have hi := c.minQ (ends.snd.fst.holds.iteQ ends.snd.snd c)
  have w : SP D (fun u ↦ .window (adjoiningColumn_aux_window (S u))) := by
    refine Run.both (P := fun _ _ ↦ True) ((Run.one D).vector ?_) ((Run.one D).vector ?_)
    · intro _ r _
      exact (lo.pull r).congr fun i ↦ by
        cases e : (X i.1).ℓₜ <;> simp [adjoiningColumn_aux_window,adjoiningColumn_aux_radius,e,ordinary]
    · intro _ r _
      exact (hi.pull r).congr fun i ↦ by
        cases e : (X i.1).uₜ <;> simp [adjoiningColumn_aux_window,adjoiningColumn_aux_radius,e,ordinary]
  have hw := ISP.windowChoices (j := fun _ ↦ 0) (l.silent hs) w
    ((Run.const D 2).mul (rad.pull l)) (Run.zero D)
  refine hw.share (l.silent hs) fun F r rows ↦ ?_
  have ho := rows.listMap (A := fun _ ↦ Vec ℤ 1) (B := fun _ ↦ ℤ)
    (d := fun _ ↦ adjoiningColumn_aux_scalar) (f := fun _ x ↦ x 0)
    fun D' _ hv ↦ hv.entry (j := fun _ ↦ 0) (Run.zero D')
  exact (ho.integer (r.silent (l.silent hs))).congr fun u ↦ by
    rw [adjoiningColumn_aux_ticks,ite_eq_left (hok u)];rfl

/-- Shift the right-hand side by the full integer multiplier. For the group
operation it suffices to use its Euclidean remainder modulo the group order. -/
private theorem adjoiningColumn_aux_ask {t : Ω → ℤ} (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ (X u).input)) (h : SP E (fun u ↦ .bit (S u).zero))
    (ht : SP E (fun u ↦ adjoiningColumn_aux_scalar (t u))) :
    ISP E (fun u ↦ (adjoiningColumn_aux_query (S u) (t u)).input) := by
  have a := hx.fst.fst
  have b := a.snd.snd.fst
  have d := hx.fst.snd.fst
  have hb : SP E (fun u ↦ .integerVector (adjoiningColumn_aux_rhs (X u) (t u))) := by
    refine b.len.vector fun _ l i ↦ ?_
    exact (((b.pull l).entry i).subQ ((ht.pull l).mulQ ((d.pull l).entry i))).congr
      fun _ ↦ by simp [adjoiningColumn_aux_rhs,ordinary]
  have c := a.snd.snd.snd
  have one : SP E (fun u ↦ .rats (fun _ : Fin (k u) ↦ 1)) :=
    c.fst.len.vector fun D _ _ ↦ Run.oneQ D
  have hc : SP E (fun u ↦ .fractions (adjoiningColumn_aux_work (S u))) := by
    refine (h.holds.ite (c.fst.len.zeroHeights.both one) c).congr fun _ ↦ ?_
    unfold adjoiningColumn_aux_work
    split
    · simp only [Value.fractions, Nat.cast_one]; rfl
    rfl
  have g := a.fst.labellingGroup
  have hm : SP E (fun u ↦ .rat ((X u).L.m : ℤ)) :=
    g.snd.len.castQ.congr fun _ ↦ by simp [ordinary]
  have hp (u) : (0 : ℤ) < (X u).L.m := by exact_mod_cast ((X u).L.e.symm 0).pos
  refine (((ht.both hm).integer hs).divMod hp).share hs fun D l v ↦ ?_
  have hg := g.pull l
  have he := hg.zsmulMod (a := fun u ↦ (X u).γₜ) (hx.fst.snd.snd.fst.pull l) v.snd
  have hr := hg.groupSub (a := fun u ↦ (X u).L.r) (a.fst.snd.snd.pull l) he
  have hl := a.fst.pull l
  exact ((hl.fst.both (hl.snd.fst.both hr)).both
    ((a.snd.fst.both (hb.both hc)).pull l)).integer (l.silent hs)

private theorem adjoiningColumn_aux_batch (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ (X u).input)) (h : SP E (fun u ↦ adjoiningColumn_aux_raw (S u)))
    (hv : ∀ u, adjoiningColumn_aux_Valid (S u)) :
    ISP E (fun u ↦ adjoiningColumn_aux_packet (S u)) := by
  refine (h.fst.holds.integer hs).branch ?_ ?_
  · let C := fun u ↦ (S u).ok = true
    have l := E.on_lift C
    have hit (u : {u // C u}) : (S u.val).ok = true := u.property
    have v := (h.snd.pull l).congr fun u ↦ ite_eq_left (hit u)
    have a := hx.pull l
    have z := v.fst
    have y := z.both v.snd.snd
    refine (adjoiningColumn_aux_points (S := fun u ↦ S u.val) (l.silent hs) a v.snd.fst.snd hit).share
      (l.silent hs) fun D r ticks ↦ ?_
    have sd := r.silent (l.silent hs)
    refine (((a.pull r).both ((y.pull r).both ticks)).integer sd).pair
      ((ticks.len.integer sd).vec ?_)
    intro F j hi
    exact adjoiningColumn_aux_ask (S := fun u ↦ S u.1.val) (j.silent sd) ((a.pull r).pull j)
      ((z.pull r).pull j) ((ticks.pull j).listGet (i := fun i ↦ i.2) hi)
  · let C := fun u ↦ ¬(S u).ok = true
    let D := E.on C
    have l := E.on_lift C
    have empty := Run.nil D (A := fun _ ↦ ℤ) (fun _ ↦ adjoiningColumn_aux_scalar)
    have no := (Run.no D).both (Run.no D)
    refine ((((hx.pull l).both (no.both empty)).both empty).integer (l.silent hs)).congr ?_
    intro u
    have he : (S u.val).ok = false := Bool.eq_false_iff.mpr u.property
    have hz := (hv u.val).1 he
    have ht : adjoiningColumn_aux_ticks (S u.val) = [] := by simp [adjoiningColumn_aux_ticks,he]
    refine congrArg₂ Value.pair ?_ (Value.vec_eq (by simp [ht]) (fun i ↦ i.elim0))
    simp only [adjoiningColumn_aux_header,adjoiningColumn_aux_saved,hz,ht,Bool.false_eq_true,ite_false]
end

/-! ### Choosing a cheapest reply and restoring the last coordinate -/

section
variable {Ω : Type*} {E : Env Ω} {m k : Ω → ℕ}
  {X : ∀ u, Column (m u) (k u)} {S : ∀ u, adjoiningColumn_aux_Plan (X u)}
  {f : ∀ u, adjoiningColumn_aux_Index (S u) → Option (Vec ℤ (k u))}

private theorem adjoiningColumn_aux_read {y : ∀ u, Option (Vec ℤ (k u))}
    (hn : SP E (fun u ↦ .idx (k u)))
    (h : SP E (fun u ↦ .ipAnswer (adjoiningColumn_aux_reply (y u)))) :
    SP E (fun u ↦ .pair (.bit (y u).isSome) (.integerVector ((y u).getD 0))) := by
  have a : SP E (fun u ↦ .pair (.bit (y u).isSome) (if (y u).isSome then
      .pair (.bit false) (.integerVector ((y u).getD 0)) else .bit false)) :=
    h.congr fun u ↦ by cases y u <;> rfl
  refine a.fst.both (Q := fun _ _ ↦ True) (a.fst.holds.branchOn ?_ ?_)
  · intro D l
    exact ((a.snd.pull l).congr fun u ↦ ite_eq_left u.property).snd
  intro D l
  refine (hn.zeroHeights.pull l).congr fun u ↦ ?_
  have he : y u.val = none := Option.not_isSome_iff_eq_none.mp u.property
  rw [he];rfl

private theorem adjoiningColumn_aux_choose (hh : SP E (fun u ↦ adjoiningColumn_aux_header (S u)))
    (ha : SP E (fun u ↦ adjoiningColumn_aux_answers (S u) (f u))) :
    SP E (fun u ↦ .chosenIndex (adjoiningColumn_aux_pick (S u) (f u))) := by
  have c := hh.fst.fst.fst.snd.snd.snd
  have d := hh.fst.fst.snd.snd.snd.fst.fractionValues.entry (j := fun _ ↦ 0) (Run.zero E)
  have zn := hh.snd.fst.fst
  have t := hh.snd.snd
  have vr : SP E (fun u ↦ .vec (adjoiningColumn_aux_ticks (S u)).length fun i ↦
      .pair (.bit (f u i).isSome) (.integerVector ((f u i).getD 0))) :=
    ha.len.vec fun _ l i ↦ adjoiningColumn_aux_read (c.fst.len.pull l) ((ha.pull l).get (i := fun i ↦ i.2) i)
  refine Run.cheapestIndex (ok := fun u i ↦ (f u i).isSome = true) ?_ ?_
  · exact ha.len.vec fun _ l hi ↦ ((vr.pull l).get (i := fun i ↦ i.2) hi).fst.holds
  refine ha.len.vector fun D l hi ↦ ?_
  have y := ((vr.pull l).get (i := fun i ↦ i.2) hi).snd
  have vt := (t.pull l).listGet (i := fun i ↦ i.2) hi
  have a := ((c.fractionValues.pull l).dot y).addQ (vt.mulQ (d.pull l))
  exact ((zn.holds.pull l).iteQ (Run.zeroQ D) a).congr fun i ↦ by
    simp only [adjoiningColumn_aux_score,adjoiningColumn_aux_price,evaluate_eq_dot,zsmul_eq_mul];rfl

private theorem adjoiningColumn_aux_restore {x : ∀ u, Vec ℤ (k u + 1)}
    (hh : SP E (fun u ↦ adjoiningColumn_aux_header (S u))) (h : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .ipAnswer (if (S u).zero then
      .unbounded (x u) (attach (S u).z (S u).r) else .optimal (x u))) := by
  have z := hh.snd.fst
  refine z.fst.holds.branchOn ?_ ?_
  · intro D l
    have v := z.snd.pull l
    have w := v.congr fun u ↦ ite_eq_left u.property
    have a := attachProgram w.fst w.snd
    exact ((Run.yes D).both ((Run.yes D).both ((h.pull l).both a))).congr fun u ↦ by
      rw [ite_eq_left u.property]; rfl
  intro D l
  exact ((Run.yes D).both ((Run.no D).both (h.pull l))).congr fun u ↦ by
    rw [ite_eq_right u.property]; rfl

private theorem adjoiningColumn_aux_finish (hh : SP E (fun u ↦ adjoiningColumn_aux_header (S u)))
    (ha : SP E (fun u ↦ adjoiningColumn_aux_answers (S u) (f u))) :
    SP E (fun u ↦ .ipAnswer (adjoiningColumn_aux_result (S u) (f u))) := by
  have j := adjoiningColumn_aux_choose hh ha
  refine j.fst.holds.branchOn ?_ ?_
  · intro D l
    let J := fun u ↦ adjoiningColumn_aux_pick (S u) (f u)
    let i := fun u : {u // (J u).isSome = true} ↦ (J u.val).get u.property
    have eq (u : {u // (J u).isSome = true}) : J u.val = some (i u) :=
      (Option.some_get u.property).symm
    have hi : SP D (fun u ↦ .idx (i u).val) := (j.snd.pull l).congr fun u ↦ by
      change Value.idx (((J u.val).map Fin.val).getD 0) = _
      rw [eq];rfl
    have hx := (ha.pull l).get (i := i) hi
    have ht := (hh.snd.snd.pull l).listGet (i := i) hi
    have hn := hh.fst.fst.fst.snd.snd.snd.fst.len.pull l
    have hv := attachProgram (adjoiningColumn_aux_read hn hx).snd ht
    refine (adjoiningColumn_aux_restore (hh.pull l) hv).congr fun u ↦ ?_
    unfold adjoiningColumn_aux_result
    rw [show adjoiningColumn_aux_pick (S u.val) (f u.val) = _ from eq u]
    rfl
  intro D _
  refine ((Run.no D).both (Run.no D)).congr fun u ↦ ?_
  rw [adjoiningColumn_aux_result, Option.not_isSome_iff_eq_none.mp u.property]
  rfl
end

/-! ### Running the localization program and compiling the two silent stages -/

private def adjoiningColumn_aux_size (X : Column p n) := p + n + X.L.m + X.D

private def adjoiningColumn_aux_loc (X : Column p n) :=
  localizationInput X.L X.F X.Fₜ X.b X.D X.c X.cₜ X.γₜ X.ℓₜ X.uₜ

section
variable {Ω : Type*} {m k N : Ω → ℕ} {X : ∀ u, Column (m u) (k u)}
  {P : Ω → ℕ → Prop} {S : ∀ u, adjoiningColumn_aux_Plan (X u)}

private theorem adjoiningColumn_aux_words (hs : Time N (fun u ↦ adjoiningColumn_aux_size (X u))) :
    Time N (fun u ↦ (X u).input.words) := by
  have hm := hs.mono (x := m) fun u ↦ by unfold adjoiningColumn_aux_size;omega
  have hk := hs.mono (x := k) fun u ↦ by unfold adjoiningColumn_aux_size;omega
  have hg := hs.mono (x := fun u ↦ (X u).L.m) fun u ↦ by unfold adjoiningColumn_aux_size;omega
  have hd := hs.mono (x := fun u ↦ (X u).D) fun u ↦ by unfold adjoiningColumn_aux_size;omega
  have a := (hm.add hm).add (.const 1)
  have b := (hk.add hk).add (.const 1)
  have mat := ((hm.mul b).add hm).add (.const 1)
  have cells := ((hg.mul hg).add hg).add (.const 1)
  have grid := ((hg.mul cells).add hg).add (.const 1)
  have labels := ((hk.mul hg).add hk).add (.const 1)
  have lab := (grid.add ((labels.add hg).add (.const 1))).add (.const 1)
  refine (((((((lab.add mat).add a).add b).add b).add a).add hg).add hd |>.add
    (.const 40)).mono fun u ↦ ?_
  have ma : (Value.integerMatrix (X u).F).words = m u * (k u + k u + 1) + m u + 1 :=
    Value.mat_words (overQ (X u).F)
  have cell : (Value.groupIndex (X u).L.e (X u).γₜ).words ≤ (X u).L.m :=
    ((X u).L.e.symm (X u).γₜ).isLt
  have := labelWords (X u).L
  simp only [Column.input, ordinary, StrictIP.Data.input, Value.words, ma, Value.fractions,
    Value.integerVector, Value.rats_words, Value.endpoint]
  omega

private theorem adjoiningColumn_aux_start (hs : Time N (fun u ↦ adjoiningColumn_aux_size (X u)))
    (hb : ∀ u, (X u).Bounded) :
    ∃ (q : ICode) (T : ∀ u, adjoiningColumn_aux_Plan (X u)), (∀ u, adjoiningColumn_aux_Valid (T u)) ∧
      Seed.Integral.Runs N (fun u B ↦ (X u).input.width ≤ B) (fun u ↦ (X u).input)
        q (fun u ↦ adjoiningColumn_aux_packet (T u)) := by
  let E := make N (fun u ↦ (X u).input) (adjoiningColumn_aux_words hs)
  have arg : Act E (fun u ↦ (X u).input) := Act.arg _ rfl
  have inp : Act E (fun u ↦ adjoiningColumn_aux_loc (X u)) := by
    apply Act.begin (E := E) (fun _ ↦ rfl) arg arg.fst.snd.snd.snd.fst (fun _ ↦ Nat.one_pos)
    exact adjoiningColumn_aux_locInput (X := X) (Run.arg E)
  obtain ⟨q,d,e,hq⟩ := locatingLastCoordinate
  choose t out he _ ht hw hp using fun u ↦ hq (m u) (k u) (X u).D (X u).L (X u).F
    (X u).Fₜ (X u).b (X u).c (X u).cₜ (X u).γₜ (X u).ℓₜ (X u).uₜ (hb u).1 (hb u).2
  choose T hr hv using fun u ↦ adjoiningColumn_aux_plan (X := X u) (hp u)
  have raw : Act E (fun u ↦ adjoiningColumn_aux_raw (T u)) := by
    obtain ⟨_,a⟩ := inp
    have bound : Small N E.pre (fun u ↦ (adjoiningColumn_aux_loc (X u)).width) := a.out.2
    refine ⟨_,a.comp (q := q) ⟨t,?_,?_,?_⟩⟩
    · intro u; simpa only [hr u, adjoiningColumn_aux_loc] using he u
    · exact ((hs.add (.const 2)).pow d).mono fun u ↦ by simpa only [one_mul,adjoiningColumn_aux_size] using ht u
    exact (((hs.of_time.add bound).add (.const 2)).pow e).mono fun u ↦ by
      simpa only [one_mul,adjoiningColumn_aux_size,adjoiningColumn_aux_loc] using hw u
  obtain ⟨_,a⟩ := arg.pair raw
  let D : Env Ω := ⟨fun _ ↦ silent,N,fun u ↦ .pair (X u).input (adjoiningColumn_aux_raw (T u)),
    E.pre,a.out.1,a.out.2⟩
  have b : Act D (fun u ↦ adjoiningColumn_aux_packet (T u)) := by
    have arg' : Act D (fun u ↦ .pair (X u).input (adjoiningColumn_aux_raw (T u))) := Act.arg D rfl
    apply Act.beginInteger (E := D) arg' arg'.fst.fst.snd.snd.snd.fst (fun _ ↦ Nat.one_pos)
    have inp' : SP D (fun u ↦ .pair (X u).input (adjoiningColumn_aux_raw (T u))) := Run.arg _
    exact adjoiningColumn_aux_batch (fun _ ↦ rfl) inp'.fst inp'.snd hv
  obtain ⟨_,b⟩ := b
  exact ⟨_,T,hv,a.comp b⟩

private theorem adjoiningColumn_aux_endProgram {f : ∀ u, adjoiningColumn_aux_Index (S u) → Option (Vec ℤ (k u))}
    (hf : Seed.Integral.Fits N P (fun u ↦ .pair (adjoiningColumn_aux_header (S u)) (adjoiningColumn_aux_answers (S u) (f u)))) :
    ∃ q, Seed.Integral.Runs N P
      (fun u ↦ .pair (adjoiningColumn_aux_header (S u)) (adjoiningColumn_aux_answers (S u) (f u))) q
      (fun u ↦ .ipAnswer (adjoiningColumn_aux_result (S u) (f u))) := by
  let src := fun u ↦ Value.pair (adjoiningColumn_aux_header (S u)) (adjoiningColumn_aux_answers (S u) (f u))
  let E : Env Ω := ⟨fun _ ↦ silent,N,src,P,hf.1,hf.2⟩
  have a : Act E src := Act.arg E rfl
  have h : SP E src := Run.arg _
  exact Act.begin (E := E) (fun _ ↦ rfl) a a.fst.fst.fst.snd.snd.snd.fst
    (fun _ ↦ Nat.one_pos) (adjoiningColumn_aux_finish h.fst h.snd)
end

/-! ### A tabulation of solver calls

The silent parts retain their exact costs in the request semantics. A tabulation
uses the length of the prepared vector, including when that length is zero. -/

private abbrev adjoiningColumn_aux_Call := Value → Cost → Value → Prop

private def adjoiningColumn_aux_trace (c : adjoiningColumn_aux_Call) (q : ICode) (x : Value) (a : Cost) (y : Value) :=
  ∀ post, post a y → IWithRequests c q x post

section
variable {c : adjoiningColumn_aux_Call} {q q' : ICode} {x y z : Value} {a b : Cost}

private theorem adjoiningColumn_aux_tab {t : Fin n → Cost} {v : Fin n → Value}
    (body : ∀ i, adjoiningColumn_aux_trace c q (.pair x (.idx i.val)) (t i) (v i))
    (post : (Fin n → Cost) → (Fin n → Value) → Prop) (out : post t v) :
    tabRuns (IWithRequests c q) x n post := by
  induction n with
  | zero =>
    rw [tabRuns]
    rwa [show t = Fin.elim0 from funext fun i ↦ i.elim0,
      show v = Fin.elim0 from funext fun i ↦ i.elim0] at out
  | succ n ih =>
    rw [tabRuns]
    apply ih (v := Fin.init (α := fun _ ↦ Value) v) (t := Fin.init (α := fun _ ↦ Cost) t)
      (fun i ↦ body i.castSucc)
    apply body (Fin.last n)
    rwa [Fin.snoc_init_self (α := fun _ ↦ Value) v, Fin.snoc_init_self (α := fun _ ↦ Cost) t]

private theorem adjoiningColumn_aux_loop {v : ℕ → Value} {t : Fin n → Cost}
    (body : ∀ i : Fin n, adjoiningColumn_aux_trace c q (.pair x (.pair (.idx i.val) (v i.val)))
      (t i) (v (i.val+1)))
    (post : (Fin n → Cost) → Value → Prop) (out : post t (v n)) :
    loopRuns (IWithRequests c q) x (v 0) n post := by
  induction n with
  | zero =>
    rw [loopRuns]
    rwa [show t = Fin.elim0 from funext fun i ↦ i.elim0] at out
  | succ n ih =>
    rw [loopRuns]
    apply ih (t := Fin.init (α := fun _ ↦ Cost) t) (fun i ↦ body i.castSucc)
    apply body (Fin.last n)
    rwa [Fin.snoc_init_self (α := fun _ ↦ Cost) t]

private theorem adjoiningColumn_aux_compose (h : adjoiningColumn_aux_trace c q x a y)
    (k : adjoiningColumn_aux_trace c q' y b z) :
    adjoiningColumn_aux_trace c (.comp q q') x (.join a b) z := fun _ o ↦ h _ (k _ o)

private theorem adjoiningColumn_aux_pair (h : adjoiningColumn_aux_trace c q x a y)
    (k : adjoiningColumn_aux_trace c q' x b z) :
    adjoiningColumn_aux_trace c (.pair q q') x (.pair a b y z) (.pair y z) := fun _ o ↦ h _ (k _ o)

private theorem adjoiningColumn_aux_silent (h : IExec q x a y) : adjoiningColumn_aux_trace c q x a y := by
  induction h with
  | rational e => exact Seed.quiet e
  | divide hb hx hy => exact fun _ t ↦ ⟨_,_,.divide hb hx hy,t⟩
  | pair _ _ ih jh => exact adjoiningColumn_aux_pair ih jh
  | comp _ _ ih jh => exact adjoiningColumn_aux_compose ih jh
  | branchT _ _ ih jh | branchF _ _ ih jh =>
    intro post out
    rw [IWithRequests,RunSpec.branch]
    apply ih
    exact jh _ out
  | tab _ _ ih jh =>
    intro post out
    rw [IWithRequests,RunSpec.tab]
    apply ih
    exact adjoiningColumn_aux_tab jh _ out
  | @loop _ _ _ _ _ _ _ _ v _ _ _ ih jh kh =>
    intro post out
    rw [IWithRequests,RunSpec.loop]
    apply ih
    apply jh
    exact adjoiningColumn_aux_loop (v := v) kh _ out

private def adjoiningColumn_aux_map (q : ICode) : ICode :=
  .pair (.rational (.prim .fst)) (.comp (.rational (.prim .snd))
    (.tab (.rational (.prim .len)) (.comp (.rational (.prim .get)) q)))

private def adjoiningColumn_aux_charge (x : Value) (r y : Fin n → Value) (t : Fin n → Cost) :=
  let v := Value.vec n r
  let src := Value.pair x v
  let body := fun i : Fin n ↦ (Cost.step (.pair v (.idx i.val)) (r i)).join (t i)
  let tab := (Cost.step v (.idx n)).join (.many body)
  Cost.pair (.step src x) ((Cost.step src v).join tab) x (.vec n y)

variable {r v : Fin n → Value} {t : Fin n → Cost}

private theorem adjoiningColumn_aux_get (r : Fin n → Value) (i : Fin n) :
    IExec (.rational (.prim .get)) (.pair (.vec n r) (.idx i.val))
      (.step (.pair (.vec n r) (.idx i.val)) (r i)) (r i) :=
  .rational (.prim (by simp [Prim.eval]))

private theorem adjoiningColumn_aux_external (x : Value) (h : ∀ i, adjoiningColumn_aux_trace c q (r i) (t i) (v i)) :
    adjoiningColumn_aux_trace c (adjoiningColumn_aux_map q) (.pair x (.vec n r))
      (adjoiningColumn_aux_charge x r v t) (.pair x (.vec n v)) := by
  refine adjoiningColumn_aux_pair (adjoiningColumn_aux_silent (.rational (.prim rfl)))
    (adjoiningColumn_aux_compose (adjoiningColumn_aux_silent (.rational (.prim rfl))) ?_)
  intro post out
  rw [IWithRequests, RunSpec.tab]
  apply adjoiningColumn_aux_silent (c := c) (IExec.rational (p := .prim .len) (x := .vec n r)
    (y := .idx n) (.prim rfl))
  exact adjoiningColumn_aux_tab (fun i ↦
    adjoiningColumn_aux_compose (adjoiningColumn_aux_silent (adjoiningColumn_aux_get r i)) (h i)) _ out

private theorem adjoiningColumn_aux_internal (x : Value) (h : ∀ i, IExec q (r i) (t i) (v i)) :
    IExec (adjoiningColumn_aux_map q) (.pair x (.vec n r))
      (adjoiningColumn_aux_charge x r v t) (.pair x (.vec n v)) :=
  .pair (.rational (.prim rfl)) (.comp (.rational (.prim rfl))
    (.tab (.rational (.prim rfl)) fun i ↦ .comp (adjoiningColumn_aux_get r i) (h i)))

private theorem adjoiningColumn_aux_calls (x : Value) (r v : Fin n → Value) :
    let t := adjoiningColumn_aux_charge x r v (fun i ↦ .answer (r i) (v i))
    t.calls = n ∧ t.seen = (Value.vec n v).width := by
  simp [adjoiningColumn_aux_charge,Cost.pair,Cost.join,Cost.step,Cost.many,Cost.answer,Value.width]
end

/-! ### Uniform cost bounds for the tabulation -/

section
variable {Ω : Type*} {N m k l : Ω → ℕ} {P : Ω → ℕ → Prop} {x y : Ω → Value}
  {a b : Ω → Cost} {r v : ∀ u, Fin (l u) → Value} {t : ∀ u, Fin (l u) → Cost}

private def adjoiningColumn_aux_budget (N : Ω → ℕ) (P : Ω → ℕ → Prop) (a : Ω → Cost) :=
  Time N (fun u ↦ (a u).time) ∧ Small N P (fun u ↦ (a u).bits)

private theorem adjoiningColumn_aux_join (ha : adjoiningColumn_aux_budget N P a)
    (hb : adjoiningColumn_aux_budget N P b) :
    adjoiningColumn_aux_budget N P (fun u ↦ (a u).join (b u)) :=
  ⟨(ha.1.add hb.1).add (.const 1),ha.2.max hb.2⟩

private theorem adjoiningColumn_aux_step (hx : Seed.Integral.Fits N P x) (hy : Seed.Integral.Fits N P y) :
    adjoiningColumn_aux_budget N P (fun u ↦ .step (x u) (y u)) :=
  ⟨((hx.1.add hy.1).add (.const 1)).pow 2,hx.2.max hy.2⟩

private theorem adjoiningColumn_aux_sides (hx : Seed.Integral.Fits N P x) (hy : Seed.Integral.Fits N P y) :
    Seed.Integral.Fits N P (fun u ↦ .pair (x u) (y u)) :=
  ⟨(hx.1.add hy.1).add (.const 1),hx.2.max hy.2⟩

private theorem adjoiningColumn_aux_entry (hx : Seed.Integral.Fits N P (fun u ↦ .vec (l u) (r u))) :
    Seed.Integral.Fits (fun i : Steps l ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ r i.1 i.2) := by
  constructor
  · refine (hx.1.pull Sigma.fst).mono fun i ↦ ?_
    have := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ (r i.1 j).words)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i.2)
    simp only [Value.words]; omega
  exact (hx.2.pull Sigma.fst).mono fun i ↦ Finset.le_sup
    (f := fun j ↦ (r i.1 j).width) (Finset.mem_univ i.2)

private theorem adjoiningColumn_aux_length (hx : Seed.Integral.Fits N P (fun u ↦ .vec (l u) (r u))) : Time N l :=
  hx.1.mono fun u ↦ by simp only [Value.words]; omega

private theorem adjoiningColumn_aux_bound (h : Seed.Integral.Fits N P (fun u ↦ .pair (x u) (.vec (l u) (r u))))
    (hv : Seed.Integral.Fits N P (fun u ↦ .vec (l u) (v u)))
    (ht : adjoiningColumn_aux_budget (fun i : Steps l ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ t i.1 i.2)) :
    adjoiningColumn_aux_budget N P (fun u ↦ adjoiningColumn_aux_charge (x u) (r u) (v u) (t u)) := by
  have hx := h.first.out
  have hr := h.second.out
  have hn := adjoiningColumn_aux_length hr
  have hi : Seed.Integral.Fits (fun i : Steps l ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ .idx i.2.val) :=
    ⟨(hn.pull Sigma.fst).mono fun i ↦ i.2.isLt,.const 0⟩
  have hy := adjoiningColumn_aux_sides (x := fun i : Steps l ↦ .vec (l i.1) (r i.1))
    ⟨hr.1.pull Sigma.fst,hr.2.pull Sigma.fst⟩ hi
  have body := adjoiningColumn_aux_join (adjoiningColumn_aux_step hy (adjoiningColumn_aux_entry hr)) ht
  let c := fun u (i : Fin (l u)) ↦
    (Cost.step (.pair (.vec (l u) (r u)) (.idx i.val)) (r u i)).join (t u i)
  have many : adjoiningColumn_aux_budget N P (fun u ↦ .many (c u)) :=
    ⟨(Small.sum (f := fun u i ↦ (c u i).time) body.1 hn).add ((hn.add (.const 1)).pow 2),
      Small.sup (f := fun u i ↦ (c u i).bits) body.2⟩
  have len := adjoiningColumn_aux_step (y := fun u ↦ .idx (l u)) hr ⟨hn.add (.const 1),.const 0⟩
  have tab := adjoiningColumn_aux_join (adjoiningColumn_aux_step h hr) (adjoiningColumn_aux_join len many)
  have pair := adjoiningColumn_aux_join (adjoiningColumn_aux_step h hx) tab
  have op := ((((Small.const 1).add hx.1).add hv.1).add (adjoiningColumn_aux_sides hx hv).1).pow 2
  exact ⟨pair.1.add op,pair.2.max (adjoiningColumn_aux_sides hx hv).2⟩

variable {X : ∀ u, Column (m u) (k u)} {S : ∀ u, adjoiningColumn_aux_Plan (X u)}
  {f : ∀ u, adjoiningColumn_aux_Index (S u) → Option (Vec ℤ (k u))}

private theorem adjoiningColumn_aux_answerWords (hk : Time N k)
    (hl : Time N (fun u ↦ (adjoiningColumn_aux_ticks (S u)).length)) :
    Time N (fun u ↦ (adjoiningColumn_aux_answers (S u) (f u)).words) := by
  have each : Time (fun i : Steps (fun u ↦ (adjoiningColumn_aux_ticks (S u)).length) ↦ N i.1)
      (fun i ↦ (Value.ipAnswer (adjoiningColumn_aux_reply (f i.1 i.2))).words) := by
    refine (((hk.add hk).add (.const 5)).pull Sigma.fst).mono fun i ↦ ?_
    cases f i.1 i.2 <;>
      simp [adjoiningColumn_aux_reply, Value.ipAnswer,Value.words,Value.integerVector,Value.rats_words]
    omega
  exact ((Small.sum (f := fun u i ↦ (Value.ipAnswer (adjoiningColumn_aux_reply (f u i))).words) each hl).add hl).add
    (.const 1)

private def adjoiningColumn_aux_middle {A : Column p n} (T : adjoiningColumn_aux_Plan A)
    (g : adjoiningColumn_aux_Index T → Option (Vec ℤ n)) (c : adjoiningColumn_aux_Index T → Cost) :=
  adjoiningColumn_aux_charge (adjoiningColumn_aux_header T) (adjoiningColumn_aux_requests T)
    (fun i ↦ .ipAnswer (adjoiningColumn_aux_reply (g i))) c

private theorem adjoiningColumn_aux_assemble {start : ICode} {c : ∀ u, adjoiningColumn_aux_Index (S u) → Cost}
    (hk : Time N k) (ha : Seed.Integral.Runs N P (fun u ↦ (X u).input) start
      (fun u ↦ adjoiningColumn_aux_packet (S u)))
    (hv : Small N P (fun u ↦ (adjoiningColumn_aux_answers (S u) (f u)).width))
    (hc : adjoiningColumn_aux_budget (fun i : Steps (fun u ↦ (adjoiningColumn_aux_ticks (S u)).length) ↦ N i.1)
      (fun i ↦ P i.1) (fun i ↦ c i.1 i.2)) :
    ∃ (last : ICode) (a b : Ω → Cost),
      (∀ u, IExec start (X u).input (a u) (adjoiningColumn_aux_packet (S u))) ∧
      (∀ u, IExec last (.pair (adjoiningColumn_aux_header (S u)) (adjoiningColumn_aux_answers (S u) (f u))) (b u)
        (.ipAnswer (adjoiningColumn_aux_result (S u) (f u)))) ∧
      adjoiningColumn_aux_budget N P
        (fun u ↦ ((a u).join (adjoiningColumn_aux_middle (S u) (f u) (c u))).join (b u)) := by
  have pkt := ha.out
  have ans : Seed.Integral.Fits N P (fun u ↦ adjoiningColumn_aux_answers (S u) (f u)) :=
    ⟨adjoiningColumn_aux_answerWords hk (adjoiningColumn_aux_length pkt.second.out),hv⟩
  have hmid := adjoiningColumn_aux_bound pkt ans hc
  obtain ⟨last,b,he,ht,hw⟩ := adjoiningColumn_aux_endProgram (adjoiningColumn_aux_sides pkt.first.out ans)
  obtain ⟨a,he',ht',hw'⟩ := ha
  exact ⟨last,a,b,he',he,adjoiningColumn_aux_join (adjoiningColumn_aux_join ⟨ht',hw'⟩ hmid) ⟨ht,hw⟩⟩
end

/-! ### The relative algorithm -/

private theorem adjoiningColumn_aux_fractions {c d : Fractions n} (h : Value.fractions c = .fractions d) : c = d := by
  have hn : c.num = d.num := Value.heights_injective (Value.pair.inj h).1
  have hd : c.den = d.den := by
    have h' : (fun j ↦ Value.rat (c.den j)) = (fun j ↦ Value.rat (d.den j)) :=
      eq_of_heq (Value.vec.inj (Value.pair.inj h).2).2
    funext j
    exact_mod_cast Value.rat.inj (congrFun h' j)
  cases c; cases d; congr

/-- Every legal response to an encoded request agrees with the specified
solver, since the target and both fraction arrays are recovered exactly. -/
private theorem adjoiningColumn_aux_call {X : Column p n} (solve : X.Solver) {w : ℕ}
    (b : Vec ℤ p) (c : Fractions n) (r : X.L.G) (a : Answer n)
    (ha : solve b c r = a)
    (hw : (ordinary {X.L with r := r} X.F b c).input.width ≤ w) :
    let q := (ordinary {X.L with r := r} X.F b c).input
    adjoiningColumn_aux_trace (X.solverCall solve w) (.rational .ask) q (.answer q (.ipAnswer a)) (.ipAnswer a) := by
  intro q post h
  refine ⟨⟨_,_,hw,b,c,r,rfl,congrArg Value.ipAnswer ha.symm,rfl⟩,?_⟩
  rintro _ _ ⟨_,b',c',r',he,rfl,rfl⟩
  obtain ⟨hl,hx⟩ := Value.pair.inj he
  have hr : r = r' := X.L.e.symm.injective (Fin.ext (Value.idx.inj
    (Value.pair.inj (Value.pair.inj hl).2).2))
  obtain ⟨hb,hc⟩ := Value.pair.inj (Value.pair.inj hx).2
  have eb : b = b' := Value.heights_injective hb
  have ec : c = c' := adjoiningColumn_aux_fractions hc
  subst b' c' r'
  rw [ha]
  exact h

private structure adjoiningColumn_aux_Instance where
  m : ℕ
  k : ℕ
  X : Column m k
  bound : X.Bounded
  solve : X.Solver
  valid : X.IsSolver solve

private theorem adjoiningColumn_aux_relative :
    ∃ (P : ICode) (d e : ℕ), ∀ {p n : ℕ} (X : Column p n), X.Bounded →
      ∀ solve : X.Solver, X.IsSolver solve → X.Reduces P d e solve := by
  let Ω := adjoiningColumn_aux_Instance
  let X := adjoiningColumn_aux_Instance.X
  let N := fun u : Ω ↦ adjoiningColumn_aux_size (X u)
  have hk : Time N adjoiningColumn_aux_Instance.k := Small.base.mono fun u ↦ by
    unfold N X adjoiningColumn_aux_size; omega
  obtain ⟨start,S,hv,hstart⟩ := adjoiningColumn_aux_start (X := X) (N := N) Small.base (fun u ↦ u.bound)
  let L := fun u ↦ (adjoiningColumn_aux_ticks (S u)).length
  let T := fun (u : Ω) (i : Fin (L u)) ↦ (adjoiningColumn_aux_ticks (S u)).get i
  let a := fun (u : Ω) (i : Fin (L u)) ↦ u.solve (adjoiningColumn_aux_rhs (X u) (T u i))
    (adjoiningColumn_aux_work (S u))
    ((X u).L.r - T u i • (X u).γₜ)
  have good (u : Ω) (i : Fin (L u)) : (adjoiningColumn_aux_query (S u) (T u i)).problem.Correct (a u i) :=
    u.valid _ _ _
  choose f hf using fun u i ↦ adjoiningColumn_aux_reduce (S u) (hv u) (T u i)
    ((adjoiningColumn_aux_ticks (S u)).get_mem i) (a u i) (good u i)
  have replies (u) : adjoiningColumn_aux_replies (S u) (f u) := by
    intro i
    exact (congrArg (fun z : Answer u.k ↦ (adjoiningColumn_aux_query (S u) (T u i)).problem.Correct z)
      (hf u i)).mp (good u i)
  let R := fun u ↦ adjoiningColumn_aux_requests (S u)
  let V := fun u i ↦ Value.ipAnswer (adjoiningColumn_aux_reply (f u i))
  let c := fun u i ↦ Cost.answer (R u i) (V u i)
  let seen := fun u ↦ (adjoiningColumn_aux_answers (S u) (f u)).width
  let pre := fun u B ↦ (X u).input.width + seen u ≤ B
  have fit : Seed.Integral.Runs N pre (fun u ↦ (X u).input) start
      (fun u ↦ adjoiningColumn_aux_packet (S u)) := by
    obtain ⟨t,h,a,b⟩ := hstart
    exact ⟨t,h,a,b.restrict fun _ _ h ↦ le_trans (Nat.le_add_right ..) h⟩
  have wide : Small N pre seen := Small.budget fun _ _ h ↦ le_trans (Nat.le_add_left ..) h
  have ans : Seed.Integral.Fits N pre (fun u ↦ adjoiningColumn_aux_answers (S u) (f u)) :=
    ⟨adjoiningColumn_aux_answerWords hk (adjoiningColumn_aux_length fit.out.second.out), wide⟩
  have costs : adjoiningColumn_aux_budget (fun i : Steps L ↦ N i.1) (fun i ↦ pre i.1)
      (fun i ↦ c i.1 i.2) :=
    adjoiningColumn_aux_step (adjoiningColumn_aux_entry fit.out.second.out) (adjoiningColumn_aux_entry ans)
  obtain ⟨last,init,fin,hi,ho,hcost⟩ := adjoiningColumn_aux_assemble (f := f) (c := c) hk fit wide costs
  obtain ⟨d,hd⟩ := hcost.1.bound
  obtain ⟨e,he⟩ := hcost.2
  obtain ⟨j,hj⟩ := (adjoiningColumn_aux_entry hstart.out.second.out).2
  refine ⟨.comp (.comp start (adjoiningColumn_aux_map (.rational .ask))) last,d,max j e,?_⟩
  intro p n A hb solve hs
  let u : Ω := ⟨p,n,A,hb,solve,hs⟩
  let width := (N u + (X u).input.width + 2)^(max j e)
  have call (i : Fin (L u)) : adjoiningColumn_aux_trace (A.solverCall solve width)
      (.rational .ask) (R u i) (c u i) (V u i) := by
    have hw : (R u i).width ≤ width :=
      (hj ⟨u,i⟩ (X u).input.width le_rfl).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left j e))
    exact adjoiningColumn_aux_call (X := A) solve _ _ _ _ (hf u i) hw
  have mid := adjoiningColumn_aux_external (adjoiningColumn_aux_header (S u)) call
  have h := adjoiningColumn_aux_compose (adjoiningColumn_aux_compose (adjoiningColumn_aux_silent (hi u)) mid)
    (adjoiningColumn_aux_silent (ho u))
  unfold Column.Reduces
  refine h _ ?_
  have facts := adjoiningColumn_aux_calls (adjoiningColumn_aux_header (S u)) (R u) (V u)
  have hi' := Seed.Integral.noCalls (hi u)
  have ho' := Seed.Integral.noCalls (ho u)
  let total := ((init u).join (adjoiningColumn_aux_middle (S u) (f u) (c u))).join (fin u)
  have count : total.calls = L u := by
    change (init u).calls + (adjoiningColumn_aux_middle (S u) (f u) (c u)).calls + (fin u).calls = _
    rw [hi'.1,ho'.1,zero_add,add_zero]
    exact facts.1
  have maxSeen : total.seen = seen u := by
    change max (max (init u).seen (adjoiningColumn_aux_middle (S u) (f u) (c u)).seen) (fin u).seen = _
    rw [hi'.2,ho'.2,Nat.zero_max,Nat.max_zero]
    exact facts.2
  refine ⟨count.le.trans (adjoiningColumn_aux_count (S u)),hd u,?_,_,rfl,
    adjoiningColumn_aux_correct (S u) (hv u) (f u) (replies u)⟩
  change total.bits ≤ (N u + (X u).input.width + total.seen + 2)^(max j e)
  rw [maxSeen,add_assoc (N u)]
  exact (he u ((X u).input.width + seen u) le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right j e))

/-! ### Substituting a strongly polynomial ordinary solver -/

private structure adjoiningColumn_aux_Eligible (G : Type) [AddCommGroup G] (a : ℕ)
    (H : ∀ {p n : ℕ}, Matrix (Fin p) (Fin n) ℤ → (Fin n → G) → Prop) where
  m : ℕ
  k : ℕ
  X : Column m k
  g : X.L.G ≃+ G
  family : H X.F (g ∘ X.L.γ)
  bound : X.Bounded
  poly : X.D ≤ (m + k + 2)^a

private structure adjoiningColumn_aux_Input where
  m : ℕ
  k : ℕ
  X : Column m k
  bound : X.Bounded

/-- Restrict a program to a family whose size parameter and input width satisfy
the required polynomial bounds. The program and its executions stay the same. -/
private theorem adjoiningColumn_aux_rebase {Ω Ψ : Type*} {N : Ω → ℕ} {P : Ω → ℕ → Prop}
    {M : Ψ → ℕ} {x y : Ψ → Value} {q : ICode} (j : Ω → Ψ)
    (h : Seed.Integral.Runs M (fun i B ↦ (x i).width ≤ B) x q y)
    (hs : Time N (fun u ↦ M (j u))) (hw : Small N P (fun u ↦ (x (j u)).width)) :
    Seed.Integral.Runs N P (fun u ↦ x (j u)) q (fun u ↦ y (j u)) := by
  obtain ⟨t,he,ht,e,hb⟩ := h
  obtain ⟨d,hd⟩ := ht.bound
  exact ⟨fun u ↦ t (j u),fun u ↦ he (j u),
    ((hs.add (.const 2)).pow d).mono fun u ↦ hd (j u),
    (((hs.of_time.add hw).add (.const 2)).pow e).mono fun u ↦ hb (j u) _ le_rfl⟩

/-- Prepare the requests on all bounded inputs and compile the final selection on
all vectors of slice answers. Neither stage requires a particular group or family. -/
private theorem adjoiningColumn_aux_uniform (q : ICode) :
    ∃ enlarged : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (a : ℕ) (H : ∀ {p n : ℕ}, Matrix (Fin p) (Fin n) ℤ → (Fin n → G) → Prop),
      Preserves q enlarged G a H := by
  let M := fun i : adjoiningColumn_aux_Input ↦ adjoiningColumn_aux_size i.X
  obtain ⟨start,plans,valid,prepare⟩ := adjoiningColumn_aux_start (X := adjoiningColumn_aux_Input.X)
    (N := M) Small.base (fun i ↦ i.bound)
  let Batch := (i : adjoiningColumn_aux_Input) ×
    (adjoiningColumn_aux_Index (plans i) → Option (Vec ℤ i.k))
  let src := fun j : Batch ↦ Value.pair (adjoiningColumn_aux_header (plans j.1))
    (adjoiningColumn_aux_answers (plans j.1) j.2)
  have fit : Seed.Integral.Fits (fun j ↦ (src j).words) (fun j B ↦ (src j).width ≤ B) src :=
    ⟨Small.base,Small.budget fun _ _ h ↦ h⟩
  obtain ⟨last,finish⟩ := adjoiningColumn_aux_endProgram (S := fun j : Batch ↦ plans j.1)
    (f := fun j ↦ j.2) fit
  refine ⟨.comp (.comp start (adjoiningColumn_aux_map q)) last,?_⟩
  intro G _ _ a H
  rintro ⟨d,e,run⟩
  let Ω := adjoiningColumn_aux_Eligible G a H
  let X := fun u : Ω ↦ u.X
  let N := fun u : Ω ↦ u.m + u.k + u.X.L.m
  let pre := fun (u : Ω) B ↦ u.X.input.width ≤ B
  have hk : Time N (fun u ↦ u.k) := Small.base.mono fun u ↦ by unfold N;omega
  have hs : Time N (fun u ↦ adjoiningColumn_aux_size (X u)) := by
    have base : Time N N := Small.base
    refine (base.add ((base.add (.const 2)).pow a)).mono fun u ↦ ?_
    exact Nat.add_le_add_left (u.poly.trans
      (Nat.pow_le_pow_left (by unfold N;omega) _)) _
  let index := fun u : Ω ↦ (⟨u.m,u.k,X u,u.bound⟩ : adjoiningColumn_aux_Input)
  let S := fun u ↦ plans (index u)
  have hv := fun u ↦ valid (index u)
  have hstart : Seed.Integral.Runs N pre (fun u ↦ (X u).input) start
      (fun u ↦ adjoiningColumn_aux_packet (S u)) :=
    adjoiningColumn_aux_rebase index prepare hs (Small.budget fun _ _ h ↦ h)
  let L := fun u ↦ (adjoiningColumn_aux_ticks (S u)).length
  let T := fun (u : Ω) (i : Fin (L u)) ↦ (adjoiningColumn_aux_ticks (S u)).get i
  let R := fun u ↦ adjoiningColumn_aux_requests (S u)
  have single (u : Ω) (i : Fin (L u)) :
      ∃ (y : Option (Vec ℤ u.k)) (c : Cost),
        IExec q (R u i) c (.ipAnswer (adjoiningColumn_aux_reply y)) ∧
        c.time ≤ (N u + 2)^d ∧ c.bits ≤ (N u + (R u i).width + 2)^e ∧
        (adjoiningColumn_aux_query (S u) (T u i)).problem.Correct (adjoiningColumn_aux_reply y) := by
    let J := {u.X.L with r := u.X.L.r - T u i • u.X.γₜ}
    obtain ⟨c,_,he,_,ht,hw,b,rfl,hb⟩ := run J u.g u.X.F (adjoiningColumn_aux_rhs u.X (T u i))
      (adjoiningColumn_aux_work (S u)) u.family
    obtain ⟨y,rfl⟩ := adjoiningColumn_aux_reduce (S u) (hv u) (T u i)
      ((adjoiningColumn_aux_ticks (S u)).get_mem i) b hb
    rw [one_mul] at ht hw
    exact ⟨y,c,he,ht,hw,hb⟩
  choose f c hc ht hw hf using single
  have costs : adjoiningColumn_aux_budget (fun i : Steps L ↦ N i.1) (fun i ↦ pre i.1)
      (fun i ↦ c i.1 i.2) := by
    have base : Time (fun i : Steps L ↦ N i.1) (fun i ↦ N i.1) := Small.base
    have width := (adjoiningColumn_aux_entry hstart.out.second.out).2
    exact ⟨((base.add (.const 2)).pow d).mono fun i ↦ ht i.1 i.2,
      (((base.of_time.add width).add (.const 2)).pow e).mono fun i ↦ hw i.1 i.2⟩
  have wide : Small N pre (fun u ↦ (adjoiningColumn_aux_answers (S u) (f u)).width) :=
    Small.sup (f := fun u i ↦ (Value.ipAnswer (adjoiningColumn_aux_reply (f u i))).width)
      (costs.2.mono fun i ↦ (Seed.Euclidean.integer_sized (hc i.1 i.2)).2.2.2.2)
  have ans : Seed.Integral.Fits N pre (fun u ↦ adjoiningColumn_aux_answers (S u) (f u)) :=
    ⟨adjoiningColumn_aux_answerWords hk (adjoiningColumn_aux_length hstart.out.second.out),wide⟩
  have budget := adjoiningColumn_aux_bound hstart.out ans costs
  have mid : Seed.Integral.Runs N pre (fun u ↦ adjoiningColumn_aux_packet (S u))
      (adjoiningColumn_aux_map q) (fun u ↦ src ⟨index u,f u⟩) :=
    ⟨fun u ↦ adjoiningColumn_aux_middle (S u) (f u) (c u),
      fun u ↦ adjoiningColumn_aux_internal (adjoiningColumn_aux_header (S u)) (hc u),
      budget.1,budget.2⟩
  have stop := adjoiningColumn_aux_rebase (fun u ↦ (⟨index u,f u⟩ : Batch)) finish mid.out.1 mid.out.2
  obtain ⟨_,exec,time,e',he⟩ := (hstart.comp mid).comp stop
  obtain ⟨d',hd⟩ := time.bound
  refine ⟨d',e',?_⟩
  intro p n A g hA hb hp
  let u : Ω := ⟨p,n,A,g,hA,hb,hp⟩
  have h := exec u
  refine ⟨_,_,h,(Seed.Integral.noCalls h).1,?_,?_,_,rfl,adjoiningColumn_aux_correct (S u) (hv u) (f u) (hf u)⟩
  · rw [one_mul]; exact hd u
  rw [one_mul]; exact he u A.input.width le_rfl

/-- Theorem 15.1 (Adjoining a column).
Given D as an index, adjoining a column preserves all three outcomes with at most 2(s + |G|)D + 1
calls to a solver for (1.2), polynomial additional cost in the dimensions, D and |G|, and
polynomial bit lengths in the input and replies. Substitution gives one program for all G,
strongly polynomial for each fixed group when D is polynomially bounded and the original
solver is strongly polynomial for that group. -/
theorem adjoiningColumn :
    (∃ (P : ICode) (d e : ℕ), ∀ {p n : ℕ} (X : Column p n), X.Bounded →
      ∀ solve : X.Solver, X.IsSolver solve → X.Reduces P d e solve) ∧
    -- Substitute the base solver once. Only the complexity bounds depend on G.
    (∀ base : ICode, ∃ enlarged : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (a : ℕ) (H : ∀ {p n : ℕ}, Matrix (Fin p) (Fin n) ℤ → (Fin n → G) → Prop),
      Preserves base enlarged G a H) := by
  exact ⟨adjoiningColumn_aux_relative, adjoiningColumn_aux_uniform⟩

/-- Apply the uniform program in Theorem 15.1 to a matrix for which every
ordinary request is solvable. The family of matrices can depend on the
degrees of the ordinary solver, but the enlarged program cannot. -/
theorem Column.extendSolver (base : ICode) :
    ∃ enlarged : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G] (a d e : ℕ),
      ∃ f g : ℕ, ∀ {p n : ℕ} (X : Column p n), (X.L.G ≃+ G) →
        X.Bounded → X.D ≤ (p + n + 2)^a →
        (∀ L : Labelling.{0} n, (L.G ≃+ G) → ∀ b c,
          let I := ordinary L X.F b c
          Solves base d e I.size I.input I.problem.Correct) →
        Solves enlarged f g (p+n+X.L.m) X.input X.Correct := by
  obtain ⟨q,hq⟩ := adjoiningColumn.2 base
  refine ⟨q,?_⟩
  intro G _ _ a d e
  let H := fun {p n : ℕ} (F : Mat ℤ p n) (_ : Fin n → G) ↦
    ∀ L : Labelling.{0} n, (L.G ≃+ G) → ∀ b c,
      let I := ordinary L F b c
      Solves base d e I.size I.input I.problem.Correct
  obtain ⟨f,g,h⟩ := hq G a (@H) ⟨d,e,fun L iso _ b c hF ↦ hF L iso b c⟩
  exact ⟨f,g,fun X iso hb hd hF ↦ h X iso hF hb hd⟩

end GroupConstrainedIP

end GroupOptimization
