import GroupOptimization.GroupConstrainedIP.FiniteIntervals
import GroupOptimization.GroupConstrainedIP.Lemmas.Deleted.Directions
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.Graphic.Pick

/-! # Finite intervals and uniform batches of row problems -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix Polyhedra Deleted
open scoped Classical

variable {p n : ℕ}

/-! ### Finite intervals in the graph of A -/
open Circuits FiniteBox Certificates

structure RowProgram.Data (p n : ℕ) where
  L : Labelling.{0} n
  c : Fractions n
  A : Mat ℤ p n
  l : Vec (Option ℤ) n
  u : Vec (Option ℤ) n
  a : Vec (Option ℤ) p
  b : Vec (Option ℤ) p

section
variable (I : RowProgram.Data p n)

def RowProgram.graph (A : Mat ℤ p n) := stack (1 : Mat ℤ n n) A

def RowProgram.embed (A : Mat ℤ p n) (x : Vec ℤ n) :=
  Fin.append x (A *ᵥ x)

def RowProgram.cost (c : Fractions n) (p : ℕ) : Fractions (n+p) :=
  ⟨Fin.append c.num 0,Fin.append c.den 1,by
    rw [Fin.forall_fin_add]
    simp [c.pos]⟩

def RowProgram.integral (x : Vec ℤ n) : Fractions n :=
  ⟨x,1,fun _ ↦ Nat.one_pos⟩

abbrev RowProgram.pres : Presentation true :=
  ⟨n,n+p,⟨I.L.m,I.L.G,I.L.add,I.L.e,Fin.append I.L.γ 0,I.L.r⟩,
   Fin.append I.l I.a, Fin.append I.u I.b,RowProgram.cost I.c p,
   fun j ↦ RowProgram.integral ((RowProgram.graph I.A).col j),
   RowProgram.integral 0⟩

theorem RowProgram.graph_minors {D : ℕ} {A : Mat ℤ p n} (ha : AllMinors A D) :
    AllMinors (RowProgram.graph A) D := by
  apply Extra.unit_rows ha
  intro i
  induction i using Fin.addCases with
  | left j =>
    right
    refine ⟨j,?_⟩
    ext k
    simp [RowProgram.graph,Matrix.one_apply,Pi.single_apply,eq_comm]
  | right i =>
    exact Or.inl ⟨i,funext fun j ↦ stack_right _ _ _ _⟩

theorem RowProgram.real (A : Mat ℤ p n) (x : Vec ℝ n) :
    realMat (RowProgram.graph A) *ᵥ x = Fin.append x (realMat A *ᵥ x) := by
  ext i
  induction i using Fin.addCases with
  | left j =>
    simp [realMat,RowProgram.graph,Matrix.mulVec,dotProduct,Matrix.one_apply]
  | right i =>
    simp [realMat,RowProgram.graph,Matrix.mulVec,dotProduct]

theorem RowProgram.graph_basis (i : Fin n) :
    ratVec ℝ (((RowProgram.pres I).v i).val) =
      (realMat (RowProgram.graph I.A)).col i := by
  ext j
  simp [RowProgram.pres,RowProgram.integral,ratVec,realMat,
    Matrix.col,Fractions.val,transpose_apply]

theorem RowProgram.space :
    (RowProgram.pres I).space = columns (RowProgram.graph I.A) := by
  rw [Presentation.space,columns,Matrix.range_mulVecLin]
  simp only [RowProgram.graph_basis I]

theorem RowProgram.affine (x : Vec ℝ (n+p)) :
    (RowProgram.pres I).affine x ↔ x ∈ columns (RowProgram.graph I.A) := by
  rw [Presentation.affine,RowProgram.space I]
  have he : ratVec ℝ ((RowProgram.pres I).b).val = 0 := by
    ext i
    simp [RowProgram.pres,RowProgram.integral,ratVec,Fractions.val]
  rw [he,sub_zero]

theorem RowProgram.independent :
    LinearIndependent ℝ (fun i ↦ ratVec ℝ (((RowProgram.pres I).v i).val)) := by
  simp only [RowProgram.graph_basis I]
  apply Matrix.mulVec_injective_iff.mp
  intro x y he
  rw [RowProgram.real,RowProgram.real] at he
  exact funext fun i ↦ by simpa using congrFun he (i.castAdd p)

theorem RowProgram.preprocess :
    ∃ (q : ICode) (d e : ℕ → ℕ), ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ {p n : ℕ} (I : RowProgram.Data p n) (D : ℕ),
        (I.L.G ≃+ G) → AllMinors I.A D →
        let S := RowProgram.pres I
        Runs q (d I.L.m) (e I.L.m) (S.size + D) (.pair S.input (.idx D))
          (Preprocessed S D) C := by
  obtain ⟨q,d,e,_,_,run⟩ := finiteIntervals.2
  refine ⟨q,d,e,fun G _ _ ↦ ?_⟩
  obtain ⟨C,hC⟩ := run G
  refine ⟨C,fun I D g h ↦ ?_⟩
  apply hC D true (RowProgram.pres I) (Extra.pos h) g
  · exact fun _ ↦ RowProgram.independent I
  · exact ⟨0,(RowProgram.affine I 0).mpr (Submodule.zero_mem _)⟩
  rw [RowProgram.space]
  exact minorHeight (RowProgram.graph_minors h)

theorem RowProgram.projection (z : Vec ℤ (n+p)) :
    (RowProgram.pres I).affine (intVec ℝ z) ↔
      RowProgram.embed I.A (z ∘ Fin.castAdd p) = z := by
  rw [RowProgram.affine]
  have hz (x : Vec ℤ n) :
      realMat (RowProgram.graph I.A) *ᵥ intVec ℝ x =
        intVec ℝ (RowProgram.embed I.A x) := by
    rw [RowProgram.real]
    ext i
    induction i using Fin.addCases <;>
      simp [intVec,RowProgram.embed,realMat,mulVec,dotProduct]
  constructor
  · rintro ⟨x,hx⟩
    rw [mulVecLin_apply] at hx
    have e : x = intVec ℝ (z ∘ Fin.castAdd p) := by
      rw [RowProgram.real] at hx
      exact funext fun i ↦ by simpa [intVec] using congrFun hx (i.castAdd p)
    rw [e,hz] at hx
    exact funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun hx i)
  intro he
  exact ⟨_,(hz _).trans (congrArg (intVec ℝ) he)⟩

def RowProgram.feasible (x : Vec ℤ n) :=
  (Within I.a I.b (I.A *ᵥ x) ∧ Within I.l I.u x) ∧ evaluate I.L.γ x = I.L.r

theorem RowProgram.eval {G : Type} [AddCommGroup G]
    (v : Vec G n) (x : Vec ℤ n) (y : Vec ℤ p) :
    evaluate (Fin.append v (0 : Vec G p)) (Fin.append x y) = evaluate v x := by
  simp [evaluate,Fin.sum_univ_add]

theorem RowProgram.feasible_iff (x : Vec ℤ n) :
    (RowProgram.pres I).feasible (RowProgram.embed I.A x) ↔
      RowProgram.feasible I x := by
  have ht : (RowProgram.pres I).affine (intVec ℝ (RowProgram.embed I.A x)) := by
    rw [RowProgram.projection]
    exact congrArg (RowProgram.embed I.A) (funext fun i ↦ Fin.append_left _ _ i)
  rw [Presentation.feasible,Presentation.relaxation,and_iff_right ht]
  change RealIntervals (Fin.append I.l I.a) (Fin.append I.u I.b)
    (intVec ℝ (RowProgram.embed I.A x)) ∧
    evaluate (Fin.append I.L.γ (0 : Fin p → I.L.G)) (Fin.append x (I.A *ᵥ x)) = I.L.r ↔ _
  rw [RowProgram.eval]
  simp only [RowProgram.feasible,Within,RealIntervals,Fin.forall_fin_add,Fin.append_left,
    Fin.append_right,RowProgram.embed,intVec,Int.cast_le]
  tauto

def RowProgram.work (c : Fractions n) (r : LinearReply (n+p)) :=
  match r with
  | .optimal _ => c
  | _ => RowProgram.integral (0 : Vec ℤ n)

def RowProgram.box (r : LinearReply (n+p)) (lo hi : Vec ℤ (n+p)) :
    Deleted.Box p n :=
  let lower := fun (e : Option ℤ) (a : ℤ) ↦ max (e.getD a) a
  let upper := fun (e : Option ℤ) (a : ℤ) ↦ min (e.getD a) a
  ⟨I.L, RowProgram.work I.c r,
    fun j ↦ lower (I.l j) (lo (j.castAdd p)),
    fun j ↦ upper (I.u j) (hi (j.castAdd p)),
    fun i ↦ lower (I.a i) (lo (i.natAdd n)),
    fun i ↦ upper (I.b i) (hi (i.natAdd n))⟩

def RowProgram.allowed (A : Mat ℤ p n) (B : Deleted.Box p n) (x : Vec ℤ n) :=
  (∀ i, B.l i ≤ x i ∧ x i ≤ B.u i) ∧ B.a ≤ A *ᵥ x ∧ A *ᵥ x ≤ B.b ∧ evaluate B.L.γ x = B.L.r

theorem RowProgram.lower (e : Option ℤ) (a x : ℤ) :
    max (e.getD a) a ≤ x ↔ (∀ b, e = some b → b ≤ x) ∧ a ≤ x := by
  cases e <;> simp

theorem RowProgram.upper (e : Option ℤ) (a x : ℤ) :
    x ≤ min (e.getD a) a ↔ (∀ b, e = some b → x ≤ b) ∧ x ≤ a := by
  cases e <;> simp

theorem RowProgram.restricted (r : LinearReply (n+p)) (lo hi : Vec ℤ (n+p))
    (x : Vec ℤ n) :
    RowProgram.allowed I.A (RowProgram.box I r lo hi) x ↔
      (RowProgram.pres I).restricted lo hi (RowProgram.embed I.A x) := by
  rw [Presentation.restricted,RowProgram.feasible_iff]
  simp only [RowProgram.allowed,RowProgram.box,RowProgram.lower,
    RowProgram.upper,RowProgram.feasible,Within,Pi.le_def,Fin.forall_fin_add,
    RowProgram.embed,Fin.append_left,Fin.append_right,forall_and]
  tauto

theorem RowProgram.width {D : ℕ} {r : LinearReply (n+p)} {lo hi : Vec ℤ (n+p)}
    (hp : (RowProgram.pres I).Preserves D
      (r.workingCost (RowProgram.pres I).c.val) lo hi) :
    (RowProgram.box I r lo hi).WidthBound D := by
  have bound (i : Fin (n+p)) : hi i - lo i ≤ ((2 * (n+p) * I.L.m * D : ℕ) : ℤ) := by
    simpa [RowProgram.pres] using hp.1 i
  constructor <;> intro i
  · exact (sub_le_sub (min_le_right ..) (le_max_right ..)).trans (bound (i.castAdd p))
  exact (sub_le_sub (min_le_right ..) (le_max_right ..)).trans (bound (i.natAdd n))

theorem RowProgram.cost_eq (c : Fractions n) (p : ℕ) :
    (RowProgram.cost c p).val = Fin.append c.val (0 : Vec ℚ p) := by
  ext i
  induction i using Fin.addCases <;> simp [RowProgram.cost,Fractions.val]

theorem RowProgram.work_eq (r : LinearReply (n+p)) (x : Vec ℤ n) :
    evaluate (r.workingCost (RowProgram.pres I).c.val) (RowProgram.embed I.A x) =
      evaluate (RowProgram.work I.c r).val x := by
  cases r with
  | optimal _ =>
    change evaluate (RowProgram.cost I.c p).val _ = _
    rw [RowProgram.cost_eq]
    exact RowProgram.eval _ _ _
  | _ => simp [LinearReply.workingCost,RowProgram.work,RowProgram.integral,
      Fractions.val,evaluate]

theorem RowProgram.ray {x : Vec ℝ (n+p)} {d : Vec ℤ (n+p)}
    (hx : (RowProgram.pres I).relaxation x)
    (hr : LinearReply.Improving (RowProgram.pres I).relaxation
      (ratVec ℝ (RowProgram.pres I).c.val) (intVec ℝ d))
    (hg : evaluate (RowProgram.pres I).L.γ d = 0) :
    let v := d ∘ Fin.castAdd p
    (Recedes I.a I.b (I.A *ᵥ v) ∧ Recedes I.l I.u v) ∧
      evaluate I.L.γ v = 0 ∧ evaluate I.c.val v < 0 := by
  let S := RowProgram.pres I
  have hm := (RowProgram.affine I x).mp hx.1
  have hd := (RowProgram.affine I _).mp (hr.2 x hx 1 zero_le_one).1
  rw [one_smul] at hd
  have hz := (RowProgram.projection I d).mp ((RowProgram.affine I _).mpr
    (by simpa using Submodule.sub_mem _ hd hm))
  have lb (i) (b) (h : S.lower i = some b) : 0 ≤ d i := by
    by_contra! hneg
    let t := (x i - b + 1) / -(intVec ℝ d i)
    have ht : 0 < -(intVec ℝ d i) := by simp [intVec,hneg]
    have ht' : 0 ≤ t := div_nonneg (by linarith [hx.2.1 _ _ h]) ht.le
    have hh := (hr.2 x hx t ht').2.1 _ _ h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    have eq : t * -(intVec ℝ d i) = x i - b + 1 := div_mul_cancel₀ _ ht.ne'
    rw [mul_neg] at eq
    linarith only [eq,hh]
  have ub (i) (b) (h : S.upper i = some b) : d i ≤ 0 := by
    by_contra! hpos
    let t := (b - x i + 1) / intVec ℝ d i
    have ht : 0 < intVec ℝ d i := by simp [intVec,hpos]
    have ht' : 0 ≤ t := div_nonneg (by linarith [hx.2.2 _ _ h]) ht.le
    have hh := (hr.2 x hx t ht').2.2 _ _ h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    linarith [div_mul_cancel₀ (b - x i + 1) ht.ne']
  have recede : Recedes S.lower S.upper d := ⟨lb,ub⟩
  rw [← hz] at recede hg
  have neg := hr.1
  change ratVec ℝ (RowProgram.cost I.c p).val ⬝ᵥ intVec ℝ d < 0 at neg
  rw [← hz,RowProgram.cost_eq] at neg
  simp only [Recedes,S,RowProgram.pres,RowProgram.embed,Fin.forall_fin_add,
    Fin.append_left,Fin.append_right] at recede
  change evaluate (Fin.append I.L.γ (0 : Vec I.L.G p)) (Fin.append _ _) = 0 at hg
  rw [RowProgram.eval] at hg
  refine ⟨⟨⟨recede.1.2,recede.2.2⟩,recede.1.1,recede.2.1⟩,hg,?_⟩
  simp [ratVec,intVec,dotProduct,Fin.sum_univ_add,RowProgram.embed] at neg
  rw [evaluate_eq_dot]
  exact_mod_cast neg

def RowProgram.best {m : ℕ} (F : Vec ℤ m → Prop) (c : Fractions m)
    (ans : Option (Vec ℤ m)) :=
  (∀ x, ans = some x → F x) ∧
    ∀ y, F y → ∃ x, ans = some x ∧ evaluate c.val x ≤ evaluate c.val y

def RowProgram.finish (r : LinearReply (n+p)) (ans : Option (Vec ℤ n)) : Answer n :=
  match ans, r with
  | none, _ => .infeasible
  | some x, .unbounded _ _ d => .unbounded x (d ∘ Fin.castAdd p)
  | some x, _ => .optimal x

theorem RowProgram.finish_ok {D : ℕ} {r : LinearReply (n+p)}
    {lo hi : Vec ℤ (n+p)} {ans : Option (Vec ℤ n)}
    (hc : r.Correct (RowProgram.pres I).relaxation (RowProgram.pres I).c.val
      (RowProgram.pres I).L.γ)
    (hp : (RowProgram.pres I).Preserves D
      (r.workingCost (RowProgram.pres I).c.val) lo hi)
    (hm : RowProgram.best
      (RowProgram.allowed I.A (RowProgram.box I r lo hi))
      (RowProgram.work I.c r) ans) :
    BoxOptimum I.L I.c I.A I.l I.u I.a I.b (RowProgram.finish r ans) := by
  have sound (x) (h : ans = some x) : RowProgram.feasible I x :=
    (RowProgram.feasible_iff I _).mp ((RowProgram.restricted I r lo hi x).mp
      (hm.1 x h)).1
  have dom (y) (h : RowProgram.feasible I y) :
      ∃ x, ans = some x ∧
        evaluate (RowProgram.work I.c r).val x ≤ evaluate (RowProgram.work I.c r).val y := by
    have hf := (RowProgram.feasible_iff I _).mpr h
    obtain ⟨z,hz,ho⟩ := hp.2.2 ⟨_,hf⟩
    have he := (RowProgram.projection I z).mp hz.1.1.1
    have hle := ho _ hf
    rw [← he] at hz hle
    rw [RowProgram.work_eq,RowProgram.work_eq] at hle
    obtain ⟨x,hx,hx'⟩ := hm.2 _ ((RowProgram.restricted I r lo hi _).mpr hz)
    exact ⟨x,hx,hx'.trans hle⟩
  cases ans with
  | none =>
    have bad (y) (h : RowProgram.feasible I y) : False := by
      obtain ⟨_,he,_⟩ := dom y h
      contradiction
    cases r <;> exact bad
  | some x =>
    have hf := sound x rfl
    cases r with
    | infeasible => exact (hc _ ((RowProgram.feasible_iff I _).mpr hf).1).elim
    | optimal w =>
      refine ⟨hf,fun y hy ↦ ?_⟩
      obtain ⟨_,he,ho⟩ := dom y hy
      cases he
      exact ho
    | unbounded v w d =>
      have hr := RowProgram.ray I hc.1 hc.2.2.2.1 hc.2.2.2.2
      exact ⟨hf,⟨hr.1,hr.2.1⟩,hr.2.2⟩

end

/-! ### Composing programs with bounds for each fixed group -/

section
variable {Ω : Type 1} {Γ : Type*} {g : Ω → Γ} {x y z : Ω → Value}

def RowProgram.pad (x : Value) := Value.pair (Seed.seed true) x

/-- The code is common to all groups. For each fixed group, any family of
inputs with polynomial word counts and register widths admits polynomial
execution bounds. This allows the size measure to stay fixed in nested calls. -/
def RowProgram.uniform (g : Ω → Γ) (x y : Ω → Value) : Prop :=
  ∃ q : ICode, ∀ {ι : Type 1} {N : ι → ℕ} {P : ι → ℕ → Prop}
    (f : ι → Ω) (a : Γ), (∀ i, g (f i) = a) → Seed.Integral.Fits N P (x ∘ f) →
    Seed.Integral.Runs N P (RowProgram.pad ∘ x ∘ f) q (y ∘ f)

theorem RowProgram.pad_fits {ι : Type 1} {N : ι → ℕ} {P : ι → ℕ → Prop}
    {x : ι → Value} (h : Seed.Integral.Fits N P x) : Seed.Integral.Fits N P (fun i ↦ .pair (Seed.seed true) (x i)) :=
  ⟨((Small.const (Seed.seed true).words).add h.1).add (.const 1),
    (Small.const (Seed.seed true).width).max h.2⟩

theorem RowProgram.id (g : Ω → Γ) (x : Ω → Value) :
    RowProgram.uniform g x x :=
  ⟨_,fun _ _ _ h ↦ (RowProgram.pad_fits h).second⟩

theorem RowProgram.pair (h : RowProgram.uniform g x y)
    (k : RowProgram.uniform g x z) :
    RowProgram.uniform g x (fun u ↦ .pair (y u) (z u)) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨.pair p q,fun f a he hx ↦ (h f a he hx).pair (k f a he hx)⟩

theorem RowProgram.comp (h : RowProgram.uniform g x y)
    (k : RowProgram.uniform g y z) :
    RowProgram.uniform g x z := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  refine ⟨.comp (.pair (.rational (.prim .fst)) p) q,fun f a he hx ↦ ?_⟩
  have hy := h f a he hx
  exact ((RowProgram.pad_fits hx).first.pair hy).comp (k f a he hy.out)

def RowProgram.env (x : Ω → Value) :=
  make (fun u ↦ (x u).words) x Small.base

theorem RowProgram.isp (g : Ω → Γ)
    (h : ISP (RowProgram.env x) y) : RowProgram.uniform g x y := by
  obtain ⟨q,t,he,ht,e,hw⟩ := Seed.Integral.simulated h
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,fun f _ _ hx ↦ ⟨t ∘ f,fun i ↦ he (f i),?_,?_⟩⟩
  · exact ((hx.1.add (.const 2)).pow d).mono fun i ↦ hd (f i)
  exact (((hx.1.of_time.add hx.2).add (.const 2)).pow e).mono fun i ↦ hw (f i) _ le_rfl

theorem RowProgram.sp (g : Ω → Γ)
    (h : SP (RowProgram.env x) y) : RowProgram.uniform g x y :=
  RowProgram.isp g (h.integer fun _ ↦ rfl)

theorem RowProgram.call {q : ICode} {s d e C : Ω → ℕ}
    (hs : Time (fun u ↦ (x u).words) s)
    (hd : ∀ a, ∃ b, ∀ u, g u = a → d u ≤ b ∧ e u ≤ b ∧ C u ≤ b)
    (run : ∀ u, ∃ t, IExec q (x u) t (y u) ∧ t.time ≤ C u * (s u + 2)^d u ∧
      t.bits ≤ C u * (s u + (x u).width + 2)^e u) : RowProgram.uniform g x y := by
  choose t he ht hw using run
  obtain ⟨m,hm⟩ := hs.bound
  refine ⟨.comp (.rational (.prim .snd)) q,?_⟩
  intro ι N P f a ha hx
  obtain ⟨b,hb⟩ := hd a
  have hsize : Time N (s ∘ f) := ((hx.1.add (.const 2)).pow m).mono fun i ↦ hm (f i)
  refine (RowProgram.pad_fits hx).second.comp ⟨t ∘ f,fun i ↦ he (f i),?_,?_⟩
  · refine ((Small.const b).mul ((hsize.add (.const 2)).pow b)).mono fun i ↦ ?_
    obtain ⟨hd,_,hc⟩ := hb _ (ha i)
    exact (ht (f i)).trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd))
  refine ((Small.const b).mul (((hsize.of_time.add hx.2).add (.const 2)).pow b)).mono fun i ↦ ?_
  obtain ⟨_,he,hc⟩ := hb _ (ha i)
  exact (hw (f i)).trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) he))

theorem RowProgram.tab {r : Ω → ℕ} {v : ∀ u, Fin (r u) → Value}
    (count : RowProgram.uniform g x (fun u ↦ .idx (r u)))
    (body : RowProgram.uniform (fun i : Steps r ↦ g i.1)
      (fun i ↦ .pair (x i.1) (.idx i.2.val)) (fun i ↦ v i.1 i.2)) :
    RowProgram.uniform g x (fun u ↦ .vec (r u) (v u)) := by
  obtain ⟨p,count⟩ := count
  obtain ⟨q,body⟩ := body
  let l := ICode.rational (.prim .fst)
  let t := ICode.rational (.prim .snd)
  refine ⟨.tab p (.comp (.pair (l.comp l) (.pair (l.comp t) t)) q),?_⟩
  intro ι N P f a ha hx
  have hc := count f a ha hx
  let L := r ∘ f
  have hn : Time N L := hc.out.1.mono fun i ↦ Nat.le_succ _
  have hi : Seed.Integral.Fits (fun i : Steps L ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ .idx i.2.val) :=
    ⟨(hn.pull Sigma.fst).mono fun i ↦ i.2.isLt,.const 0⟩
  have hx' : Seed.Integral.Fits (fun i : Steps L ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ x (f i.1)) :=
    ⟨hx.1.pull Sigma.fst,hx.2.pull Sigma.fst⟩
  have hp := RowProgram.pad_fits hx'
  have hs : Seed.Integral.Fits (fun i : Steps L ↦ N i.1) (fun i ↦ P i.1)
      (fun i ↦ .pair (.pair (Seed.seed true) (x (f i.1))) (.idx i.2.val)) :=
    ⟨(hp.1.add hi.1).add (.const 1),hp.2.max hi.2⟩
  have get := (hs.first.comp hp.second).pair hs.second
  have hb := ((hs.first.comp hp.first).pair get).comp
    (body (fun i : Steps L ↦ ⟨f i.1,i.2⟩) a (fun i ↦ ha i.1) get.out)
  obtain ⟨b,hb,bt,bw⟩ := hb
  obtain ⟨c,hc,ct,cw⟩ := hc
  have ht := (Small.sum (f := fun u i ↦ (b ⟨u,i⟩).time) bt hn).add ((hn.add (.const 1)).pow 2)
  have hw := Small.sup (N := N) (P := P) (f := fun u i ↦ (b ⟨u,i⟩).bits) bw
  exact ⟨fun u ↦ (c u).join (.many fun i ↦ b ⟨u,i⟩),fun u ↦ .tab (hc u) fun i ↦ hb ⟨u,i⟩,
    (ct.add ht).add (.const 1),cw.max hw⟩

end

section
variable {Ω : Type 1} {Γ : Type*} {g : Ω → Γ} {x y : Ω → Value}

/-- Extract a reply on each input. Every run in the family uses the same code. -/
theorem RowProgram.invoke {q : ICode} {s : Ω → ℕ}
    {accept : Ω → Value → Prop}
    (hs : Time (fun u ↦ (x u).words) s)
    (run : ∀ a, ∃ d e C, ∀ u, g u = a → Runs q d e (s u) (x u) (accept u) C) :
    ∃ y, RowProgram.uniform g x y ∧ ∀ u, accept u (y u) := by
  choose d e C h using run
  choose t y he _ ht hw ha using fun u ↦ h (g u) u rfl
  refine ⟨y,RowProgram.call (q := q) (d := d ∘ g) (e := e ∘ g) (C := C ∘ g)
    hs ?_ (fun u ↦ ⟨t u,he u,ht u,hw u⟩),ha⟩
  exact fun a ↦ ⟨d a + e a + C a,fun u ho ↦ by simp only [Function.comp_apply,ho]; omega⟩

def RowProgram.item {A : Ω → Type} (x : Ω → Value)
    (enc : ∀ u, A u → Value) (L : ∀ u, List (A u)) (i : Scan L) :=
  Value.pair (x i.1) (enc i.1 ((L i.1).get i.2))

theorem RowProgram.batch {A : Ω → Type} {enc : ∀ u, A u → Value}
    {L : ∀ u, List (A u)} {v : Scan L → Value}
    (h : RowProgram.uniform g x (fun u ↦ .list (enc u) (L u)))
    (body : RowProgram.uniform (fun i : Scan L ↦ g i.1)
      (RowProgram.item x enc L) v) :
    RowProgram.uniform g x
      (fun u ↦ .vec (L u).length (fun j ↦ v ⟨u,j⟩)) := by
  let t := fun u ↦ Value.pair (x u) (.list (enc u) (L u))
  have ht : RowProgram.uniform g x t := RowProgram.pair (RowProgram.id g x) h
  refine RowProgram.comp ht (RowProgram.tab ?_ (RowProgram.comp ?_ body))
  · have a : SP (RowProgram.env t) t := Run.arg _
    exact RowProgram.sp _ a.snd.len
  let w := fun i : Scan L ↦ Value.pair (t i.1) (.idx i.2.val)
  have a : SP (RowProgram.env w) w := Run.arg _
  exact RowProgram.sp _ (a.fst.fst.both (a.fst.snd.listGet (i := fun i ↦ i.2) a.snd))

def RowProgram.ans {n : ℕ} (a : Option (Vec ℤ n)) : Value :=
  .pair (.bit a.isSome) (.integerVector (a.getD 0))

def RowProgram.min {r : ℕ} (c : Fractions n) (v : Fin r → Option (Vec ℤ n)) :=
  let i := Graphic.cheapest (fun i ↦ (v i).isSome = true)
    (fun i ↦ evaluate c.val ((v i).getD 0))
  i.bind v

theorem RowProgram.min_spec {r : ℕ} (c : Fractions n)
    (v : Fin r → Option (Vec ℤ n)) :
    RowProgram.best (fun x ↦ ∃ i, v i = some x) c (RowProgram.min c v) := by
  unfold RowProgram.min
  cases h : Graphic.cheapest (fun i ↦ (v i).isSome = true)
      (fun i ↦ evaluate c.val ((v i).getD 0)) with
  | none =>
    refine ⟨fun _ e ↦ by contradiction,?_⟩
    rintro y ⟨i,hi⟩
    exact (Graphic.cheapest_none h i (by simp [hi])).elim
  | some i =>
    obtain ⟨hi,ho⟩ := Graphic.cheapest_some h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hi
    refine ⟨fun _ e ↦ ⟨i,e⟩,?_⟩
    rintro y ⟨j,hj⟩
    exact ⟨x,hx,by simpa [hx,hj] using ho j (by simp [hj])⟩

theorem RowProgram.min_code {E : Env Ω} {n r : Ω → ℕ} {c : ∀ u, Fractions (n u)}
    {v : ∀ u, Fin (r u) → Option (Vec ℤ (n u))}
    (hc : SP E (fun u ↦ .fractions (c u)))
    (hv : SP E (fun u ↦ .vec (r u) fun i ↦ RowProgram.ans (v u i))) :
    SP E (fun u ↦ RowProgram.ans (RowProgram.min (c u) (v u))) := by
  let ok := fun u i ↦ (v u i).isSome = true
  let price := fun u i ↦ evaluate (c u).val ((v u i).getD 0)
  have flags : SP E (fun u ↦ .vec (r u) fun i ↦ .bit (decide (ok u i))) := by
    refine hv.len.vec fun _ l hi ↦ ?_
    exact ((hv.pull l).get (i := fun i ↦ i.2) hi).fst.holds
  have prices : SP E (fun u ↦ .rats (price u)) := by
    refine hv.len.vector fun _ l hi ↦ ?_
    have hx := ((hv.pull l).get (i := fun i ↦ i.2) hi).snd
    exact ((hc.fractionValues.pull l).dot hx).congr fun i ↦ by dsimp only [price];rw [evaluate_eq_dot]
  let idx := fun u ↦ Graphic.cheapest (ok u) (price u)
  have hh : SP E (fun u ↦ .chosenIndex (idx u)) := flags.cheapestIndex prices
  refine hh.fst.holds.branchOn ?_ ?_
  · intro D l
    let j := fun u : {u // (idx u).isSome = true} ↦ (idx u.1).get u.2
    have hj (u) : idx u.val = some (j u) := (Option.some_get u.2).symm
    have hi : SP D (fun u ↦ .idx (j u).val) := (hh.snd.pull l).congr fun u ↦ by rw [hj]; rfl
    refine ((hv.pull l).get hi).congr fun u ↦ ?_
    change _ = RowProgram.ans ((idx u.val).bind _)
    rw [hj]; rfl
  intro D l
  refine ((Run.no D).both (hc.fst.len.zeroHeights.pull l)).congr fun u ↦ ?_
  change _ = RowProgram.ans ((idx u.val).bind _)
  rw [Option.not_isSome_iff_eq_none.mp u.2]; rfl

theorem RowProgram.batch_min {A : Ω → Type} {enc : ∀ u, A u → Value}
    {L : ∀ u, List (A u)} {n : Ω → ℕ} {c : ∀ u, Fractions (n u)}
    {v : ∀ i : Scan L, Option (Vec ℤ (n i.1))}
    (hc : RowProgram.uniform g x (fun u ↦ .fractions (c u)))
    (h : RowProgram.uniform g x (fun u ↦ .list (enc u) (L u)))
    (body : RowProgram.uniform (fun i : Scan L ↦ g i.1)
      (RowProgram.item x enc L) (fun i ↦ RowProgram.ans (v i))) :
    RowProgram.uniform g x
      (fun u ↦ RowProgram.ans (RowProgram.min (c u)
        (fun j : Fin (L u).length ↦ v ⟨u,j⟩))) := by
  have hs := RowProgram.pair hc (RowProgram.batch h body)
  refine RowProgram.comp hs (RowProgram.sp _ ?_)
  have a := Run.arg (RowProgram.env (fun u ↦ Value.pair (.fractions (c u))
    (.vec (L u).length (fun j ↦ RowProgram.ans (v ⟨u,j⟩)))))
  exact RowProgram.min_code a.fst a.snd
end

end GroupOptimization.GroupConstrainedIP
