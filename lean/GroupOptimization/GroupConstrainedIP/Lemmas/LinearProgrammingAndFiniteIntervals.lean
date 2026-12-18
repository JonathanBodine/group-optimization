import GroupOptimization.RAM.Extraction
import GroupOptimization.Circuits.Duality
import GroupOptimization.GroupConstrainedIP.Lemmas.BoundedTUProblem
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Face

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Circuits

/-- Equation (E.1). The orthogonal complement of U under the ordinary dot product.
Intersect the kernels of the linear forms y ↦ x ⬝ᵥ y for x in U. -/
def orthogonalSpace {n : ℕ} (U : Submodule ℝ (Vec ℝ n)) : Submodule ℝ (Vec ℝ n) :=
  ⨅ x : U, LinearMap.ker (dotProductEquiv ℝ (Fin n) x.val)

/-- Lemma E.2. In the column order K, delete column i and sign its determinant
as in expansion along an appended last row. Both row and column numbers start at zero. -/
def signedCofactor {p n : ℕ} (A : Mat ℤ p n) (K : Fin (p+1) ↪ Fin n) (i : Fin (p+1)) : ℤ :=
  (-1 : ℤ) ^ (p + i.val) * (A.submatrix id (K ∘ i.succAbove)).det

/-- Lemma E.2 (Circuit entries). Orthogonal complements preserve the normalized height
as in (E.1), and that height bounds every coordinate of each circuit.

For Claim 10.A, take a primitive circuit f of ker A. The columns K contain its support
and deleting the support column K j leaves a basis. Dividing the signed cofactors by
the gcd g of all maximal minors gives one nonzero integral multiple a of f on K.
The product identity expresses this division exactly, including the zeros off the support. -/
theorem circuitEntries :
    (∀ n (U : Submodule ℝ (Vec ℝ n)), RationalSpace U →
      μ U = μ (orthogonalSpace U) ∧
      ∀ f, Circuit U f → ∀ i, (f i).natAbs ≤ μ U) ∧
    ∀ (p n : ℕ) (A : Mat ℤ p n), (overQ A).rank = p →
      ∀ f, Circuit (kernel A) f →
      ∀ (K : Fin (p+1) ↪ Fin n) (j : Fin (p+1)),
        f (K j) ≠ 0 → Function.support f ⊆ Set.range K →
        (A.submatrix id (K ∘ j.succAbove)).det ≠ 0 →
        let g := Finset.univ.gcd fun J : Fin p → Fin n ↦ (A.submatrix id J).det.natAbs
        0 < g ∧ ∃ a : ℤ, a ≠ 0 ∧ ∀ i, signedCofactor A K i = a * (g : ℤ) * f (K i) := by
  refine ⟨fun _ _ hu ↦ MinorBounds.dual_bound hu, ?_⟩
  intro p n A _ f hf K j hj hs hd g
  have hg : 0 < g := Nat.pos_of_ne_zero
    (MinorBounds.content_ne_zero ⟨K ∘ j.succAbove, Int.natAbs_ne_zero.mpr hd⟩)
  -- The last column of the adjugate is the signed dependence.
  let M : Mat ℤ (p+1) (p+1) := Matrix.of fun i ↦
    Fin.lastCases (motive := fun _ ↦ Vec ℤ (p+1)) (Pi.single j 1) (fun k ↦ A k ∘ K) i
  have he (i) : M.adjugate i (Fin.last p) = signedCofactor A K i := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    have h : M.submatrix Fin.castSucc i.succAbove = A.submatrix id (K ∘ i.succAbove) := by
      ext k l
      simp [M]
    rw [h]
    rfl
  have ho (i) (hi : i ∉ Set.range K) : f i = 0 := by
    by_contra hn
    exact hi (hs hn)
  have hz : A *ᵥ f = 0 := MinorBounds.mem_null.mp hf.2.1
  have hm : M *ᵥ (f ∘ K) = Pi.single (Fin.last p) (f (K j)) := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [mulVec,M,single_dotProduct]
    | cast k =>
      have h : (A k ∘ K) ⬝ᵥ (f ∘ K) = A k ⬝ᵥ f :=
        Fintype.sum_of_injective K K.injective _ _
          (fun i hi ↦ by rw [ho i hi, mul_zero]) (fun _ ↦ rfl)
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
      change M k.castSucc ⬝ᵥ (f ∘ K) = 0
      rw [show M k.castSucc = A k ∘ K by ext; simp [M],h]
      exact congrFun hz k
  have cross (i) : signedCofactor A K i * f (K j) = M.det * f (K i) := by
    have h := congrArg M.adjugate.mulVec hm
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
    simpa [mulVec,dotProduct_single,he] using (congrFun h i).symm
  -- Primitivity removes f from the common divisibility of det(M) f.
  have div : (g : ℤ) * f (K j) ∣ M.det := by
    have h : ((g : ℤ) * f (K j)).natAbs ∣
        Finset.univ.gcd (fun i ↦ M.det.natAbs * (f i).natAbs) := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      rw [← Int.natAbs_mul, Int.natAbs_dvd_natAbs]
      by_cases hi : i ∈ Set.range K
      · obtain ⟨k,rfl⟩ := hi
        rw [← cross]
        refine mul_dvd_mul (dvd_mul_of_dvd_right ?_ _) (dvd_refl _)
        exact Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ (K ∘ k.succAbove)))
      rw [ho i hi, mul_zero]
      exact dvd_zero _
    simpa only [Finset.gcd_mul_left, normalize_eq, hf.2.2.1, mul_one,
      Int.natAbs_dvd_natAbs] using h
  obtain ⟨a,ha⟩ := div
  have eq (i) : signedCofactor A K i = a * (g : ℤ) * f (K i) := by
    apply mul_right_cancel₀ hj
    rw [cross,ha]
    ring
  refine ⟨hg,a,?_,eq⟩
  intro h
  have hne : signedCofactor A K j ≠ 0 := mul_ne_zero (by simp) hd
  exact hne (by rw [eq,h,zero_mul,zero_mul])

/-- Claims E.A–E.C. Extend ordinary integer code by the permitted comparison at t.
The two explicit fractions are the slope and intercept. All other operations are those
of Model.lean. The unknown real parameter is never stored in a register. -/
inductive AffineCode where
  | ordinary (q : ICode)
  | compare
  | pair (left right : AffineCode)
  | comp (first second : AffineCode)
  | branch (test yes no : AffineCode)
  | tab (count body : AffineCode)
  | loop (count init body : AffineCode)

/-- Claims E.A–E.C. The sign test reads a and b from numerator and positive denominator arrays.
Cost.step includes the widths of all four integers. Thus Lemma E.1 can form −b/a for a
changing comparison and shift the LP right side using explicit fractions. The ordinary
code pays for producing the arrays. Only the branch taken can depend on t. -/
def AffineCode.run (t : ℝ) : AffineCode → RunSpec
  | .ordinary q => fun x post ↦ ∃ c y, IExec q x c y ∧ post c y
  | .compare => fun x post ↦ ∃ coeff : Fractions 2, x = .fractions coeff ∧
      let y := Value.bit (decide ((coeff.val 0 : ℝ) * t + coeff.val 1 ≤ 0))
      post (.step x y) y
  | .pair p q => RunSpec.pair (run t p) (run t q)
  | .comp p q => RunSpec.comp (run t p) (run t q)
  | .branch p q r => RunSpec.branch (run t p) (run t q) (run t r)
  | .tab p q => RunSpec.tab (run t p) (run t q)
  | .loop p q r => RunSpec.loop (run t p) (run t q) (run t r)

/-- Claims E.A–E.C. As in Runs, bound time by the dimension parameter and register
width by dimensions and input width. Comparisons at t incur no solver calls. -/
def AffineCode.Runs (q : AffineCode) (t : ℝ) (d e s : ℕ)
    (input : Value) (accept : Value → Prop) :=
  AffineCode.run t q input fun cost out ↦
    cost.calls = 0 ∧ cost.time ≤ (s+2)^d ∧ cost.bits ≤ (s+input.width+2)^e ∧ accept out

/-- Claims E.A–E.C. The two signed unit rows bounding each coordinate of x have
zero coefficient in the adjoined column. The bounds on t are supplied separately. -/
def FixedBoxRows {p n : ℕ} (A : Mat ℤ p n) (a : Vec ℤ p) :=
  ∀ j, ∀ s : ℤ, |s| = 1 → ∃ i, A i = s • (1 : Mat ℤ n n) j ∧ a i = 0

/-- Claim E.A. A polynomial bound on the given right-side numerators and denominators.
The exponent K is fixed before the algorithm. The arbitrary cost is outside this bound. -/
def PolynomialRightSide (n B K : ℕ) {p : ℕ} (b : Fractions p) :=
  (Value.fractions b).width ≤ (p+n+B+2)^K

/-- Claim E.A. On a nonempty bounded polyhedron, find independent tight rows
whose span contains c and whose equalities cut out precisely the optimal face. -/
def OptimalFaceEquations :=
  ∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n),
    (∀ i j, (A i j).natAbs.size ≤ B) →
    let P := {x | overQ A *ᵥ x ≤ b.val}
    P.Nonempty → Bornology.IsBounded P →
    Runs q d e (p+n+B) (lpInput A b c B) fun out ↦
      ∃ E : Finset (Fin p), out = .mask E ∧ LinearIndepOn ℚ (overQ A).row E ∧
        c.val ∈ Submodule.span ℚ ((overQ A).row '' E) ∧
        ∀ x ∈ P, ((∀ y ∈ P, c.val ⬝ᵥ y ≤ c.val ⬝ᵥ x) ↔
          (∀ i ∈ E, (overQ A *ᵥ x) i = b.val i))

/-- Claim E.A, computing the multipliers. With data of polynomial size, return
an explicit maximizer for arbitrary rational cost, as used for the Farkas test
in Claim E.B and the improving direction in Lemma 2.1. -/
def PolynomialDataOptimizer :=
  ∀ K : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n),
      (∀ i j, (A i j).natAbs.size ≤ B) → PolynomialRightSide n B K b →
      let P := {x | overQ A *ᵥ x ≤ b.val}
      P.Nonempty → Bornology.IsBounded P →
      Runs q d e (p+n+B) (lpInput A b c B) fun out ↦
        ∃ x : Fractions n, out = .fractions x ∧ x.val ∈ P ∧
          ∀ y ∈ P, c.val ⬝ᵥ y ≤ c.val ⬝ᵥ x.val

/-- Claim E.A as used in Claim E.C. The multiplier polytope is fixed and has data
of polynomial size. For objective c + t v, each branch gives a fixed rational optimizer.
Both cost vectors are explicit and only the affine tests can depend on t. -/
def AffineObjectiveOptimizer :=
  ∀ K : ℕ, ∃ (q : AffineCode) (d e : ℕ),
    ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c v : Fractions n),
      (∀ i j, (A i j).natAbs.size ≤ B) → PolynomialRightSide n B K b →
      let P := {x | realMat A *ᵥ x ≤ ratVec ℝ b.val}
      P.Nonempty → Bornology.IsBounded P →
      ∀ t : ℝ, let cost := ratVec ℝ c.val + t • ratVec ℝ v.val
      q.Runs t d e (p+n+B) (.pair (lpInput A b c B) (.fractions v)) fun out ↦
        ∃ x : Fractions n, out = .fractions x ∧ ratVec ℝ x.val ∈ P ∧
          ∀ y ∈ P, cost ⬝ᵥ y ≤ cost ⬝ᵥ ratVec ℝ x.val

/-- Claim E.A on a feasible slice in Claim E.C. With right side b − ta, return
the independent tight rows defining the optimal face using only affine tests at t. -/
def AffineFaceEquations :=
  ∃ (q : AffineCode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (a : Vec ℤ p)
    (b : Fractions p) (c : Fractions n) (bounds : Fractions 2),
    (∀ i j, (A i j).natAbs.size ≤ B) → FixedBoxRows A a →
    ∀ t : ℝ, bounds.val 0 ≤ t → t ≤ (bounds.val 1 : ℝ) →
    let input := Value.pair (lpInput A b c B) (.pair (.integerVector a) (.fractions bounds))
    let rhs := ratVec ℝ b.val - t • intVec ℝ a
    let P := {x | realMat A *ᵥ x ≤ rhs}
    P.Nonempty → q.Runs t d e (p+n+B) input fun out ↦
      ∃ E : Finset (Fin p), out = .mask E ∧ LinearIndepOn ℚ (overQ A).row E ∧
        c.val ∈ Submodule.span ℚ ((overQ A).row '' E) ∧
        ∀ x ∈ P, ((∀ y ∈ P, ratVec ℝ c.val ⬝ᵥ y ≤ ratVec ℝ c.val ⬝ᵥ x) ↔
          (∀ i ∈ E, (realMat A *ᵥ x) i = rhs i))

namespace equationsForOptimalFace_aux_program

/- We first optimize an affine objective over a fixed bounded polyhedron.
The projected objective is affine on each branch. Its rounded coefficients
determine a rational LP whose large multipliers force further tight rows.
For an affine right side we apply this procedure to a bounded dual problem
and extract an independent set of rows from an optimal multiplier. -/

open Certificates Seed.Integral

variable {Ω Ω' : Type} {E : Env Ω} {D : Env Ω'} {t : Ω → ℝ}
  {x y : Ω → Value} {n : Ω → ℕ}

-- The two units are available once a nonempty denominator array has been read.
def Ready (E : Env Ω) :=
  (∀ u, E.oracle u = silent) ∧ Act E E.src ∧ Act E (fun _ ↦ Seed.seed true)

theorem Ready.plain (r : Ready E) (h : SP E x) : Act E x := by
  obtain ⟨_,run⟩ := simulated (h.integer r.1)
  obtain ⟨_,arg⟩ := r.2.2.pair r.2.1
  exact ⟨_,arg.comp run⟩

theorem Ready.extend (r : Ready E) {π : Ω' → Ω} (l : Lift D E π)
    (h : Act D D.src) (a : Act D fun i ↦ E.src (π i)) : Ready D := by
  obtain ⟨q,c,he,ht,hb⟩ := r.2.2
  obtain ⟨p,hp⟩ := a
  refine ⟨fun i ↦ (l.oracle i).trans (r.1 _),h,_,hp.comp (q := q)
    ⟨fun i ↦ c (π i),fun i ↦ he (π i),?_,?_⟩⟩
  · rw [l.dim]; exact ht.pull π
  rw [l.dim]; exact (hb.pull π).restrict l.pre

def Trace (t : ℝ) (p : AffineCode) (x : Value) (a : Cost) (y : Value) :=
  ∀ post, post a y → p.run t x post

def Actual (E : Env Ω) (t : Ω → ℝ) (x : Ω → Value) : Prop :=
  Fits E.N E.pre x ∧ ∃ (p : AffineCode) (a : Ω → Cost),
    (∀ u, Trace (t u) p (E.src u) (a u) (x u)) ∧ (∀ u, (a u).calls = 0) ∧
    Time E.N (fun u ↦ (a u).time) ∧ Small E.N E.pre (fun u ↦ (a u).bits)

def AP (E : Env Ω) (t : Ω → ℝ) (x : Ω → Value) : Prop :=
  Ready E → Actual E t x

namespace AP

theorem plain (h : SP E x) : AP E t x := by
  intro r
  obtain ⟨q,hq⟩ := r.plain h
  refine ⟨hq.out, .ordinary q, ?_⟩
  obtain ⟨a,he,ht,hb⟩ := hq
  exact ⟨a,fun u _ o ↦ ⟨_,_,he u,o⟩,fun u ↦ (noCalls (he u)).1,ht,hb⟩

theorem congr (h : AP E t x) (e : ∀ u, x u = y u) : AP E t y := by rwa [← funext e]

theorem pair (h : AP E t x) (k : AP E t y) : AP E t (fun u ↦ .pair (x u) (y u)) := by
  intro r
  obtain ⟨hx,p,a,he,hc,ht,hw⟩ := h r
  obtain ⟨hy,q,b,he',hc',ht',hw'⟩ := k r
  have xy := (hx.1.add hy.1).add (.const 1)
  have op := ((((Small.const 1).add hx.1).add hy.1).add xy).pow 2
  exact ⟨⟨xy,hx.2.max hy.2⟩,.pair p q,fun u ↦ .pair (a u) (b u) (x u) (y u),
    fun u _ o ↦ he u _ (he' u _ o),fun u ↦ by simp [Cost.pair,Cost.join,hc,hc'],
    (((ht.add ht').add (.const 1)).add op),(hw.max hw').max (hx.2.max hy.2)⟩

theorem share (h : AP E t x)
    (body : ∀ D : Env Ω, Lift D E id → SP D x → AP D t y) : AP E t y := by
  intro r
  obtain ⟨hx,p,a,he,hc,ht,hw⟩ := ((plain (Run.arg E)).pair h) r
  let D : Env Ω := ⟨E.oracle,E.N,fun u ↦ .pair (E.src u) (x u),E.pre,hx.1,hx.2⟩
  have ha : SP D (fun u ↦ .pair (E.src u) (x u)) := Run.arg D
  have l : Lift D E id := ⟨fun _ ↦ rfl,rfl,fun _ _ t ↦ t,ha.fst⟩
  have f : Act D (fun u ↦ .pair (E.src u) (x u)) := Act.arg D rfl
  obtain ⟨hy,q,b,hf,hd,ht',hw'⟩ := body D l ha.snd (r.extend l f f.fst)
  exact ⟨hy,.comp p q,fun u ↦ .join (a u) (b u),fun u _ o ↦ he u _ (hf u _ o),
    fun u ↦ by simp [Cost.join,hc,hd],(ht.add ht').add (.const 1),hw.max hw'⟩

theorem compare {v : Ω → Fractions 2} (h : SP E (fun u ↦ .fractions (v u))) :
    AP E t (fun u ↦ .bit (decide (((v u).val 0 : ℝ) * t u + (v u).val 1 ≤ 0))) := by
  intro r
  obtain ⟨hx,p,a,he,hc,ht,hw⟩ := plain (t := t) h r
  let y := fun u ↦ Value.bit (decide (((v u).val 0 : ℝ) * t u + (v u).val 1 ≤ 0))
  refine ⟨⟨.const 1,.const 0⟩,.comp p .compare,
    fun u ↦ (a u).join (.step (.fractions (v u)) (y u)),?_,?_,
    (ht.add (((hx.1.add (.const 1)).add (.const 1)).pow 2)).add (.const 1),hw.max (hx.2.max (.const 0))⟩
  · intro u post o
    rw [AffineCode.run,RunSpec.comp]
    apply he u
    rw [AffineCode.run]
    exact ⟨v u,rfl,o⟩
  intro u; simp [Cost.join,Cost.step,hc]

theorem tabulate {n : ℕ} {t : ℝ} {q : AffineCode} {x : Value} {a : Fin n → Cost} {v : Fin n → Value}
    (body : ∀ i, Trace t q (.pair x (.idx i.val)) (a i) (v i))
    (post : (Fin n → Cost) → (Fin n → Value) → Prop) (out : post a v) :
    tabRuns (q.run t) x n post := by
  induction n with
  | zero =>
    rw [tabRuns]
    rwa [show a = Fin.elim0 from funext fun i ↦ i.elim0,
      show v = Fin.elim0 from funext fun i ↦ i.elim0] at out
  | succ n ih =>
    rw [tabRuns]
    apply ih (v := Fin.init (α := fun _ ↦ Value) v) (a := Fin.init (α := fun _ ↦ Cost) a)
      (fun i ↦ body i.castSucc)
    apply body (Fin.last n)
    rwa [Fin.snoc_init_self (α := fun _ ↦ Value) v, Fin.snoc_init_self (α := fun _ ↦ Cost) a]

theorem iterate {n : ℕ} {t : ℝ} {q : AffineCode} {x : Value} {v : ℕ → Value} {a : Fin n → Cost}
    (body : ∀ i : Fin n, Trace t q (.pair x (.pair (.idx i.val) (v i.val))) (a i) (v (i.val+1)))
    (post : (Fin n → Cost) → Value → Prop) (out : post a (v n)) :
    loopRuns (q.run t) x (v 0) n post := by
  induction n with
  | zero =>
    rw [loopRuns]
    rwa [show a = Fin.elim0 from funext fun i ↦ i.elim0] at out
  | succ n ih =>
    rw [loopRuns]
    apply ih (a := Fin.init (α := fun _ ↦ Cost) a) (fun i ↦ body i.castSucc)
    apply body (Fin.last n)
    rwa [Fin.snoc_init_self (α := fun _ ↦ Cost) a]

theorem vec {v : ∀ u, Fin (n u) → Value} (count : SP E (fun u ↦ .idx (n u)))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      AP D (fun i ↦ t i.1) (fun i ↦ v i.1 i.2)) :
    AP E t (fun u ↦ .vec (n u) (v u)) := by
  intro r
  have hn := count.idx_time
  have hiw : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) :=
    ⟨fun i ↦ E.oracle i.1,fun i ↦ E.N i.1,fun i ↦ .pair (E.src i.1) (.idx i.2.val),
      fun i ↦ E.pre i.1,((E.words.pull Sigma.fst).add hiw).add (.const 1),
      (E.width.pull Sigma.fst).max (.const 0)⟩
  have hi : SP D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Run.arg D
  have l : Lift D E Sigma.fst := ⟨fun _ ↦ rfl,rfl,fun _ _ h ↦ h,hi.fst⟩
  have f : Act D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Act.arg D rfl
  obtain ⟨_,p,a,he,hc,ht,hw⟩ := plain (t := t) count r
  obtain ⟨hv,q,b,hf,hd,ht',hw'⟩ := body D l hi.snd (r.extend l f f.fst)
  obtain ⟨mt,mw⟩ := Seed.Euclidean.iterations (P := E.pre) (t := b) hn ht' hw'
  refine ⟨⟨((Small.sum (f := fun u i ↦ (v u i).words) hv.1 hn).add hn).add (.const 1),
      Small.sup (f := fun u i ↦ (v u i).width) hv.2⟩,
    .tab p q,fun u ↦ (a u).join (.many fun i ↦ b ⟨u,i⟩),?_,?_,(ht.add mt).add (.const 1),hw.max mw⟩
  · intro u post o
    rw [AffineCode.run,RunSpec.tab]
    apply he u
    exact tabulate (v := v u) (a := fun i ↦ b ⟨u,i⟩) (fun i ↦ hf ⟨u,i⟩) _ o
  intro u; simp [Cost.join,Cost.many,hc,hd]

theorem fold {s : Ω → ℕ → Value}
    (count : SP E (fun u ↦ .idx (n u))) (init : SP E (fun u ↦ s u 0))
    (store : Storage E n s (fun _ _ _ ↦ True))
    (last : Fits E.N E.pre (fun u ↦ s u (n u)))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ s i.1 i.2.val) → AP D (fun i ↦ t i.1) (fun i ↦ s i.1 (i.2.val+1))) :
    AP E t (fun u ↦ s u (n u)) := by
  intro r
  have hn := count.idx_time
  have hiw : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) :=
    ⟨fun i ↦ E.oracle i.1,fun i ↦ E.N i.1,fun i ↦ .pair (E.src i.1) (.pair (.idx i.2.val) (s i.1 i.2.val)),
      fun i ↦ E.pre i.1,((E.words.pull Sigma.fst).add ((hiw.add store.words).add (.const 1))).add (.const 1),
      (E.width.pull Sigma.fst).max ((Small.const 0).max (store.width.restrict fun _ _ ht ↦ ⟨ht,trivial⟩))⟩
  have hi : SP D (fun i ↦ .pair (E.src i.1) (.pair (.idx i.2.val) (s i.1 i.2.val))) := Run.arg D
  have l : Lift D E Sigma.fst := ⟨fun _ ↦ rfl,rfl,fun _ _ h ↦ h,hi.fst⟩
  have f : Act D (fun i ↦ .pair (E.src i.1) (.pair (.idx i.2.val) (s i.1 i.2.val))) := Act.arg D rfl
  obtain ⟨_,p,a,he,hc,ht,hw⟩ := plain (t := t) count r
  obtain ⟨_,q,b,hf,hd,hu,hv⟩ := plain (t := t) init r
  obtain ⟨_,z,c,hg,hh,ht',hw'⟩ := body D l hi.snd.fst hi.snd.snd (r.extend l f f.fst)
  obtain ⟨mt,mw⟩ := Seed.Euclidean.iterations (P := E.pre) (t := c) hn ht' hw'
  refine ⟨last,.loop p q z,fun u ↦ (a u).join ((b u).join (.many fun i ↦ c ⟨u,i⟩)),?_,?_,
    (ht.add ((hu.add mt).add (.const 1))).add (.const 1),hw.max (hv.max mw)⟩
  · intro u post o
    rw [AffineCode.run,RunSpec.loop]
    apply he u
    apply hf u
    exact iterate (v := s u) (a := fun i ↦ c ⟨u,i⟩) (fun i ↦ hg ⟨u,i⟩) _ o
  intro u; simp [Cost.join,Cost.many,hc,hd,hh]

end AP

open LP Finset

section
variable {m k : ℕ} {r : Vec ℝ m} {w : Vec ℤ m}

-- Once the signs are fixed, the ℓ₁ norm is affine. Bisection compares
-- multiples of this norm directly, so no division by a function of t is needed.
noncomputable def magnitude (r : Vec ℝ m) := ∑ i, |r i|

theorem magnitude_le (r : Vec ℝ m) (i : Fin m) : |r i| ≤ magnitude r :=
  Finset.single_le_sum (f := fun j ↦ |r j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

theorem mag_pos {r : Vec ℝ m} (hr : r ≠ 0) : 0 < magnitude r := by
  obtain ⟨i,hi⟩ := exists_coord hr
  exact (abs_pos.mpr hi).trans_le (magnitude_le _ i)

noncomputable def bisect (x R : ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let a := 2 * bisect x R k
    if ((a+1 : ℕ) : ℝ) * R ≤ 2^(k+1) * x then a+1 else a

theorem bisect_bound (x R : ℝ) (k : ℕ) : bisect x R k < 2^k := by
  induction k with
  | zero => simp [bisect]
  | succ k ih =>
    rw [bisect,pow_succ]
    split <;> omega

theorem bisect_spec {x R : ℝ} (hx : 0 ≤ x) (h : x ≤ R) (k : ℕ) :
    (bisect x R k : ℝ) * R ≤ 2^k * x ∧ 2^k * x ≤ ((bisect x R k : ℝ) + 1) * R := by
  induction k with
  | zero => simpa [bisect] using And.intro hx h
  | succ k ih =>
    rw [bisect,pow_succ]
    split
    · rename_i hh
      refine ⟨hh,?_⟩
      push_cast
      linarith
    rename_i hh
    push_cast at hh ⊢
    constructor <;> linarith

noncomputable def rounded (x R : ℝ) (k : ℕ) : ℤ :=
  let a := (bisect |x| R k : ℤ)
  if x ≤ 0 then -a else a

noncomputable def weights (r : Vec ℝ m) (k : ℕ) : Vec ℤ m :=
  fun i ↦ rounded (r i) (magnitude r) k

def Accurate (r : Vec ℝ m) (k : ℕ) (w : Vec ℤ m) : Prop :=
  ∀ i, |magnitude r * realVec w i - 2^k * r i| ≤ magnitude r

theorem accurate (r : Vec ℝ m) (k : ℕ) : Accurate r k (weights r k) := by
  intro i
  have hh := bisect_spec (abs_nonneg _) (magnitude_le r i) k
  have hn : 0 ≤ magnitude r := (abs_nonneg _).trans (magnitude_le r i)
  rw [abs_le]
  by_cases hi : r i ≤ 0
  · simp only [abs_of_nonpos hi] at hh
    simp only [weights,realVec,rounded,ite_eq_left hi,abs_of_nonpos hi,Int.cast_neg,
      Int.cast_natCast]
    constructor <;> linarith
  have hp := le_of_not_ge hi
  simp only [abs_of_nonneg hp] at hh
  simp only [weights,realVec,rounded,ite_eq_right hi,abs_of_nonneg hp,Int.cast_natCast]
  constructor <;> linarith

theorem Accurate.approx (hw : Accurate r k w) (v : Vec ℝ m) :
    |magnitude r * (realVec w ⬝ᵥ v) - 2^k * (r ⬝ᵥ v)| ≤ magnitude r * magnitude v := by
  let u := magnitude r • realVec w - ((2:ℝ)^k) • r
  have he : u ⬝ᵥ v = magnitude r * (realVec w ⬝ᵥ v) - 2^k * (r ⬝ᵥ v) := by
    rw [show u = _ from rfl,sub_dotProduct,smul_dotProduct,smul_dotProduct,
      smul_eq_mul,smul_eq_mul]
  rw [← he,show magnitude v = ∑ i, |v i| from rfl,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)

private theorem square (r : Vec ℝ m) : magnitude r ^ 2 ≤ (m : ℝ)^2 * (r ⬝ᵥ r) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m ↦ (1 : ℝ)) (fun i ↦ |r i|)
  have hh : magnitude r ^ 2 ≤ (m:ℝ) * (r ⬝ᵥ r) := by
    simpa [magnitude,dotProduct,sq_abs,sq] using h
  have hm : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide) m)
  exact hh.trans (mul_le_mul_of_nonneg_right hm (sum_nonneg fun _ _ ↦ mul_self_nonneg _))

end

section
variable {π : Ω' → Ω} {a b : Ω → ℤ} {x y : Ω → ℝ} {k : Ω → ℕ}

def whole {n : ℕ} (v : Vec ℤ n) : Fractions n := ⟨v,1,fun _ ↦ one_pos⟩

@[simp] theorem whole_val {n : ℕ} (v : Vec ℤ n) : (whole v).val = intVec ℚ v := by
  ext; simp [whole,Fractions.val,intVec]

theorem whole_prog {v : ∀ u, Vec ℤ (n u)} (h : SP E (fun u ↦ .integerVector (v u))) :
    SP E (fun u ↦ .fractions (whole (v u))) :=
  h.both (h.len.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp [whole])

def Scalar (E : Env Ω) (t x : Ω → ℝ) : Prop :=
  ∃ a b : Ω → ℤ, SP E (fun u ↦ .rat (a u)) ∧ SP E (fun u ↦ .rat (b u)) ∧
    ∀ u, x u = (b u:ℝ) * t u + a u

theorem Scalar.pull (h : Scalar E t x) (l : Lift D E π) :
    Scalar D (fun u ↦ t (π u)) (fun u ↦ x (π u)) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  exact ⟨a ∘ π,b ∘ π,ha.pull l,hb.pull l,fun u ↦ hc (π u)⟩

theorem Scalar.sub (h : Scalar E t x) (k : Scalar E t y) : Scalar E t (fun u ↦ x u - y u) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  obtain ⟨c,d,hd,he,hf⟩ := k
  refine ⟨a-c,b-d,(ha.subQ hd).congr (by simp),(hb.subQ he).congr (by simp),fun u ↦ ?_⟩
  simp [hc,hf]; ring

theorem Scalar.scale (h : Scalar E t x) {z : Ω → ℕ} (ha : SP E (fun u ↦ .rat (z u))) :
    Scalar E t (fun u ↦ (z u:ℝ) * x u) := by
  obtain ⟨b,c,hb,hc,hd⟩ := h
  refine ⟨fun u ↦ z u * b u,fun u ↦ z u * c u,(ha.mulQ hb).congr (by simp),
    (ha.mulQ hc).congr (by simp),fun u ↦ ?_⟩
  simp [hd]; ring

theorem Scalar.absolute (h : Scalar E t x) (hz : SP E (fun u ↦ .bit (decide (x u ≤ 0)))) :
    Scalar E t (fun u ↦ |x u|) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  refine ⟨fun u ↦ if x u ≤ 0 then -a u else a u,fun u ↦ if x u ≤ 0 then -b u else b u,
    (hz.iteQ ha.negQ ha).congr (fun u ↦ by by_cases h : x u ≤ 0 <;> simp [h]),
    (hz.iteQ hb.negQ hb).congr (fun u ↦ by by_cases h : x u ≤ 0 <;> simp [h]),fun u ↦ ?_⟩
  dsimp only
  split
  · rename_i hi
    rw [abs_of_nonpos hi,hc,Int.cast_neg,Int.cast_neg]
    ring
  rename_i hi
  rw [abs_of_nonneg (le_of_not_ge hi),hc]

theorem Scalar.nonpos (h : Scalar E t x) :
    AP E t (fun u ↦ .bit (decide (x u ≤ 0))) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  let v : ∀ _ : Ω, Vec ℤ 2 := fun u i ↦ if i.val = 0 then b u else a u
  have hv : SP E (fun u ↦ .integerVector (v u)) := by
    refine ((Run.one E).add (Run.one E)).vector fun D l hi ↦ ?_
    exact ((hi.eq (Run.zero D)).iteQ (hb.pull l) (ha.pull l)).congr fun i ↦ by
      by_cases h : i.2.val = 0 <;> simp only [v,h,ite_true,ite_false]
  exact (AP.compare (t := t) (whole_prog hv)).congr fun u ↦ by simp [hc,v,intVec]

theorem Scalar.le (h : Scalar E t x) (k : Scalar E t y) :
    AP E t (fun u ↦ .bit (decide (x u ≤ y u))) :=
  ((h.sub k).nonpos).congr fun _ ↦ by simp

theorem two (E : Env Ω) : SP E (fun _ ↦ .rat 2) :=
  ((Run.oneQ E).addQ (Run.oneQ E)).congr fun _ ↦ by norm_num

theorem digit_size (x R : ℝ) (k : ℕ) :
    (Value.rat (bisect x R k)).width ≤ k + 2 := by
  have h := Nat.size_le.mpr (bisect_bound x R k)
  simp only [Value.width,RationalTape.ratSize,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
  have : (1 : ℕ).size = 1 := by decide
  omega

theorem bisection (hx : Scalar E t x) (hR : Scalar E t y)
    (hk : SP E (fun u ↦ .idx (k u))) :
    AP E t (fun u ↦ .rat (bisect (x u) (y u) (k u))) := by
  have width := hk.idx_time.add (.const 2)
  refine AP.fold (s := fun u j ↦ .rat (bisect (x u) (y u) j)) hk
    ((Run.zeroQ E).congr fun _ ↦ by simp [bisect]) ⟨.const 1,?_⟩
    ⟨.const 1,(width.mono fun _ ↦ digit_size ..).of_time⟩ ?_
  · apply Small.of_time
    exact (width.pull Sigma.fst).mono fun i ↦
      (digit_size ..).trans (Nat.add_le_add_right i.2.isLt.le _)
  intro D l hi ha
  let z := fun i : Steps k ↦ 2 * bisect (x i.1) (y i.1) i.2.val
  have hd := (two D).mulQ ha
  have hj := hd.addQ (Run.oneQ D)
  have hp := (two D).powQ (hi.add (Run.one D))
  have h1 := (hR.pull l).scale (z := fun i ↦ z i+1) (hj.congr fun _ ↦ by simp [z])
  have h2 := (hx.pull l).scale (z := fun i ↦ 2^(i.2.val+1)) (hp.congr fun _ ↦ by simp)
  refine (h1.le h2).share fun F r hh ↦ .plain ((hh.iteQ (hj.pull r) (hd.pull r)).congr ?_)
  intro i
  simp [bisect,z,apply_ite]

theorem rounded_program (hx : Scalar E t x) (hR : Scalar E t y)
    (hk : SP E (fun u ↦ .idx (k u))) (hz : SP E (fun u ↦ .bit (decide (x u ≤ 0)))) :
    AP E t (fun u ↦ .rat (rounded (x u) (y u) (k u))) := by
  refine (bisection (hx.absolute hz) hR hk).share fun D l ha ↦ ?_
  exact .plain (((hz.pull l).iteQ ha.negQ ha).congr fun i ↦ by by_cases h : x i ≤ 0 <;> simp [rounded,h])

end

section
variable {m : ℕ}

def line (a b : Vec ℤ m) (t : ℝ) := realVec a + t • realVec b

def signsOf (r : Vec ℝ m) := univ.filter fun i ↦ r i ≤ 0

def signedSum (X : Finset (Fin m)) (a : Vec ℤ m) := ∑ i, if i ∈ X then -a i else a i

theorem magnitude_eq (a b : Vec ℤ m) (t : ℝ) :
    let X := signsOf (line a b t)
    magnitude (line a b t) = (signedSum X b : ℝ) * t + signedSum X a := by
  simp only [magnitude,signedSum,Int.cast_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : line a b t i ≤ 0
  · rw [abs_of_nonpos hi]
    simp [signsOf,hi]
    simp [line]; ring
  rw [abs_of_nonneg (le_of_not_ge hi)]
  simp [signsOf,hi]
  simp [line]; ring

variable {a b : ∀ u, Vec ℤ (n u)} {X : ∀ u, Finset (Fin (n u))} {i : ∀ u, Fin (n u)}
  {k : Ω → ℕ}

theorem entry (ha : SP E (fun u ↦ .integerVector (a u))) (hb : SP E (fun u ↦ .integerVector (b u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    Scalar E t (fun u ↦ line (a u) (b u) (t u) (i u)) :=
  ⟨_,_,ha.entry hi,hb.entry hi,fun _ ↦ by simp [line]; ring⟩

theorem signed_program (hX : SP E (fun u ↦ .mask (X u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) : SP E (fun u ↦ .rat (signedSum (X u) (a u))) := by
  simp only [signedSum,Int.cast_sum]
  refine hX.len.sumQ fun D l hi ↦ ?_
  have h := (ha.pull l).entry (j := fun i ↦ i.2) hi
  exact (((hX.pull l).mem hi).iteQ h.negQ h).congr fun i ↦ by by_cases h : i.2 ∈ X i.1 <;> simp [h]

theorem weights_program (ha : SP E (fun u ↦ .integerVector (a u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hk : SP E (fun u ↦ .idx (k u))) :
    AP E t (fun u ↦ .integerVector (weights (line (a u) (b u) (t u)) (k u))) := by
  let r := fun u ↦ line (a u) (b u) (t u)
  have hz : AP E t (fun u ↦ .mask (signsOf (r u))) := by
    refine AP.vec ha.len fun D l hi ↦ ?_
    have h := entry (i := fun i ↦ i.2) (t := fun i ↦ t i.1) (ha.pull l) (hb.pull l) hi
    exact h.nonpos.congr fun _ ↦ by simp [signsOf,r]
  refine hz.share fun D l hs ↦ ?_
  have mag : Scalar D t (fun u ↦ magnitude (r u)) :=
    ⟨_,_,signed_program hs (ha.pull l),signed_program hs (hb.pull l),fun _ ↦ magnitude_eq ..⟩
  refine AP.vec (ha.len.pull l) fun F f hi ↦ ?_
  exact rounded_program (entry (i := fun i ↦ i.2) (ha.pull (f.trans l)) (hb.pull (f.trans l)) hi)
    (mag.pull f) (hk.pull (f.trans l)) (((hs.pull f).mem hi).iff fun _ ↦ by simp [signsOf,r])

end

-- Ordinary rational optimization is used only on data fixed by the preceding tests.
def engine : LPSolver :=
  Classical.choose (α := LPSolver) (lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization)

theorem certified : LPCorrect engine ∧ LPProgram.{0} engine :=
  Classical.choose_spec (lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization)

section
variable {p m n : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}

def good (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℤ n) :=
  (poly A (realVec b)).Nonempty ∧
    ∀ d, realMat A *ᵥ d ≤ 0 → realVec c ⬝ᵥ d ≤ 0

def answer (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℤ n) :=
  result engine A (whole b) (whole c)

def solves (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℤ n) (z : Fractions n × Fractions p) :=
  answer A b c = package true true (.pair (.fractions z.1) (.fractions z.2)) ∧
  toReal z.1.val ∈ poly A (realVec b) ∧ 0 ≤ z.2.val ∧
  (overQ A)ᵀ *ᵥ z.2.val = intVec ℚ c ∧
  realVec c ⬝ᵥ toReal z.1.val = realVec b ⬝ᵥ toReal z.2.val

theorem has_solution (h : good A b c) : ∃ z, solves A b c z := by
  have ok := correct certified.1 A (whole b) (whole c)
  rw [whole_val,whole_val] at ok
  obtain ⟨⟨x,hx⟩,hd⟩ := h
  rw [← cast_int] at hx
  rcases ok with ⟨y,_,hy,he,hl⟩|⟨_,d,_,_,he,hc⟩|⟨X,Y,e,hX,hY,he,hc,_⟩
  · exact (LP.farkas (A := A) hy he hl hx).elim
  · have hn := hd _ (real_direction (A := A) he)
    rw [← cast_int,cast_dot,Rat.cast_nonpos] at hn
    exact (hc.not_ge hn).elim
  refine ⟨(X,Y),e,?_,hY,he,?_⟩
  · rw [← cast_int]; exact real_feasible hX
  rw [← cast_int,← cast_int,cast_dot,cast_dot,hc]

def sol (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℤ n) : Fractions n × Fractions p :=
  if h : good A b c then Classical.choose (has_solution h) else (zeros n,zeros p)

theorem sol_ok (h : good A b c) : solves A b c (sol A b c) := by
  rw [sol,dite_eq_left h]; exact Classical.choose_spec (has_solution h)

theorem stack_iff {C : Mat ℤ m n} {d : Vec ℤ m} {x : Vec ℝ n} :
    x ∈ poly (stack A C) (realVec (Fin.append b d)) ↔
    x ∈ poly A (realVec b) ∧ x ∈ poly C (realVec d) := by
  simp only [poly,Set.mem_ofPred_eq,Pi.le_def,Fin.forall_fin_add,stack_left,stack_right,
    realMat,Matrix.mulVec,realVec,Matrix.map_apply,Fin.append_left,Fin.append_right]

theorem neg_iff {x : Vec ℝ n} :
    x ∈ poly (-A) (realVec (-b)) ↔ realVec b ≤ realMat A *ᵥ x := by
  have e : realMat (-A) = -realMat A := by ext; simp [realMat]
  have f : realVec (-b) = -realVec b := by ext; simp
  simp [poly,e,f,neg_mulVec]

def gram (A : Mat ℤ p n) := Aᵀ * A

-- A solution of the normal equations gives the same fitted vector for
-- every choice of free variables. This also handles dependent rows.
def normal (A : Mat ℤ p n) (v : Vec ℤ p) :=
  sol (stack (gram A) (-gram A)) (Fin.append (Aᵀ *ᵥ v) (-(Aᵀ *ᵥ v))) 0

theorem gram_real (A : Mat ℤ p n) :
    realMat (gram A) = (realMat A)ᵀ * realMat A := by
  ext; simp [realMat,gram,Matrix.mul_apply]

theorem normal_good (A : Mat ℤ p n) (v : Vec ℤ p) :
    good (stack (gram A) (-gram A)) (Fin.append (Aᵀ *ᵥ v) (-(Aᵀ *ᵥ v))) 0 := by
  let M := realMat A
  have h : LinearMap.range (Mᵀ * M).mulVecLin = LinearMap.range Mᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range ..
    change Mᵀ.rank ≤ (Mᵀ * M).rank
    rw [rank_transpose,rank_transpose_mul_self]
  have he : realVec (Aᵀ *ᵥ v) = Mᵀ *ᵥ realVec v := by ext; simp [M,mulVec,dotProduct,realMat]
  obtain ⟨x,hx⟩ := h.ge (show Mᵀ *ᵥ realVec v ∈ LinearMap.range Mᵀ.mulVecLin from ⟨_,rfl⟩)
  refine ⟨⟨x,stack_iff.mpr ?_⟩,fun _ _ ↦ by simp⟩
  rw [neg_iff,he]
  change realMat (gram A) *ᵥ x ≤ _ ∧ _ ≤ _
  rw [gram_real]
  exact ⟨le_of_eq hx,ge_of_eq hx⟩

theorem normal_eq (A : Mat ℤ p n) (v : Vec ℤ p) :
    (realMat A)ᵀ *ᵥ (realVec v - realMat A *ᵥ toReal (normal A v).1.val) = 0 := by
  have h := (sol_ok (normal_good A v)).2.1
  rw [stack_iff,neg_iff] at h
  have e : realMat (gram A) *ᵥ toReal (normal A v).1.val = realVec (Aᵀ *ᵥ v) :=
    le_antisymm h.1 h.2
  rw [gram_real] at e
  rw [mulVec_sub,mulVec_mulVec,e]
  ext; simp [mulVec,dotProduct,realMat]

def times (k : ℕ) (v : Vec ℤ n) := (k : ℤ) • v

theorem times_real (k : ℕ) (v : Vec ℤ n) :
    realVec (times k v) = (k : ℝ) • realVec v := by ext; simp [times]

theorem clear_real (v : Fractions n) : realVec (clearVec v) = (factor v : ℝ) • toReal v.val := by
  rw [← cast_int,cleared]
  ext; simp [toReal,ratVec]

theorem factor_pos (v : Fractions n) : 0 < (factor v : ℝ) := by exact_mod_cast positive v

def remVec (A : Mat ℤ p n) (v : Vec ℤ p) :=
  times (factor (normal A v).1) v - A *ᵥ clearVec (normal A v).1

theorem rem_eq (A : Mat ℤ p n) (v : Vec ℤ p) :
    realVec (remVec A v) = (factor (normal A v).1 : ℝ) •
      (realVec v - realMat A *ᵥ toReal (normal A v).1.val) := by
  have h : realVec (A *ᵥ clearVec (normal A v).1) = realMat A *ᵥ realVec (clearVec (normal A v).1) :=
    MinorBounds.realVec_mulVec ..
  rw [show realVec (remVec A v) = realVec (times (factor (normal A v).1) v) -
    realVec (A *ᵥ clearVec (normal A v).1) by ext; simp [remVec],
    h,clear_real,times_real,mulVec_smul,smul_sub]

end

section
variable {m p : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
  {b : ∀ u, Vec ℤ (p u)} {c : ∀ u, Vec ℤ (n u)}

theorem sol_prog (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hc : SP E (fun u ↦ .integerVector (c u)))
    (hg : ∀ u, good (A u) (b u) (c u)) :
    SP E (fun u ↦ .pair (.fractions (sol (A u) (b u) (c u)).1)
      (.fractions (sol (A u) (b u) (c u)).2)) := by
  have r : SP E (fun u ↦ package true true (.pair (.fractions (sol (A u) (b u) (c u)).1)
      (.fractions (sol (A u) (b u) (c u)).2))) :=
    (resultProgram certified.2 ha (whole_prog hb) (whole_prog hc)).congr fun u ↦ (sol_ok (hg u)).1
  exact r.snd

theorem transpose_prog (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) : SP E (fun u ↦ .integerMatrix (A u)ᵀ) := by
  have h : SP E (fun u ↦ .mat (overQ (A u))) := ha
  exact hn.vec fun _ l hi ↦ (h.pull l).matrixColumn hi

theorem normal_prog (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .integerVector (b u))) :
    SP E (fun u ↦ .fractions (normal (A u) (b u)).1) := by
  have h : SP E (fun u ↦ .mat (overQ (A u))) := ha
  have g : SP E (fun u ↦ .integerMatrix (gram (A u))) :=
    (h.gramMatrix hn).congr fun u ↦ congrArg Value.mat (castMM (A u)ᵀ (A u)).symm
  have v := (transpose_prog ha hn).matrixVecZ hb
  exact (sol_prog (stackProgram g (minus g)) (appendProgram v (negProgram v))
    (zeroProgram hn) (fun _ ↦ normal_good ..)).fst

theorem times_prog {k : Ω → ℕ} (hk : SP E (fun u ↦ .rat (k u)))
    (hv : SP E (fun u ↦ .integerVector (c u))) :
    SP E (fun u ↦ .integerVector (times (k u) (c u))) := by
  refine hv.len.vector fun D l hi ↦ ?_
  exact ((hk.pull l).mulQ ((hv.pull l).entry hi)).congr fun _ ↦ by simp [times]

theorem rem_prog (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .integerVector (b u))) :
    SP E (fun u ↦ .integerVector (remVec (A u) (b u))) := by
  have h := normal_prog ha hn hb
  have v := times_prog (factors h) hb
  have w := ha.matrixVecZ (clearProgram h)
  refine hb.len.vector fun D l hi ↦ ?_
  exact (((v.pull l).entry hi).subQ ((w.pull l).entry hi)).congr fun _ ↦ by simp [remVec]

end

section
variable {p n B : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Vec ℤ n}
  {x z r : Vec ℝ n} {y : Vec ℚ p}

def short (A : Mat ℤ p n) (B : ℕ) := ∀ i j, (A i j).natAbs ≤ 2^B

theorem short_of (h : ∀ i j, (A i j).natAbs.size ≤ B) : short A B :=
  fun i j ↦ (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (h i j))

def exponent (n B : ℕ) := (n+1+B)*n

def threshold (n B : ℕ) : ℕ := n * 2^exponent n B

def digits (p n B : ℕ) := 2*n + (p + exponent n B + B + n + 1)

theorem sufficient (p n B : ℕ) :
    n^2 * (p * threshold n B * 2^B + 1) < 2 ^ digits p n B := by
  have h : p * threshold n B * 2^B ≤ 2 ^ (p + exponent n B + B + n) := by
    simp only [threshold,pow_add]
    calc
      _ ≤ 2^p * (2^n * 2^exponent n B) * 2^B :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul Nat.lt_two_pow_self.le
          (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))
      _ = _ := by ring
  have hp : 0 < 2 ^ (p + exponent n B + B + n) := by positivity
  rw [digits,pow_add,mul_comm 2,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide))
    (by rw [pow_succ]; omega) (by omega)

theorem dual_real (he : (overQ A)ᵀ *ᵥ y = intVec ℚ w) :
    (realMat A)ᵀ *ᵥ toReal y = realVec w :=
  (cast_mul Aᵀ y).trans ((congrArg toReal he).trans (cast_int w))

theorem dual_dot (he : (overQ A)ᵀ *ᵥ y = intVec ℚ w) (d : Vec ℝ n) :
    realVec w ⬝ᵥ d = toReal y ⬝ᵥ (realMat A *ᵥ d) := by
  rw [← dual_real he,mulVec_transpose,← dotProduct_mulVec]

theorem tight_at (hx : x ∈ poly A (realVec b)) (hy : 0 ≤ y)
    (he : (overQ A)ᵀ *ᵥ y = intVec ℚ w)
    (hv : realVec w ⬝ᵥ x = realVec b ⬝ᵥ toReal y) (i) (hi : 0 < toReal y i) :
    (realMat A *ᵥ x) i = realVec b i := by
  by_contra hn
  rw [dual_dot he,dotProduct_comm] at hv
  exact hv.not_lt (sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hx j)
    (Rat.cast_nonneg.mpr (hy j))) ⟨i,mem_univ _,mul_lt_mul_of_pos_right ((hx i).lt_of_ne hn) hi⟩)

theorem large (ha : short A B) (he : (overQ A)ᵀ *ᵥ y = intVec ℚ w)
    (hr : r ≠ 0) (hw : Accurate r (digits p n B) w) :
    ∃ i, (realMat A *ᵥ r) i ≠ 0 ∧ (threshold n B : ℚ) < y i ∨
      (realMat A *ᵥ r) i ≠ 0 ∧ y i < -(threshold n B : ℚ) := by
  by_contra hn
  have hd : realVec w ⬝ᵥ r ≤ (p : ℝ) * threshold n B * 2^B * magnitude r := by
    rw [dual_dot he]
    have h (i) : toReal y i * (realMat A *ᵥ r) i ≤
        (threshold n B : ℝ) * (2^B * magnitude r) := by
      by_cases hi : (realMat A *ᵥ r) i = 0
      · rw [hi,mul_zero]
        have := mag_pos hr
        positivity
      have hi' : |y i| ≤ (threshold n B : ℚ) := by
        apply abs_le.mpr
        exact ⟨le_of_not_gt fun e ↦ hn ⟨i,.inr ⟨hi,e⟩⟩,le_of_not_gt fun e ↦ hn ⟨i,.inl ⟨hi,e⟩⟩⟩
      apply (le_abs_self _).trans
      rw [abs_mul]
      refine mul_le_mul (by change |(y i : ℝ)| ≤ _; exact_mod_cast hi') ?_ (abs_nonneg _) (by positivity)
      rw [magnitude,mul_sum,mulVec,dotProduct]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      change |(A i j : ℝ)| ≤ _
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast ha i j
    apply (sum_le_sum (s := univ) (fun i _ ↦ h i)).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hp := mag_pos hr
  have hq := (abs_le.mp (hw.approx r)).1
  have hx : 0 < r ⬝ᵥ r := lt_of_le_of_ne
    (sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hr))
  have hs : (n:ℝ)^2 * ((p:ℝ) * threshold n B * 2^B + 1) < (2:ℝ)^(digits p n B) := by
    exact_mod_cast sufficient p n B
  have hu : (2:ℝ)^(digits p n B) * (r ⬝ᵥ r) ≤
      ((p:ℝ) * threshold n B * 2^B + 1) * magnitude r ^ 2 := by
    linarith only [hq,mul_le_mul_of_nonneg_left hd hp.le]
  have hh := hu.trans (mul_le_mul_of_nonneg_left (square r) (by positivity))
  rw [← mul_assoc,mul_comm ((_ : ℝ)+1)] at hh
  exact (mul_lt_mul_of_pos_right hs hx).not_ge hh

open Filter Topology in
theorem nonincreasing {rhs : Vec ℝ p} (hx : x ∈ poly A rhs)
    (hmax : ∀ z ∈ poly A rhs, r ⬝ᵥ z ≤ r ⬝ᵥ x) (v : Vec ℝ n)
    (hv : ∀ i, (realMat A *ᵥ x) i = rhs i → (realMat A *ᵥ v) i ≤ 0) :
    r ⬝ᵥ v ≤ 0 := by
  have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, (realMat A *ᵥ (x + s • v)) i ≤ rhs i := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : (realMat A *ᵥ x) i = rhs i
    · filter_upwards [pos] with s hs
      rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.le (hv i hi))
    have hlt := lt_of_le_of_ne (hx i) hi
    have hc : Continuous (fun s : ℝ ↦ (realMat A *ᵥ x) i + s * (realMat A *ᵥ v) i) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hh := hc.continuousAt.eventually_lt
      (continuousAt_const (y := rhs i)) (x₀ := (0 : ℝ)) (by simpa using hlt)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
    simpa only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hs.le
  obtain ⟨s,hs,hfeas⟩ := (pos.and h).exists
  have hd := hmax _ hfeas
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,add_le_iff_nonpos_right] at hd
  exact nonpos_of_mul_nonpos_right hd hs

def graph (A : Mat ℤ p n) := stack A (1 : Mat ℤ n n)

theorem graph_left (A : Mat ℤ p n) (v : Vec ℝ n) (i : Fin p) :
    (realMat (graph A) *ᵥ v) (i.castAdd n) = (realMat A *ᵥ v) i := by
  simp [graph,realMat,mulVec]

theorem graph_right (A : Mat ℤ p n) (v : Vec ℝ n) (i : Fin n) :
    (realMat (graph A) *ᵥ v) (i.natAdd p) = v i := by
  simp [graph,realMat,mulVec,dotProduct,Matrix.one_apply,ite_mul]

theorem graph_bound (ha : short A B) {g : Vec ℤ (p+n)} (hg : Circuit (columns (graph A)) g)
    (v : Vec ℝ n) (hv : realMat (graph A) *ᵥ v = intVec ℝ g) :
    magnitude v ≤ (threshold n B : ℝ) := by
  have full : MinorBounds.Full (graph A) := by
    apply MinorBounds.full_iff.mpr
    refine ⟨Fin.natAdd p,?_⟩
    have e : (graph A).submatrix (Fin.natAdd p) id = 1 := by ext; simp [graph]
    simp [MinorBounds.orderedDet,e]
  have hm : μ (columns (graph A)) ≤ 2^exponent n B := by
    rw [full.mu_eq]
    apply (Nat.div_le_self ..).trans
    refine Finset.sup_le fun f _ ↦ ?_
    have h := LP.det_power_bound (M := 2^B) ((graph A).submatrix f id) (by
      intro i j
      simp only [submatrix_apply,id_eq]
      generalize f i = l
      cases l using Fin.addCases with
      | left i => simpa [graph] using ha i j
      | right i => simp [graph,Matrix.one_apply]; split <;> simp [Nat.one_le_two_pow])
    rw [exponent,pow_mul,pow_add]
    exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)
  have hb := (circuitEntries.1 _ _ ⟨_,graph A,rfl⟩).2 g hg
  have hh (j) : |v j| ≤ ((2^exponent n B : ℕ) : ℝ) := by
    rw [← graph_right A v j,hv]
    change |(g _ : ℝ)| ≤ _
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (hb _).trans hm
  apply (sum_le_sum (s := univ) (fun j _ ↦ hh j)).trans
  simp [threshold]

end

section
variable {p n B : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Vec ℤ n}
  {x z r : Vec ℝ n} {y : Vec ℚ p}

-- Apply conformal decomposition to all readings and the coordinates together.
theorem forced (ha : short A B) (hx : x ∈ poly A (realVec b))
    (hy : 0 ≤ y) (he : (overQ A)ᵀ *ᵥ y = intVec ℚ w)
    (hv : realVec w ⬝ᵥ x = realVec b ⬝ᵥ toReal y)
    (hz : z ∈ poly A (realVec b)) (hm : ∀ u ∈ poly A (realVec b), r ⬝ᵥ u ≤ r ⬝ᵥ z)
    (hr : r ≠ 0) (hw : Accurate r (digits p n B) w)
    (i) (hi : (threshold n B : ℚ) < y i) : (realMat A *ᵥ z) i = realVec b i := by
  have nn : 0 ≤ toReal y := by rw [← real_zero,cast_le]; exact hy
  have gt : (threshold n B : ℝ) < toReal y i := by change _ < (y i : ℝ); exact_mod_cast hi
  have eq := tight_at hx hy he hv i ((Nat.cast_nonneg _).trans_lt gt)
  by_contra hn
  let d := realMat (graph A) *ᵥ (z-x)
  have dn : d (i.castAdd n) ≠ 0 := by
    unfold d
    rw [graph_left,mulVec_sub,Pi.sub_apply,eq]
    exact sub_ne_zero.mpr hn
  obtain ⟨k,_,f,a,⟨hf,hs⟩,_⟩ := (conformalDecomposition _ _ ⟨_,graph A,rfl⟩).1 d ⟨_,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, f j (i.castAdd n) ≠ 0 := by
    by_contra! h
    exact dn (by rw [hs]; simp [Finset.sum_apply,intVec,h])
  obtain ⟨g,hg⟩ := (hf j).1.2.1
  change realMat (graph A) *ᵥ g = intVec ℝ (f j) at hg
  have sign (l : Fin p) : ((realMat A *ᵥ z) l - (realMat A *ᵥ x) l = 0 →
        (realMat A *ᵥ g) l = 0) ∧
      0 ≤ ((realMat A *ᵥ z) l - (realMat A *ᵥ x) l) * (realMat A *ᵥ g) l := by
    have h := (hf j).2 (l.castAdd n)
    simp only [d,graph_left,mulVec_sub,Pi.sub_apply] at h
    rw [← graph_left A g l,hg]
    simpa only [intVec,Int.cast_eq_zero] using h
  have pos : 0 ≤ r ⬝ᵥ g := by
    have h := nonincreasing hz hm (-g) (by
      intro l hl
      rw [mulVec_neg,Pi.neg_apply,neg_nonpos]
      rcases (sub_nonneg.mpr ((hx l).trans_eq hl.symm)).eq_or_lt with h|h
      · exact ((sign l).1 h.symm).ge
      exact nonneg_of_mul_nonneg_right (sign l).2 h)
    rwa [dotProduct_neg,neg_nonpos] at h
  have upper (l) (hl : 0 < toReal y l) : (realMat A *ᵥ g) l ≤ 0 := by
    have h := tight_at hx hy he hv l hl
    rcases (sub_nonpos.mpr ((hz l).trans_eq h.symm)).eq_or_lt with h|h
    · exact ((sign l).1 h).le
    exact nonpos_of_mul_nonneg_right (sign l).2 h
  have hu : (realMat A *ᵥ g) i ≤ -1 := by
    have h := upper i ((Nat.cast_nonneg _).trans_lt gt)
    rw [← graph_left A g i,hg] at h ⊢
    change (f j _ : ℝ) ≤ 0 at h
    have hl : f j (i.castAdd n) ≤ 0 := by exact_mod_cast h
    change (f j _ : ℝ) ≤ _
    exact_mod_cast (show f j (i.castAdd n) ≤ -1 by omega)
  have hcost : realVec w ⬝ᵥ g ≤ -toReal y i := by
    rw [dual_dot he,dotProduct,← add_sum_erase univ _ (mem_univ i)]
    apply add_le_of_le_of_nonpos
    · simpa using mul_le_mul_of_nonneg_left hu (nn i)
    refine sum_nonpos fun l _ ↦ ?_
    rcases (nn l).eq_or_lt with h|h
    · rw [← h,Pi.zero_apply,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (nn l) (upper l h)
  have hp := mag_pos hr
  have err := (abs_le.mp (hw.approx g)).1
  have low := mul_le_mul_of_nonneg_left (graph_bound ha (hf j).1 g hg) hp.le
  have hneg := mul_lt_mul_of_pos_left (hcost.trans_lt (neg_lt_neg gt)) hp
  have hpos := mul_nonneg (show 0 ≤ (2:ℝ)^(digits p n B) by positivity) pos
  linarith only [low,err,hneg,hpos]

def restrictRows (A : Mat ℤ p n) (S : Finset (Fin p)) : Mat ℤ p n :=
  Matrix.of fun i ↦ if i ∈ S then A i else 0

def restrictVec (b : Vec ℤ p) (S : Finset (Fin p)) : Vec ℤ p :=
  fun i ↦ if i ∈ S then b i else 0

def rows (A : Mat ℤ p n) (S : Finset (Fin p)) := stack A (-restrictRows A S)
def rhs (b : Vec ℤ p) (S : Finset (Fin p)) := Fin.append b (-restrictVec b S)

theorem restricted (A : Mat ℤ p n) (S : Finset (Fin p)) (x : Vec ℝ n) (i : Fin p) :
    (realMat (restrictRows A S) *ᵥ x) i = if i ∈ S then (realMat A *ᵥ x) i else 0 := by
  by_cases h : i ∈ S <;> simp [mulVec,realMat,restrictRows,h]

theorem on_face {S : Finset (Fin p)} :
    x ∈ poly (rows A S) (realVec (rhs b S)) ↔
      x ∈ poly A (realVec b) ∧ ∀ i ∈ S, (realMat A *ᵥ x) i = realVec b i := by
  rw [rows,rhs,stack_iff,neg_iff]
  apply and_congr_right
  intro hx
  constructor
  · intro h i hi
    exact le_antisymm (hx i) (by simpa [restricted,restrictVec,hi] using h i)
  intro h i
  by_cases hi : i ∈ S <;> simp [restricted,restrictVec,hi,h]

theorem short_rows (ha : short A B) (S : Finset (Fin p)) : short (rows A S) B := by
  intro i j
  cases i using Fin.addCases with
  | left i => simpa [rows] using ha i j
  | right i =>
    rw [rows,stack_right,Matrix.neg_apply,Int.natAbs_neg]
    by_cases h : i ∈ S <;> simp [restrictRows,h,ha i j]

def residualLine (M : Mat ℤ n p) (a b : Vec ℤ n) (t : ℝ) :=
  line (times (factor (normal M b).1) (remVec M a))
    (times (factor (normal M a).1) (remVec M b)) t

theorem residual_eq (M : Mat ℤ n p) (a b : Vec ℤ n) (t : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∃ u, residualLine M a b t = k • (line a b t - realMat M *ᵥ u) ∧
      (realMat M)ᵀ *ᵥ residualLine M a b t = 0 := by
  refine ⟨(factor (normal M a).1 : ℝ) * factor (normal M b).1,
    mul_pos (factor_pos _) (factor_pos _),
    toReal (normal M a).1.val + t • toReal (normal M b).1.val,?_,?_⟩
  · ext
    simp only [residualLine,line,times_real,rem_eq,mulVec_add,mulVec_smul,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [residualLine,line,times_real,rem_eq,mulVec_add,mulVec_smul,normal_eq,smul_zero,add_zero]

end

section
variable {p n B : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {a c : Vec ℤ n}
  {t : ℝ} {x z : Vec ℝ n} {S : Finset (Fin p)}

def projected (A : Mat ℤ p n) (a c : Vec ℤ n) (t : ℝ) (S : Finset (Fin p)) :=
  residualLine (restrictRows A S)ᵀ a c t

def price (A : Mat ℤ p n) (B : ℕ) (a c : Vec ℤ n) (t : ℝ) (S : Finset (Fin p)) :=
  weights (projected A a c t S) (digits (p+p) n B)

-- Keep all rows with sufficiently large multipliers. The progress measure
-- is the number of retained rows, which allows p + 1 iterations.
def move (A : Mat ℤ p n) (B : ℕ) (b : Vec ℤ p) (S : Finset (Fin p)) (w : Vec ℤ n) :=
  S ∪ univ.filter fun i : Fin p ↦
    (threshold n B : ℚ) < (sol (rows A S) (rhs b S) w).2.val (i.castAdd p)

def advance (A : Mat ℤ p n) (B : ℕ) (b : Vec ℤ p) (a c : Vec ℤ n) (t : ℝ) (S : Finset (Fin p)) :=
  if magnitude (projected A a c t S) ≤ 0 then S else move A B b S (price A B a c t S)

def state (A : Mat ℤ p n) (B : ℕ) (b : Vec ℤ p) (a c : Vec ℤ n) (t : ℝ) :
    ℕ → Finset (Fin p)
  | 0 => ∅
  | k+1 => advance A B b a c t (state A B b a c t k)

def opt (A : Mat ℤ p n) (b : Vec ℤ p) (a c : Vec ℤ n) (t : ℝ) (z : Vec ℝ n) :=
  z ∈ poly A (realVec b) ∧ ∀ x ∈ poly A (realVec b), line a c t ⬝ᵥ x ≤ line a c t ⬝ᵥ z

theorem projected_le (hx : x ∈ poly (rows A S) (realVec (rhs b S)))
    (hz : z ∈ poly (rows A S) (realVec (rhs b S))) :
    projected A a c t S ⬝ᵥ x ≤ projected A a c t S ⬝ᵥ z ↔ line a c t ⬝ᵥ x ≤ line a c t ⬝ᵥ z := by
  obtain ⟨k,hk,u,e,_⟩ := residual_eq (restrictRows A S)ᵀ a c t
  have eq : realMat (restrictRows A S) *ᵥ x = realMat (restrictRows A S) *ᵥ z := by
    ext i
    rw [restricted,restricted]
    split
    · rename_i hi
      rw [(on_face.mp hx).2 i hi,(on_face.mp hz).2 i hi]
    rfl
  have dot (d : Vec ℝ n) : (realMat (restrictRows A S)ᵀ *ᵥ u) ⬝ᵥ d =
      u ⬝ᵥ (realMat (restrictRows A S) *ᵥ d) := by
    rw [show realMat (restrictRows A S)ᵀ = (realMat (restrictRows A S))ᵀ from rfl,
      mulVec_transpose,← dotProduct_mulVec]
  simp only [projected,e,smul_dotProduct,smul_eq_mul,mul_le_mul_iff_right₀ hk,
    sub_dotProduct,dot,eq,sub_le_sub_iff_right]

theorem bounded_good (hb : Bornology.IsBounded (poly A (realVec b)))
    (hz : z ∈ poly (rows A S) (realVec (rhs b S))) (w : Vec ℤ n) :
    good (rows A S) (rhs b S) w := by
  refine ⟨⟨_,hz⟩,fun d hd ↦ ?_⟩
  by_contra! h
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hb
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr (by intro e; simp [e] at h)
  obtain ⟨k,hk⟩ := exists_nat_gt (C / ‖d‖)
  have f : z + (k:ℝ) • d ∈ poly (rows A S) (realVec (rhs b S)) := by
    change realMat _ *ᵥ _ ≤ _
    rw [mulVec_add,mulVec_smul]
    exact (add_le_of_nonpos_right (smul_nonpos_of_nonneg_of_nonpos (by positivity) hd)).trans hz
  have hdist := hC (on_face.mp f).1 (on_face.mp hz).1
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_natCast] at hdist
  exact (not_lt.mpr hdist) ((div_lt_iff₀ hd').mp hk)

theorem step (ha : short A B) (hb : Bornology.IsBounded (poly A (realVec b)))
    (ho : opt A b a c t z) (hz : z ∈ poly (rows A S) (realVec (rhs b S)))
    (hr : projected A a c t S ≠ 0) :
    let T := advance A B b a c t S
    z ∈ poly (rows A T) (realVec (rhs b T)) ∧ S.card < T.card := by
  let r := projected A a c t S
  let w := price A B a c t S
  let y := (sol (rows A S) (rhs b S) w).2.val
  have hw : Accurate r (digits (p+p) n B) w := accurate _ _
  have hs := short_rows ha S
  obtain ⟨_,hx,hy,he,hv⟩ := sol_ok (bounded_good hb hz w)
  have hm (u) (hu : u ∈ poly (rows A S) (realVec (rhs b S))) : r ⬝ᵥ u ≤ r ⬝ᵥ z :=
    (projected_le hu hz).mpr (ho.2 u (on_face.mp hu).1)
  have eq := forced hs hx hy he hv hz hm hr hw
  simp only [advance,ite_eq_right (not_le.mpr (mag_pos hr))]
  constructor
  · refine on_face.mpr ⟨ho.1,fun i hi ↦ ?_⟩
    rcases mem_union.mp hi with h|h
    · exact (on_face.mp hz).2 i h
    have e := eq (i.castAdd p) (mem_filter.mp h).2
    simpa only [mulVec,rows,rhs,realMat,Matrix.map_apply,stack_left,
      realVec_apply,Fin.append_left] using e
  apply card_lt_card
  refine ⟨subset_union_left,fun h ↦ ?_⟩
  have null : realMat (restrictRows A S) *ᵥ r = 0 := by
    obtain ⟨_,_,_,_,hu⟩ := residual_eq (restrictRows A S)ᵀ a c t
    exact hu
  obtain ⟨i,hi⟩ := large hs he hr hw
  have hh : (realMat (rows A S) *ᵥ r) i ≠ 0 ∧ (threshold n B : ℚ) < y i := by
    rcases hi with h|h
    · exact h
    exact (h.2.not_ge ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (hy i))).elim
  apply hh.1
  cases i using Fin.addCases with
  | left i =>
    have hi : i ∈ S := h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh.2⟩))
    have e := congrFun null i
    rw [restricted,ite_eq_left hi] at e
    simpa only [rows,realMat,mulVec,Matrix.map_apply,stack_left,Pi.zero_apply] using e
  | right i =>
    have e := congrFun null i
    simp only [rows,realMat,mulVec,Matrix.map_apply,stack_right,Matrix.neg_apply,
      Int.coe_castRingHom,Int.cast_neg,dotProduct,neg_mul,sum_neg_distrib]
    exact neg_eq_zero.mpr e

theorem idle (h : projected A a c t S = 0) (B : ℕ) (b : Vec ℤ p) :
    advance A B b a c t S = S := by simp [advance,h,magnitude]

theorem invariant (ha : short A B) (hb : Bornology.IsBounded (poly A (realVec b)))
    (ho : opt A b a c t z) (k : ℕ) :
    let S := state A B b a c t k
    z ∈ poly (rows A S) (realVec (rhs b S)) ∧
      (projected A a c t S ≠ 0 → k ≤ S.card) := by
  induction k with
  | zero => exact ⟨on_face.mpr ⟨ho.1,by simp [state]⟩,fun _ ↦ Nat.zero_le _⟩
  | succ k ih =>
    by_cases hr : projected A a c t (state A B b a c t k) = 0
    · rw [state,idle hr]
      exact ⟨ih.1,fun h ↦ (h hr).elim⟩
    have e := step ha hb ho ih.1 hr
    exact ⟨e.1,fun _ ↦ Nat.succ_le_of_lt ((ih.2 hr).trans_lt e.2)⟩

def output (A : Mat ℤ p n) (B : ℕ) (b : Vec ℤ p) (a c : Vec ℤ n) (t : ℝ) :=
  let S := state A B b a c t (p+1)
  (sol (rows A S) (rhs b S) 0).1

theorem output_ok (ha : short A B) (hb : Bornology.IsBounded (poly A (realVec b)))
    (ho : opt A b a c t z) : opt A b a c t (toReal (output A B b a c t).val) := by
  let S := state A B b a c t (p+1)
  obtain ⟨hz,hcard⟩ := invariant ha hb ho (p+1)
  have e : projected A a c t S = 0 := by
    by_contra h
    exact (Nat.not_succ_le_self p) ((hcard h).trans (by simpa using S.card_le_univ))
  have hx := (sol_ok (bounded_good hb hz 0)).2.1
  exact ⟨(on_face.mp hx).1,fun y hy ↦ (ho.2 y hy).trans ((projected_le hz hx).mp
    (by rw [e,zero_dotProduct,zero_dotProduct]))⟩

theorem has_opt (hb : Bornology.IsBounded (poly A (realVec b)))
    (h : (poly A (realVec b)).Nonempty) (a c : Vec ℤ n) (t : ℝ) :
    ∃ z, opt A b a c t z := by
  have hc : Continuous (realMat A).mulVec :=
    continuous_pi fun _ ↦ continuous_const.dotProduct continuous_id
  exact ((Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le hc continuous_const,hb⟩).exists_isMaxOn h
    (f := fun z ↦ line a c t ⬝ᵥ z) (continuous_const.dotProduct continuous_id).continuousOn)

end

section
variable {p B : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)} {b : ∀ u, Vec ℤ (p u)}
  {a c w : ∀ u, Vec ℤ (n u)} {S : ∀ u, Finset (Fin (p u))}

theorem restrict_prog (hA : SP E (fun u ↦ .integerMatrix (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .integerMatrix (restrictRows (A u) (S u))) := by
  refine hA.len.vec fun D l hi ↦ ?_
  exact (((hs.pull l).mem hi).ite ((hA.pull l).get hi) ((zeroProgram hn).pull l)).congr
    fun i ↦ by
      change _ = Value.integerVector (if i.2 ∈ S i.1 then A i.1 i.2 else 0)
      split <;> rfl

theorem restrict_vec_prog (hb : SP E (fun u ↦ .integerVector (b u)))
    (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .integerVector (restrictVec (b u) (S u))) := by
  refine hb.len.vector fun D l hi ↦ ?_
  exact (((hs.pull l).mem hi).iteQ ((hb.pull l).entry hi) (.zeroQ D)).congr
    fun i ↦ by by_cases h : i.2 ∈ S i.1 <;> simp [restrictVec,h]

theorem move_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hs : SP E (fun u ↦ .mask (S u)))
    (hw : SP E (fun u ↦ .integerVector (w u)))
    (hg : ∀ u, good (rows (A u) (S u)) (rhs (b u) (S u)) (w u)) :
    SP E (fun u ↦ .mask (move (A u) (B u) (b u) (S u) (w u))) := by
  have hn := hw.len
  have hp := ((hn.add (.one E)).add hB).mul hn
  have hd := (hn.castQ.mulQ ((two E).powQ hp))
  have h := sol_prog (stackProgram hA (minus (restrict_prog hA hn hs)))
    (appendProgram hb (negProgram (restrict_vec_prog hb hs))) hw hg
  have y := h.snd.fractionValues
  refine hs.union (hA.len.mask fun D l hi ↦ ?_)
  have hu := (y.pull l).entry (j := fun i ↦ i.2.castAdd (p i.1)) hi
  exact ((hd.pull l).ltQ hu).iff fun i ↦ by simp [threshold,exponent,rows,rhs]

theorem test_mag (ha : SP E (fun u ↦ .integerVector (a u))) (hc : SP E (fun u ↦ .integerVector (c u))) :
    AP E t (fun u ↦ .bit (decide (magnitude (line (a u) (c u) (t u)) ≤ 0))) := by
  have hz : AP E t (fun u ↦ .mask (signsOf (line (a u) (c u) (t u)))) := by
    refine AP.vec ha.len fun D l hi ↦ ?_
    have h := entry (i := fun i ↦ i.2) (t := fun i ↦ t i.1) (ha.pull l) (hc.pull l) hi
    exact h.nonpos.congr fun _ ↦ by simp [signsOf]
  refine hz.share fun D l hs ↦ Scalar.nonpos ?_
  exact ⟨_,_,signed_program hs (ha.pull l),signed_program hs (hc.pull l),fun _ ↦ magnitude_eq ..⟩

theorem stage_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hs : SP E (fun u ↦ .mask (S u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) (hc : SP E (fun u ↦ .integerVector (c u)))
    (hg : ∀ u, good (rows (A u) (S u)) (rhs (b u) (S u))
      (price (A u) (B u) (a u) (c u) (t u) (S u))) :
    AP E t (fun u ↦ .mask (advance (A u) (B u) (b u) (a u) (c u) (t u) (S u))) := by
  have hn := ha.len
  have hp := hA.len
  have hm := transpose_prog (restrict_prog hA hn hs) hn
  have h1 := times_prog (factors (normal_prog hm hp hc)) (rem_prog hm hp ha)
  have h2 := times_prog (factors (normal_prog hm hp ha)) (rem_prog hm hp hc)
  have exp := ((hn.add (.one E)).add hB).mul hn
  have digs := (((Run.one E).add (.one E)).mul hn).add
    (((((hp.add hp).add exp).add hB).add hn).add (.one E))
  have h : AP E t (fun u ↦ .integerVector (price (A u) (B u) (a u) (c u) (t u) (S u))) :=
    weights_program h1 h2 digs
  refine ((test_mag (t := t) h1 h2).pair h).share fun D l hh ↦ ?_
  have next := move_prog (hA.pull l) (hB.pull l) (hb.pull l) (hs.pull l) hh.snd hg
  exact .plain ((hh.fst.ite (hs.pull l) next).congr fun u ↦ by
    unfold advance price projected residualLine
    dsimp only [id]
    split <;> rfl)

theorem output_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (ha : SP E (fun u ↦ .integerVector (a u)))
    (hc : SP E (fun u ↦ .integerVector (c u))) (hshort : ∀ u, short (A u) (B u))
    (hbdd : ∀ u, Bornology.IsBounded (poly (A u) (realVec (b u))))
    (hne : ∀ u, (poly (A u) (realVec (b u))).Nonempty) :
    AP E t (fun u ↦ .fractions (output (A u) (B u) (b u) (a u) (c u) (t u))) := by
  let f := fun u ↦ state (A u) (B u) (b u) (a u) (c u) (t u)
  have hg (u) (k : ℕ) (v) : good (rows (A u) (f u k)) (rhs (b u) (f u k)) v := by
    obtain ⟨z,hz⟩ := has_opt (hbdd u) (hne u) (a u) (c u) (t u)
    exact bounded_good (hbdd u) (invariant (hshort u) (hbdd u) hz k).1 v
  have hp := hA.len.idx_time
  have run : AP E t (fun u ↦ .mask (f u (p u + 1))) := by
    refine AP.fold (s := fun u k ↦ .mask (f u k)) (hA.len.add (.one E)) hA.len.empty
      (Storage.masks hp) ?_ ?_
    · simp only [Seed.Integral.Fits,Value.mask_words,Value.mask_width]
      exact ⟨(hp.add hp).add (.const 1),.const 0⟩
    intro D l _ hs
    exact stage_prog (hA.pull l) (hB.pull l) (hb.pull l) hs (ha.pull l) (hc.pull l)
      (fun i ↦ hg i.1 i.2.val _)
  refine run.share fun D l hs ↦ .plain ?_
  exact (sol_prog (stackProgram (hA.pull l) (minus (restrict_prog (hA.pull l) (ha.len.pull l) hs)))
    (appendProgram (hb.pull l) (negProgram (restrict_vec_prog (hb.pull l) hs)))
    (zeroProgram (ha.len.pull l)) (fun u ↦ hg u _ _)).fst

end

section
variable {C : Ω → Prop} [DecidablePred C]

theorem combine {N z : Ω → ℕ} {P : Ω → ℕ → Prop}
    (h : Small (fun u : {u // C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1))
    (k : Small (fun u : {u // ¬ C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1)) :
    Small N P z := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨max d e,fun u B t ↦ ?_⟩
  by_cases hu : C u
  · exact (hd ⟨u,hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (he ⟨u,hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem Actual.plain (h : Act E x) : Actual E t x := by
  obtain ⟨q,hq⟩ := h
  refine ⟨hq.out,.ordinary q,?_⟩
  obtain ⟨a,he,ht,hb⟩ := hq
  exact ⟨a,fun u _ o ↦ ⟨_,_,he u,o⟩,fun u ↦ (noCalls (he u)).1,ht,hb⟩

theorem Actual.split (h : Actual E t (fun u ↦ .bit (decide (C u))))
    (yes : Actual (E.on C) (fun u ↦ t u.1) (fun u ↦ x u.1))
    (no : Actual (E.on fun u ↦ ¬ C u) (fun u ↦ t u.1) (fun u ↦ x u.1)) : Actual E t x := by
  obtain ⟨_,p,s,he,hc,ht,hw⟩ := h
  obtain ⟨fb,q,b,hf,bc,bt,bw⟩ := yes
  obtain ⟨fc,r,c,hg,cc,ct,cw⟩ := no
  let d := fun u ↦ if w : C u then b ⟨u,w⟩ else c ⟨u,w⟩
  have db : (fun u : {u // C u} ↦ d u.1) = b := by funext u; simp [d,u.2]
  have dc : (fun u : {u // ¬ C u} ↦ d u.1) = c := by funext u; simp [d,u.2]
  have td : Time E.N (fun u ↦ (d u).time) := by
    apply combine (C := C)
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have wd : Small E.N E.pre (fun u ↦ (d u).bits) := by
    apply combine (C := C)
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨⟨combine (C := C) fb.1 fc.1,combine (C := C) fb.2 fc.2⟩,.branch p q r,
    fun u ↦ (s u).join (d u),?_,?_,(ht.add td).add (.const 1),hw.max wd⟩
  · intro u post o
    dsimp only at o
    rw [AffineCode.run,RunSpec.branch]
    apply he u
    by_cases hu : C u
    · simp only [decide_eq_true hu]
      rw [show d u = _ from congrFun db ⟨u,hu⟩] at o
      exact hf ⟨u,hu⟩ _ o
    simp only [decide_eq_false hu]
    rw [show d u = _ from congrFun dc ⟨u,hu⟩] at o
    exact hg ⟨u,hu⟩ _ o
  intro u; simp [Cost.join,hc,d]; split <;> simp [bc,cc]

theorem Ready.on (r : Ready E) (C : Ω → Prop) : Ready (E.on C) := by
  obtain ⟨q,a,he,ht,hw⟩ := r.2.1
  have h : Act (E.on C) (E.on C).src :=
    ⟨q,fun u ↦ a u.val,fun u ↦ he u.val,ht.pull Subtype.val,hw.pull Subtype.val⟩
  exact r.extend (E.on_lift C) h h

theorem AP.split (h : AP E t (fun u ↦ .bit (decide (C u))))
    (yes : ∀ D : Env {u // C u}, Lift D E Subtype.val → AP D (fun u ↦ t u.1) (fun u ↦ x u.1))
    (no : ∀ D : Env {u // ¬ C u}, Lift D E Subtype.val → AP D (fun u ↦ t u.1) (fun u ↦ x u.1)) :
    AP E t x := fun r ↦ (h r).split (yes _ (E.on_lift C) (r.on _)) (no _ (E.on_lift _) (r.on _))

theorem ready {v : ∀ u, Fractions (n u)} (hs : ∀ u, E.oracle u = silent) (h : Act E E.src)
    (hv : Act E (fun u ↦ .fractions (v u))) (hp : ∀ u, 0 < n u) : Ready E :=
  ⟨hs,h,Act.begin hs h hv hp ((Run.one E).both (Run.oneQ E))⟩

theorem finish {N : Ω → ℕ} {src : Ω → Value} {h : Time N fun u ↦ (src u).words}
    {accept : Ω → Value → Prop} (a : Actual (make N src h) t x) (ok : ∀ u, accept u (x u)) :
    ∃ (q : AffineCode) (d e : ℕ), ∀ u, q.Runs (t u) d e (N u) (src u) (accept u) := by
  obtain ⟨_,q,c,he,hc,ht,e,hw⟩ := a
  obtain ⟨d,hd⟩ := ht.bound
  exact ⟨q,d,e,fun u ↦ he u _ ⟨hc u,hd u,hw u _ le_rfl,ok u⟩⟩

end

section
variable {m : ℕ}

def divideBy (v : Fractions m) (k : ℕ) (h : 0 < k) : Fractions m :=
  ⟨v.num,fun i ↦ v.den i * k,fun i ↦ Nat.mul_pos (v.pos i) h⟩

theorem divide_real (v : Fractions m) (k : ℕ) (h : 0 < k) :
    (k : ℝ) • toReal (divideBy v k h).val = toReal v.val := by
  ext i
  have h1 : (k : ℝ) ≠ 0 := by positivity
  simp [toReal,ratVec,Fractions.val,divideBy]
  field_simp

theorem divide_prog {v : ∀ u, Fractions (n u)} {k : Ω → ℕ} {h : ∀ u, 0 < k u}
    (hv : SP E (fun u ↦ .fractions (v u))) (hk : SP E (fun u ↦ .rat (k u))) :
    SP E (fun u ↦ .fractions (divideBy (v u) (k u) (h u))) := by
  refine hv.fst.both (hv.fst.len.vector fun _ l hi ↦ ?_)
  exact (((hv.snd.pull l).entry hi).mulQ (hk.pull l)).congr fun _ ↦ by simp [divideBy]

def realCost (c v : Fractions m) (t : ℝ) := toReal c.val + t • toReal v.val

theorem cost_eq (c v : Fractions m) (t : ℝ) :
    line (times (factor v) (clearVec c)) (times (factor c) (clearVec v)) t =
      ((factor c : ℝ) * factor v) • realCost c v t := by
  ext
  simp only [line,times_real,clear_real,realCost,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

structure Objective extends Certificates.Input where
  v : Fractions n
  t : ℝ
  small : short A B
  ne : (poly A (toReal b.val)).Nonempty
  bdd : Bornology.IsBounded (poly A (toReal b.val))

namespace Objective
variable (I : Objective)

def src := Value.pair I.toInput.src (.fractions I.v)

theorem words : Time (fun I : Objective ↦ I.size) (fun I ↦ I.src.words) := by
  have hn : Time (fun I : Objective ↦ I.size) (fun I ↦ I.n) :=
    Small.base.mono fun I ↦ by unfold Certificates.Input.size; omega
  have w := (hn.add hn).add (.const 1)
  refine (((Certificates.Input.words.pull toInput).add ((w.add w).add (.const 1))).add (.const 1)).mono ?_
  intro I; simp [src,Value.fractions,Value.integerVector,Value.words,Value.rats]

def env := make (fun I : Objective ↦ I.size) src words

theorem scaled (x : Vec ℝ I.n) : x ∈ poly I.A (toReal I.b.val) ↔
    (factor I.b : ℝ) • x ∈ poly I.A (realVec (clearVec I.b)) := by
  simp only [poly,Set.mem_ofPred_eq,mulVec_smul,clear_real,
    smul_le_smul_iff_of_pos_left (factor_pos I.b)]

theorem scaled_ne : (poly I.A (realVec (clearVec I.b))).Nonempty := by
  obtain ⟨x,hx⟩ := I.ne
  exact ⟨_,(I.scaled x).mp hx⟩

theorem scaled_bdd : Bornology.IsBounded (poly I.A (realVec (clearVec I.b))) := by
  have hc : Continuous (realMat I.A).mulVec :=
    continuous_pi fun _ ↦ continuous_const.dotProduct continuous_id
  have hp : IsCompact (poly I.A (toReal I.b.val)) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le hc continuous_const,I.bdd⟩
  apply (hp.image (show Continuous (fun x : Vec ℝ I.n ↦ (factor I.b : ℝ) • x) by fun_prop)).isBounded.subset
  intro x hx
  refine ⟨(factor I.b : ℝ)⁻¹ • x,?_,smul_inv_smul₀ (factor_pos I.b).ne' _⟩
  rw [I.scaled,smul_inv_smul₀ (factor_pos I.b).ne']
  exact hx

def raw := output I.A I.B (clearVec I.b) (times (factor I.v) (clearVec I.c))
  (times (factor I.c) (clearVec I.v)) I.t

def point := if I.n = 0 then I.v else divideBy I.raw (factor I.b) (positive I.b)

theorem point_eq : (factor I.b : ℝ) • toReal I.point.val = toReal I.raw.val := by
  unfold point
  split
  · rename_i h
    ext i; have := i.isLt; omega
  exact divide_real ..

theorem point_ok : toReal I.point.val ∈ poly I.A (toReal I.b.val) ∧
    ∀ y ∈ poly I.A (toReal I.b.val), realCost I.c I.v I.t ⬝ᵥ y ≤
      realCost I.c I.v I.t ⬝ᵥ toReal I.point.val := by
  obtain ⟨z,hz⟩ := has_opt I.scaled_bdd I.scaled_ne (times (factor I.v) (clearVec I.c))
    (times (factor I.c) (clearVec I.v)) I.t
  have h := output_ok I.small I.scaled_bdd hz
  refine ⟨(I.scaled _).mpr (by rw [I.point_eq]; exact h.1),fun y hy ↦ ?_⟩
  have he := h.2 _ ((I.scaled y).mp hy)
  change _ ≤ _ ⬝ᵥ toReal I.raw.val at he
  rw [← I.point_eq,cost_eq,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul] at he
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left he
    (mul_pos (factor_pos I.c) (factor_pos I.v))) (factor_pos I.b)

theorem assembled : Actual env Objective.t (fun I ↦ .fractions I.point) := by
  have h : Act env (fun I ↦ .pair I.toInput.src (.fractions I.v)) := Act.arg env rfl
  refine (Actual.plain (t := Objective.t) h.snd.fst.len.empty).split ?_ ?_
  · let D := env.on fun I ↦ I.n = 0
    have a : Act D (fun I ↦ .pair I.val.toInput.src (.fractions I.val.v)) := Act.arg D rfl
    have e (I : {I : Objective // I.n = 0}) : I.val.point = I.val.v := ite_eq_left I.2
    simp only [e]
    exact Actual.plain a.snd
  let D := env.on fun I ↦ ¬ I.n = 0
  have a : Act D (fun I ↦ .pair I.val.toInput.src (.fractions I.val.v)) := Act.arg D rfl
  have arg : SP D (fun I ↦ .pair I.val.toInput.src (.fractions I.val.v)) := Run.arg D
  have hc := arg.fst.snd.snd.snd
  have hv := arg.snd
  have hb := arg.fst.snd.snd.fst
  have r : AP D (fun I ↦ I.val.t) (fun I ↦ .fractions I.val.raw) :=
    output_prog arg.fst.snd.fst arg.fst.fst (clearProgram hb)
      (times_prog (factors hv) (clearProgram hc)) (times_prog (factors hc) (clearProgram hv))
      (fun I ↦ I.val.small) (fun I ↦ I.val.scaled_bdd) (fun I ↦ I.val.scaled_ne)
  have e (I : {I : Objective // ¬ I.n = 0}) : I.val.point =
      divideBy I.val.raw (factor I.val.b) (positive I.val.b) := ite_eq_right I.2
  simp only [e]
  exact (r.share fun _ l hx ↦ .plain (divide_prog hx ((factors hb).pull l)))
    (ready (E := D) (fun _ ↦ rfl) a a.snd (fun I ↦ Nat.pos_of_ne_zero I.2))

theorem optimizer : AffineObjectiveOptimizer := by
  intro _
  obtain ⟨q,d,e,h⟩ := finish (N := fun I : Objective ↦ I.size) (src := src) (h := words)
    (accept := fun I out ↦ ∃ x : Fractions I.n, out = .fractions x ∧
      toReal x.val ∈ poly I.A (toReal I.b.val) ∧
      ∀ y ∈ poly I.A (toReal I.b.val), realCost I.c I.v I.t ⬝ᵥ y ≤ realCost I.c I.v I.t ⬝ᵥ toReal x.val)
    assembled (fun I ↦ ⟨_,rfl,I.point_ok⟩)
  exact ⟨q,d,e,fun p n B A b c v ha _ hn hb t ↦ h ⟨⟨p,n,B,A,b,c⟩,v,t,short_of ha,hn,hb⟩⟩

end Objective
end

section
variable {m n : ℕ} {A : Mat ℤ m n} {b : Vec ℝ m} {x : Vec ℝ n} {c : Vec ℤ n}

def Boxed (A : Mat ℤ m n) :=
  ∀ j, ∃ i k, A i = Pi.single j 1 ∧ A k = Pi.single j (-1)

theorem reading {i : Fin m} {j : Fin n} {a : ℤ} (hi : A i = Pi.single j a)
    (v : Vec ℝ n) : (realMat A *ᵥ v) i = (a : ℝ) * v j := by
  have hh : realMat A i = Pi.single j (a : ℝ) := by
    ext k
    change ((A i k : ℤ) : ℝ) = _
    rw [hi]
    by_cases h : k = j <;> simp [h]
  exact (congrArg (· ⬝ᵥ v) hh).trans (single_dotProduct ..)

theorem Boxed.compact (ha : Boxed A) (b : Vec ℝ m) : IsCompact (poly A b) := by
  choose i k hi hk using ha
  have hc : Continuous (realMat A).mulVec :=
    continuous_pi fun _ ↦ continuous_const.dotProduct continuous_id
  refine (isCompact_Icc (a := fun j ↦ -b (k j)) (b := fun j ↦ b (i j))).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_
  intro v hv
  constructor <;> intro j
  · have hl := hv (k j)
    rw [reading (hk j), Int.cast_neg, Int.cast_one, neg_one_mul] at hl
    exact neg_le.mp hl
  simpa [reading (hi j)] using hv (i j)

theorem Boxed.exists_max (ha : Boxed A) (hb : (poly A b).Nonempty) (c : Vec ℤ n) :
    ∃ x, LP.Maximal A b c x := by
  exact (ha.compact b).exists_isMaxOn hb
    (f := fun v ↦ realVec c ⬝ᵥ v) (continuous_const.dotProduct continuous_id).continuousOn

end

section
variable {m n : ℕ} {A : Mat ℤ m n} {b : Vec ℝ m} {x : Vec ℝ n}
  {c : Vec ℤ n} {y : Vec ℚ m} {solve : LPSolver}

structure Dual (A : Mat ℤ m n) (c : Vec ℤ n) (y : Vec ℚ m) : Prop where
  eq : (rational A)ᵀ *ᵥ y = intVec ℚ c
  nonneg : 0 ≤ y

def Tight (A : Mat ℤ m n) (b : Vec ℝ m) (x : Vec ℝ n) (y : Vec ℚ m) :=
  ∀ i, (realMat A *ᵥ x) i ≠ b i → y i = 0

theorem Dual.real (hy : Dual A c y) : (realMat A)ᵀ *ᵥ toReal y = realVec c :=
  (cast_mul Aᵀ y).trans ((congrArg toReal hy.eq).trans (cast_int c))

theorem Dual.pos (hy : Dual A c y) : 0 ≤ toReal y := by
  rw [← real_zero,cast_le]
  exact hy.nonneg

theorem Dual.dot (hy : Dual A c y) (v : Vec ℝ n) :
    (realMat A *ᵥ v) ⬝ᵥ toReal y = realVec c ⬝ᵥ v := by
  rw [← hy.real, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]

theorem Tight.dot (ht : Tight A b x y) :
    b ⬝ᵥ toReal y = (realMat A *ᵥ x) ⬝ᵥ toReal y := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : (realMat A *ᵥ x) i = b i
  · rw [he]
  change _ * (y i : ℝ) = _ * (y i : ℝ)
  rw [ht i he,Rat.cast_zero,mul_zero,mul_zero]

theorem tight_of_dot (hx : x ∈ poly A b) (hy : Dual A c y)
    (he : b ⬝ᵥ toReal y = realVec c ⬝ᵥ x) : Tight A b x y := by
  have hs : (b - realMat A *ᵥ x) ⬝ᵥ toReal y = 0 := by
    rw [sub_dotProduct,hy.dot,he,sub_self]
  have hd := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i ↦ (b - realMat A *ᵥ x) i * toReal y i)
    (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx i)) (hy.pos i))).mp hs
  intro i hi
  have hyi : (y i : ℝ) = 0 :=
    (mul_eq_zero.mp (hd i (Finset.mem_univ i))).resolve_left (sub_ne_zero.mpr hi.symm)
  exact_mod_cast hyi

theorem exists_dual (hc : LPCorrect solve) (hx : LP.Maximal A b c x) :
    ∃ y, Dual A c y ∧ Tight A b x y := by
  classical
  let r : Vec ℚ m := fun i ↦ if (realMat A *ᵥ x) i = b i then 0 else 1
  have hr : 0 ≤ r := fun i ↦ by change (0 : ℚ) ≤ _; simp [r]; split <;> norm_num
  have hb (v : Vec ℚ n) (hv : rational A *ᵥ v ≤ r) : intVec ℚ c ⬝ᵥ v ≤ 0 := by
    rw [← Rat.cast_nonpos (K := ℝ), ← cast_dot, cast_int]
    refine nonincreasing hx.1 hx.2 _ (fun i hi ↦ ?_)
    rw [cast_mul]
    change ((rational A *ᵥ v) i : ℝ) ≤ 0
    rw [Rat.cast_nonpos]
    simpa [r,hi] using hv i
  let a := call solve (rational A) r (intVec ℚ c)
  have hnn (u : Vec ℚ m) (hu : 0 ≤ u) : 0 ≤ r ⬝ᵥ u :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (hu i)
  rcases call_valid hc (rational A) r (intVec ℚ c) with
    (⟨_,hn,_,hl⟩ | ⟨_,hp,hn,he,hq,hy⟩ | ⟨_,_,hh,hp⟩)
  · exact absurd (hnn _ hn) hl.not_ge
  · refine ⟨a.y,⟨he,hn⟩,?_⟩
    have hz : r ⬝ᵥ a.y = 0 := le_antisymm
      ((hy.trans hq.symm).le.trans (hb a.x hp)) (hnn a.y hn)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i ↦ r i * a.y i)
      (fun i _ ↦ mul_nonneg (hr i) (hn i))).mp hz
    intro i hi
    simpa [r,hi] using h0 i (Finset.mem_univ i)
  exact absurd (hb _ (hh.trans hr)) hp.not_ge

end

section

variable {ι : Type} [Fintype ι] {n : ℕ} {M : Matrix ι (Fin n) ℤ} {g : ι → ℤ}

theorem perp_bound (hf : Full M) (hg : Circuits.Circuit (orth (columns M)) g)
    {d : ℕ} (hd : ∀ f, magn M f ≤ d) (i : ι) : (g i).natAbs ≤ d := by
  apply (circuit_bound (stable_columns M).orth hg i).trans
  rw [← mu_orth (stable_columns M),hf.mu_eq,height,normalizedMax]
  exact (Nat.div_le_self ..).trans (Finset.sup_le fun f _ ↦ hd f)

omit [Fintype ι] in
theorem total_zero (l : List (Term ι)) (i : ι) (h : ∀ t ∈ l, t.dir i = 0) :
    total l i = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [total_cons,Pi.add_apply,Term.value,Pi.smul_apply,realVec,
      h t List.mem_cons_self,Int.cast_zero,smul_zero,zero_add]
    exact ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)

theorem active_direction {U : Submodule ℝ (ι → ℝ)} (hu : Stable U) {z : ι → ℝ}
    (hz : z ∈ U) {i : ι} (hi : z i ≠ 0) :
    ∃ g : ι → ℤ, Circuits.Circuit U g ∧ Conforms (realVec g) z ∧ g i ≠ 0 := by
  obtain ⟨l,hl⟩ := decomposition hu hz
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ l, t.dir i ≠ 0 := by
    by_contra! hn
    exact hi (hl.sum ▸ total_zero l i hn)
  exact ⟨t.dir,(hl.terms t ht).2.1,(hl.terms t ht).2.2,ht'⟩

end

section
variable {m n : ℕ} {A : Mat ℤ m n} {c : Vec ℤ n}
  {b : Vec ℝ m} {x : Vec ℝ n} {y : Vec ℚ m} {solve : LPSolver}

private def augmented (n : ℕ) (y : Vec ℚ m) : Slot m n → ℝ
  | .inl none => -1
  | .inl (some i) => toReal y i
  | .inr _ => 0

private theorem augmented_mem (hy : Dual A c y) :
    augmented n y ∈ orth (columns (frame A c)) := by
  rintro _ ⟨v,rfl⟩
  change augmented n y ⬝ᵥ LP.lift A c v = 0
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [augmented,zero_mul,Finset.sum_const_zero,add_zero,neg_one_mul]
  change -(realVec c ⬝ᵥ v) + toReal y ⬝ᵥ (realMat A *ᵥ v) = 0
  rw [dotProduct_comm (toReal y),hy.dot,neg_add_cancel]

variable {g : Slot m n → ℤ}

private def quotient (g : Slot m n → ℤ) : Vec ℚ m :=
  fun i ↦ (g (rowSlot i) : ℚ) / -(g mainSlot : ℚ)

private theorem quotient_eq (hg : Circuits.Circuit (orth (columns (frame A c))) g)
    (hi : g mainSlot ≠ 0) (hz : ∀ j, g (.inr j) = 0) :
    (rational A)ᵀ *ᵥ quotient g = intVec ℚ c := by
  have h := hg.elementary.mem
  rw [orth_columns,mem_null] at h
  ext j
  have hj := congrFun h j
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_option,transpose_apply,
    hz,mul_zero,Finset.sum_const_zero,add_zero,Pi.zero_apply] at hj
  change c j * g mainSlot + ∑ i, A i j * g (rowSlot i) = 0 at hj
  have hh : ∑ i, (A i j : ℚ) * g (rowSlot i) = (c j : ℚ) * -(g mainSlot : ℚ) := by
    rw [mul_neg]
    exact_mod_cast (eq_neg_of_add_eq_zero_right hj)
  change ∑ i, (A i j : ℚ) * ((g (rowSlot i) : ℚ) / -(g mainSlot : ℚ)) = (c j : ℚ)
  simp only [← mul_div_assoc,← Finset.sum_div,hh]
  exact mul_div_cancel_right₀ _ (neg_ne_zero.mpr (by exact_mod_cast hi))

theorem small_dual (hc : LPCorrect solve) (hx : LP.Maximal A b c x) :
    ∃ y : Vec ℚ m, Dual A c y ∧ Tight A b x y ∧ ∀ i, y i ≤ cap A c := by
  obtain ⟨y,hy,ht⟩ := exists_dual hc hx
  obtain ⟨g,hg,hz,hi⟩ := active_direction (stable_columns (frame A c)).orth
    (augmented_mem hy) (i := mainSlot) (by simp [augmented])
  have hn : g mainSlot < 0 := by
    have he := (hz mainSlot).2
    change (0 : ℝ) ≤ (g mainSlot : ℝ) * (-1) at he
    rw [mul_neg_one,neg_nonneg] at he
    exact lt_of_le_of_ne (by exact_mod_cast he) hi
  have hp : (1 : ℚ) ≤ -(g mainSlot : ℚ) := by
    exact_mod_cast (show 1 ≤ -g mainSlot from by omega)
  have hz' (i : Fin m) (he : y i = 0) : g (rowSlot i) = 0 := by
    have hh := (hz (rowSlot i)).1 (by simp [augmented,toReal,ratVec,he])
    simpa [realVec] using hh
  have hp' (i : Fin m) : 0 ≤ g (rowSlot i) := by
    by_cases he : y i = 0
    · exact le_of_eq (hz' i he).symm
    have hy' : 0 < toReal y i := Rat.cast_pos.mpr (lt_of_le_of_ne (hy.nonneg i) (Ne.symm he))
    have hh := nonneg_of_mul_nonneg_left (hz (rowSlot i)).2 hy'
    simpa [realVec] using hh
  refine ⟨quotient g, ⟨quotient_eq hg hi ?_, ?_⟩, ?_, ?_⟩
  · intro j
    have hh := (hz (.inr j)).1 rfl
    simpa [realVec] using hh
  · intro i
    exact div_nonneg (by exact_mod_cast hp' i) (zero_le_one.trans hp)
  · intro i he
    simp [quotient,hz' i (ht i he)]
  intro i
  have hh := perp_bound (LP.full A c) hg (minor_le A c) (rowSlot i)
  have hm : g (rowSlot i) ≤ (cap A c : ℤ) := by omega
  exact (div_le_self (by exact_mod_cast hp' i) hp).trans (by exact_mod_cast hm)

end

section
variable {p n B : ℕ} {A : Mat ℤ p n} {c : Vec ℤ n} {a b : Vec ℤ p} {t : ℝ}
  {x : Vec ℝ n} {y : Vec ℚ p}

theorem boxed_of {d : Vec ℤ p} (h : FixedBoxRows A d) : Boxed A := by
  intro j
  obtain ⟨i,hi,_⟩ := h j 1 (by simp)
  obtain ⟨k,hk,_⟩ := h j (-1) (by simp)
  refine ⟨i,k,?_,?_⟩ <;> ext l <;> by_cases h : j = l <;>
    simp [hi,hk,Matrix.one_apply,h,Ne.symm]

-- A common constraint matrix serves both the multiplier and the Farkas problems.
def boxDual (A : Mat ℤ p n) := stack (dual A) (1 : Mat ℤ p p)

def boxTarget (p : ℕ) (c : Vec ℤ n) (u : ℕ) :=
  Fin.append (target p c) (fun _ : Fin p ↦ (u : ℤ))

theorem box_iff {u : ℕ} {z : Vec ℝ p} :
    z ∈ poly (boxDual A) (realVec (boxTarget p c u)) ↔
    (0 ≤ z ∧ (realMat A)ᵀ *ᵥ z = realVec c) ∧ ∀ i, z i ≤ u := by
  rw [boxDual,boxTarget,stack_iff]
  apply and_congr (dual_iff A c z)
  simp [poly,Pi.le_def,realMat]

theorem box_bdd (A : Mat ℤ p n) (c : Vec ℤ n) (u : ℕ) :
    Bornology.IsBounded (poly (boxDual A) (realVec (boxTarget p c u))) :=
  (isCompact_Icc (a := (0 : Vec ℝ p)) (b := fun _ ↦ (u : ℝ))).isBounded.subset
    fun _ hz ↦ ⟨(box_iff.mp hz).1.1,(box_iff.mp hz).2⟩

theorem box_short (h : short A B) : short (boxDual A) B := by
  have unit (i j : Fin p) : ((1 : Mat ℤ p p) i j).natAbs ≤ 2^B := by
    rw [Matrix.one_apply]; split <;> simp [Nat.one_le_two_pow]
  intro i j
  rw [boxDual,dual]
  cases i using Fin.addCases with
  | right i => rw [stack_right]; exact unit i j
  | left i =>
    rw [stack_left]
    cases i using Fin.addCases with
    | left i => rw [stack_left,Matrix.neg_apply,Int.natAbs_neg]; exact unit i j
    | right i =>
      rw [stack_right]
      cases i using Fin.addCases with
      | left i => rw [stack_left]; exact h j i
      | right i => rw [stack_right,Matrix.neg_apply,Int.natAbs_neg]; exact h j i

theorem box_q {u : ℕ} :
    toReal y ∈ poly (boxDual A) (realVec (boxTarget p c u)) ↔
    Dual A c y ∧ ∀ i, y i ≤ u := by
  rw [box_iff,← cast_int c,show (realMat A)ᵀ = realMat Aᵀ from rfl,cast_mul]
  have eq (v w : Vec ℚ n) : toReal v = toReal w ↔ v = w :=
    ⟨fun h ↦ funext fun i ↦ Rat.cast_injective (α := ℝ) (congrFun h i),congrArg _⟩
  rw [eq]
  refine and_congr ?_ (forall_congr' fun i ↦ ?_)
  · rw [← real_zero,cast_le]
    exact ⟨fun h ↦ ⟨h.2,h.1⟩,fun h ↦ ⟨h.2,h.1⟩⟩
  change (y i : ℝ) ≤ (u : ℝ) ↔ y i ≤ (u : ℚ)
  norm_cast

def multiplier (A : Mat ℤ p n) (B : ℕ) (c : Vec ℤ n) (u : ℕ) (b a : Vec ℤ p) (t : ℝ) :=
  output (boxDual A) B (boxTarget p c u) (-b) (-a) t

theorem min_cost {u : ℕ} (ha : short A B)
    (hn : (poly (boxDual A) (realVec (boxTarget p c u))).Nonempty) (b a : Vec ℤ p) (t : ℝ) :
    let y := (multiplier A B c u b a t).val
    Dual A c y ∧ ∀ v ∈ poly (boxDual A) (realVec (boxTarget p c u)),
      line b a t ⬝ᵥ toReal y ≤ line b a t ⬝ᵥ v := by
  obtain ⟨z,hz⟩ := has_opt (box_bdd A c u) hn (-b) (-a) t
  have h := output_ok (box_short ha) (box_bdd A c u) hz
  refine ⟨(box_q.mp h.1).1,fun v hv ↦ ?_⟩
  have he : line (-b) (-a) t = -line b a t := by ext; simp [line]; ring
  have e := h.2 v hv
  rw [he,neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at e
  exact e

theorem box_ne (hx : LP.Maximal A (line b a t) c x) :
    (poly (boxDual A) (realVec (boxTarget p c (cap A c)))).Nonempty := by
  obtain ⟨y,hy,_,hu⟩ := small_dual certified.1 hx
  exact ⟨_,box_q.mpr ⟨hy,hu⟩⟩

theorem mult_tight (ha : short A B) (hx : LP.Maximal A (line b a t) c x) :
    let y := (multiplier A B c (cap A c) b a t).val
    Dual A c y ∧ Tight A (line b a t) x y := by
  obtain ⟨v,hv,ht,hu⟩ := small_dual certified.1 hx
  obtain ⟨hy,h⟩ := min_cost ha (box_ne hx) b a t
  refine ⟨hy,tight_of_dot hx.1 hy (le_antisymm ?_ ?_)⟩
  · rw [← hv.dot,← ht.dot]
    exact h _ (box_q.mpr ⟨hv,hu⟩)
  rw [← hy.dot]
  exact dotProduct_le_dotProduct_of_nonneg_right hx.1 hy.pos

-- Obtain a basic multiplier with support inside that of a given optimal one.
def penalty (y : Vec ℚ p) : Vec ℤ p := fun i ↦ if y i = 0 then 1 else 0
def basic (A : Mat ℤ p n) (c : Vec ℤ n) (y : Vec ℚ p) := (sol A (penalty y) c).2.val

theorem penalty_good (hy : Dual A c y) : good A (penalty y) c := by
  refine ⟨⟨0,?_⟩,fun d hd ↦ ?_⟩
  · intro i; rw [mulVec_zero]; simp [penalty]; split <;> norm_num
  rw [← hy.dot]
  exact (dotProduct_le_dotProduct_of_nonneg_right hd hy.pos).trans_eq (zero_dotProduct _)

theorem basic_ok (hy : Dual A c y) :
    Dual A c (basic A c y) ∧ LinearIndepOn ℚ (overQ A).row (supp (basic A c y)) ∧
      ∀ i, y i = 0 → basic A c y i = 0 := by
  obtain ⟨e,hx,hn,he,eq⟩ := sol_ok (penalty_good hy)
  have hf : Dual A c (basic A c y) := ⟨he,hn⟩
  refine ⟨hf,independentReply (v := whole (penalty y)) (w := whole c) certified.1 e,?_⟩
  have h : realVec (penalty y) ⬝ᵥ toReal y = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases hi : y i = 0 <;> simp [penalty,hi,toReal,ratVec]
  rw [← hy.dot] at eq
  have hu := (eq.symm.trans_le (dotProduct_le_dotProduct_of_nonneg_right hx hy.pos)).trans_eq h
  have hu' : realVec (penalty y) ⬝ᵥ toReal (basic A c y) = 0 :=
    le_antisymm hu (sum_nonneg fun i _ ↦ mul_nonneg (by simp [penalty]; split <;> norm_num) (hf.pos i))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i ↦ realVec (penalty y) i * toReal (basic A c y) i)
    (fun i _ ↦ mul_nonneg (by simp [penalty]; split <;> norm_num) (hf.pos i))).mp hu'
  intro i hi
  simpa [penalty,hi,toReal,ratVec] using hz i (mem_univ i)

def selected (A : Mat ℤ p n) (B : ℕ) (b a : Vec ℤ p) (c : Vec ℤ n) (t : ℝ) :=
  basic A c (multiplier A B c (cap A c) b a t).val

theorem selected_ok (ha : short A B) (hx : LP.Maximal A (line b a t) c x) :
    let y := selected A B b a c t
    Dual A c y ∧ Tight A (line b a t) x y ∧ LinearIndepOn ℚ (overQ A).row (supp y) := by
  obtain ⟨hy,ht⟩ := mult_tight ha hx
  obtain ⟨hd,hi,hs⟩ := basic_ok hy
  exact ⟨hd,fun i h ↦ hs i (ht i h),hi⟩

end

section
variable {p B k : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)} {a b : ∀ u, Vec ℤ (p u)}
  {c : ∀ u, Vec ℤ (n u)} {y : ∀ u, Vec ℚ (p u)}

theorem cap_prog (hA : SP E (fun u ↦ .integerMatrix (A u)))
    (hc : SP E (fun u ↦ .integerVector (c u))) :
    SP E (fun u ↦ .rat (cap (A u) (c u))) := by
  have h := ((hc.len.castQ.addQ (Run.oneQ E)).mulQ (mass_program (A := A) (c := c) hA hc)).powQ hc.len
  exact h.congr fun _ ↦ by simp [cap]

theorem multiplier_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hc : SP E (fun u ↦ .integerVector (c u))) (hk : SP E (fun u ↦ .rat (k u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (ha : SP E (fun u ↦ .integerVector (a u)))
    (hs : ∀ u, short (A u) (B u))
    (hne : ∀ u, (poly (boxDual (A u)) (realVec (boxTarget (p u) (c u) (k u)))).Nonempty) :
    AP E t (fun u ↦ .fractions (multiplier (A u) (B u) (c u) (k u) (b u) (a u) (t u))) := by
  have one : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (p u) (p u))) :=
    hA.len.identityMatrix.congr fun u ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (p u) (p u)) by
      ext; simp [overQ,Matrix.one_apply])
  have ht := appendProgram (zeroProgram hA.len) (appendProgram hc (negProgram hc))
  have h : SP E (fun u ↦ .integerVector (fun _ : Fin (p u) ↦ (k u : ℤ))) :=
    hA.len.vector fun _ l _ ↦ (hk.pull l).congr fun _ ↦ by simp
  exact output_prog (stackProgram (dualProgram hA hc.len) one) hB (appendProgram ht h)
    (negProgram hb) (negProgram ha) (fun u ↦ box_short (hs u)) (fun _ ↦ box_bdd ..) hne

theorem basic_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hc : SP E (fun u ↦ .integerVector (c u)))
    (hy : SP E (fun u ↦ .rats (y u))) (hd : ∀ u, Dual (A u) (c u) (y u)) :
    SP E (fun u ↦ .mask (supp (basic (A u) (c u) (y u)))) := by
  have h : SP E (fun u ↦ .integerVector (penalty (y u))) := by
    refine hy.len.vector fun D l hi ↦ ?_
    exact ((((hy.pull l).entry hi).eqQ (.zeroQ D)).iteQ (.oneQ D) (.zeroQ D)).congr
      fun i ↦ by by_cases h : y i.1 i.2 = 0 <;> simp [penalty,h]
  have z := (sol_prog hA h hc (fun u ↦ penalty_good (hd u))).snd.fractionValues
  refine hy.len.mask fun D l hi ↦ ?_
  exact (((z.pull l).entry hi).eqQ (.zeroQ D)).neg.iff fun _ ↦ by simp [basic]

theorem face_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (ha : SP E (fun u ↦ .integerVector (a u)))
    (hc : SP E (fun u ↦ .integerVector (c u))) (hs : ∀ u, short (A u) (B u))
    (hbox : ∀ u, Boxed (A u))
    (hne : ∀ u, (poly (A u) (line (b u) (a u) (t u))).Nonempty) :
    AP E t (fun u ↦ .mask (supp (selected (A u) (B u) (b u) (a u) (c u) (t u)))) := by
  choose x hx using fun u ↦ (hbox u).exists_max (hne u) (c u)
  refine (multiplier_prog (t := t) hA hB hc (cap_prog hA hc) hb ha hs
    (fun u ↦ box_ne (hx u))).share fun D l hy ↦ ?_
  exact .plain (basic_prog (hA.pull l) (hc.pull l) hy.fractionValues
    (fun u ↦ (mult_tight (hs u) (hx u)).1))

end

section
variable {p n B : ℕ} {A : Mat ℤ p n} {a : Vec ℤ p} {b : Fractions p}
  {c : Fractions n} {t : ℝ}

def slice (b : Fractions p) (a : Vec ℤ p) (t : ℝ) := toReal b.val - t • realVec a

def slope (b : Fractions p) (a : Vec ℤ p) := -times (factor b) a

theorem slice_eq (b : Fractions p) (a : Vec ℤ p) (t : ℝ) :
    line (clearVec b) (slope b a) t = (factor b : ℝ) • slice b a t := by
  have e : realVec (slope b a) = -realVec (times (factor b) a) := by ext; simp [slope]
  ext
  simp only [line,e,times_real,clear_real,slice,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.neg_apply,smul_eq_mul]
  ring

theorem slice_mem (A : Mat ℤ p n) (b : Fractions p) (a : Vec ℤ p) (t : ℝ) (x : Vec ℝ n) :
    x ∈ poly A (slice b a t) ↔
    (factor b : ℝ) • x ∈ poly A (line (clearVec b) (slope b a) t) := by
  simp only [poly,Set.mem_ofPred_eq,mulVec_smul,slice_eq,
    smul_le_smul_iff_of_pos_left (factor_pos b)]

theorem slice_ne (h : (poly A (slice b a t)).Nonempty) :
    (poly A (line (clearVec b) (slope b a) t)).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨_,(slice_mem ..).mp hx⟩

def maskFor (A : Mat ℤ p n) (B : ℕ) (b : Fractions p) (a : Vec ℤ p) (c : Fractions n) (t : ℝ) :=
  supp (selected A B (clearVec b) (slope b a) (clearVec c) t)

theorem face_ok (ha : short A B) (hbox : Boxed A)
    (hn : (poly A (slice b a t)).Nonempty) (c : Fractions n) :
    let S := maskFor A B b a c t
    LinearIndepOn ℚ (overQ A).row S ∧
      c.val ∈ Submodule.span ℚ ((overQ A).row '' S) ∧
      ∀ x ∈ poly A (slice b a t), ((∀ y ∈ poly A (slice b a t),
        toReal c.val ⬝ᵥ y ≤ toReal c.val ⬝ᵥ x) ↔
        (∀ i ∈ S, (realMat A *ᵥ x) i = slice b a t i)) := by
  let y := selected A B (clearVec b) (slope b a) (clearVec c) t
  obtain ⟨z,hz⟩ := hbox.exists_max (slice_ne hn) (clearVec c)
  obtain ⟨hd,ht,hi⟩ := selected_ok ha hz
  have dot (x : Vec ℝ n) : (realMat A *ᵥ x) ⬝ᵥ toReal y =
      (factor c : ℝ) * (toReal c.val ⬝ᵥ x) := by
    rw [show _ = _ from hd.dot x,clear_real,smul_dotProduct,smul_eq_mul]
  have exists_tight : ∃ x ∈ poly A (slice b a t), Tight A (slice b a t) x y := by
    let x := (factor b : ℝ)⁻¹ • z
    have e : (factor b : ℝ) • x = z := smul_inv_smul₀ (factor_pos _).ne' _
    refine ⟨x,(slice_mem ..).mpr (by rw [e]; exact hz.1),fun i h ↦ ht i ?_⟩
    rw [← e,mulVec_smul,slice_eq,Pi.smul_apply,Pi.smul_apply]
    exact (smul_right_injective _ (factor_pos b).ne').ne h
  obtain ⟨u,hu,tu⟩ := exists_tight
  refine ⟨hi,?_,fun x hx ↦ ?_⟩
  · apply (Submodule.smul_mem_iff _ (posQ c).ne').mp
    rw [← cleared,← hd.eq]
    exact spans
  constructor
  · intro h i hi
    have e : slice b a t ⬝ᵥ toReal y = realVec (clearVec c) ⬝ᵥ x := by
      rw [← hd.dot x]
      apply le_antisymm _ (dotProduct_le_dotProduct_of_nonneg_right hx hd.pos)
      rw [tu.dot,dot,dot]
      exact mul_le_mul_of_nonneg_left (h u hu) (factor_pos _).le
    exact by_contra fun hn ↦ mem_supp.mp hi (tight_of_dot hx hd e i hn)
  intro h v hv
  have tx : Tight A (slice b a t) x y := fun i hne ↦ by_contra fun h' ↦ hne (h i (mem_supp.mpr h'))
  apply le_of_mul_le_mul_left _ (factor_pos c)
  rw [← dot,← dot,← tx.dot]
  exact dotProduct_le_dotProduct_of_nonneg_right hv hd.pos

end

structure Slice extends Certificates.Input where
  a : Vec ℤ p
  bounds : Fractions 2
  t : ℝ
  small : short A B
  box : Boxed A

namespace Slice
variable (I : Slice)
def src := Value.pair I.toInput.src (.pair (.integerVector I.a) (.fractions I.bounds))
def valid := (poly I.A (slice I.b I.a I.t)).Nonempty

theorem words : Time (fun I : Slice ↦ I.size) (fun I ↦ I.src.words) := by
  have hp : Time (fun I : Slice ↦ I.size) (fun I ↦ I.p) :=
    Small.base.mono fun I ↦ by unfold Certificates.Input.size; omega
  refine (((Certificates.Input.words.pull toInput).add (((hp.add hp).add (.const 1)).add
    (.const 12))).add (.const 1)).mono ?_
  intro I; simp [src,Value.fractions,Value.integerVector,Value.words,Value.rats]

theorem equations : AffineFaceEquations := by
  let T := {I : Slice // I.valid}
  let D := make (fun I : T ↦ I.val.size) (fun I ↦ I.val.src) (words.pull Subtype.val)
  have h : Act D (fun I ↦ .pair I.val.toInput.src
      (.pair (.integerVector I.val.a) (.fractions I.val.bounds))) := Act.arg D rfl
  have arg : SP D (fun I ↦ .pair I.val.toInput.src
      (.pair (.integerVector I.val.a) (.fractions I.val.bounds))) := Run.arg D
  have b := arg.fst.snd.snd.fst
  have run : AP D (fun I ↦ I.val.t) (fun I ↦ .mask
      (maskFor I.val.A I.val.B I.val.b I.val.a I.val.c I.val.t)) :=
    face_prog arg.fst.snd.fst arg.fst.fst (clearProgram b) (negProgram (times_prog (factors b) arg.snd.fst))
      (clearProgram arg.fst.snd.snd.snd) (fun I ↦ I.val.small) (fun I ↦ I.val.box)
      (fun I ↦ slice_ne I.2)
  obtain ⟨q,d,e,hq⟩ := finish (N := fun I : T ↦ I.val.size) (src := fun I ↦ I.val.src)
    (h := words.pull Subtype.val)
    (accept := fun J out ↦ let I := J.val; ∃ S : Finset (Fin I.p), out = .mask S ∧
      LinearIndepOn ℚ (overQ I.A).row S ∧ I.c.val ∈ Submodule.span ℚ ((overQ I.A).row '' S) ∧
      ∀ x ∈ poly I.A (slice I.b I.a I.t), ((∀ y ∈ poly I.A (slice I.b I.a I.t),
        toReal I.c.val ⬝ᵥ y ≤ toReal I.c.val ⬝ᵥ x) ↔
        (∀ i ∈ S, (realMat I.A *ᵥ x) i = slice I.b I.a I.t i)))
    (run (ready (E := D) (fun _ ↦ rfl) h h.snd.snd (fun _ ↦ by decide)))
    (fun I ↦ ⟨_,rfl,face_ok I.val.small I.val.box I.2 I.val.c⟩)
  exact ⟨q,d,e,fun p n B A a b c bounds ha hb t _ _ hn ↦
    hq ⟨⟨⟨p,n,B,A,b,c⟩,a,bounds,t,short_of ha,boxed_of hb⟩,hn⟩⟩

end Slice

end equationsForOptimalFace_aux_program

/-- Claim E.A (Equations for the optimal face). In the bounded nonempty maximization
problem of Lemma 2.1, return independent tight rows spanning c and defining exactly the face.
For polynomial data also find an optimizer. Claim E.C uses the affine versions for
a varying multiplier objective and for the right side of the original problem. -/
theorem equationsForOptimalFace :
    -- Lemma 2.1 uses the face equations to recover an optimum of the bounded LP.
    OptimalFaceEquations ∧
    -- Claim E.B and Lemma 2.1 use a maximizer for the Farkas and improving-direction tests.
    PolynomialDataOptimizer ∧
    -- Claim E.C varies the objective of the fixed multiplier problem.
    AffineObjectiveOptimizer ∧
    -- Claim E.C also needs the optimal face for the varying right side b − ta.
    AffineFaceEquations := by
  obtain ⟨q,d,e,h⟩ := Certificates.Input.faces
  refine ⟨⟨q,d,e,fun p n B A b c _ hp hb ↦ h ⟨⟨p,n,B,A,b,c⟩,hp,hb⟩⟩, ?_, ?_⟩
  · intro K
    obtain ⟨s,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
    let D := Certificates.Input.domain
    have result (I : D) : ∃ (x : Fractions I.val.n) (y : Fractions I.val.p),
        Certificates.result s I.val.A I.val.b I.val.c =
          Certificates.package true true (.pair (.fractions x) (.fractions y)) ∧
        overQ I.val.A *ᵥ x.val ≤ I.val.b.val ∧
        ∀ z, overQ I.val.A *ᵥ z ≤ I.val.b.val → I.val.c.val ⬝ᵥ z ≤ I.val.c.val ⬝ᵥ x.val := by
      rcases Certificates.correct ok I.val.A I.val.b I.val.c with
        ⟨y,_,hy⟩|⟨x,d,_,hx,hd,hc⟩|⟨x,y,e,hx,hy,he,hc,_⟩
      · exact (Certificates.noPoint hy I.property.1).elim
      · rw [Certificates.bounded I.property.2 hx hd,dotProduct_zero] at hc
        exact (lt_irrefl _ hc).elim
      refine ⟨x,y,e,hx,fun z hz ↦ ?_⟩
      rw [hc,← he,mulVec_transpose,← dotProduct_mulVec,dotProduct_comm I.val.b.val]
      exact dotProduct_le_dotProduct_of_nonneg_left hz hy
    choose X Y eq hx using result
    let E := Certificates.Input.env.on Certificates.Input.valid
    have act : Certificates.Act E (fun I ↦
        Certificates.package true true (.pair (.fractions (X I)) (.fractions (Y I)))) := by
      obtain ⟨q,t,he,ht,hb⟩ := Certificates.Input.assembled ok prog
      exact ⟨q,fun I ↦ t I.val,fun I ↦ by dsimp only; rw [← eq I]; exact he I.val,
        ht.pull Subtype.val,hb.pull Subtype.val⟩
    obtain ⟨q',d',e',run⟩ := Certificates.Act.finish (N := fun I : D ↦ I.val.size)
      (src := fun I ↦ I.val.src) (h := Certificates.Input.words.pull Subtype.val)
      (accept := fun I out ↦ ∃ x : Fractions I.val.n, out = .fractions x ∧
        overQ I.val.A *ᵥ x.val ≤ I.val.b.val ∧
        ∀ z, overQ I.val.A *ᵥ z ≤ I.val.b.val → I.val.c.val ⬝ᵥ z ≤ I.val.c.val ⬝ᵥ x.val)
      act.snd.fst (fun I ↦ ⟨_,rfl,hx I⟩)
    exact ⟨q',d',e',fun p n B A b c _ _ hp hb ↦ run ⟨⟨p,n,B,A,b,c⟩,hp,hb⟩⟩
  exact ⟨equationsForOptimalFace_aux_program.Objective.optimizer,
    equationsForOptimalFace_aux_program.Slice.equations⟩

/-- Claim E.B in the proof of E.C. A false bit gives a fixed Farkas multiplier
on the branch. A true bit gives both coefficient arrays of a feasible x = u + tv.
The tight rows determine x uniquely in full column rank. -/
def AffineFeasibilityReply {p n : ℕ} (A : Mat ℤ p n) (rhs : Vec ℝ p) (t : ℝ) (out : Value) :=
  (∃ y : Fractions p, out = .pair (.bit false) (.fractions y) ∧
    0 ≤ y.val ∧ (overQ A)ᵀ *ᵥ y.val = 0 ∧ rhs ⬝ᵥ ratVec ℝ y.val < 0) ∨
  ∃ u v : Fractions n, out = withResult (.pair (.fractions u) (.fractions v)) ∧
    let x := ratVec ℝ u.val + t • ratVec ℝ v.val
    realMat A *ᵥ x ≤ rhs ∧
    ((overQ A).rank = n → ∀ z : Vec ℝ n,
      (∀ i, (realMat A *ᵥ x) i = rhs i → (realMat A *ᵥ z) i = 0) → z = 0)

/-- Claim E.B on the slices in Claim E.C. Read the same feasibility input together
with the adjoined column and endpoints. Only A enters the matrix bit bound B.
The program pays for all affine comparisons and for both recovery arrays. -/
def AffineFeasibility :=
  ∃ (q : AffineCode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (a : Vec ℤ p)
    (b : Fractions p) (bounds : Fractions 2),
    (∀ i j, (A i j).natAbs.size ≤ B) → FixedBoxRows A a →
    ∀ t : ℝ, bounds.val 0 ≤ t → t ≤ (bounds.val 1 : ℝ) →
    let base := Value.pair (.pair (.idx B) (.idx n)) (.pair (.integerMatrix A) (.fractions b))
    let input := Value.pair base (.pair (.integerVector a) (.fractions bounds))
    let rhs := ratVec ℝ b.val - t • intVec ℝ a
    q.Runs t d e (p+n+B) input (AffineFeasibilityReply A rhs t)

namespace feasibilityAndRecovery_aux_program

open equationsForOptimalFace_aux_program LP Finset Certificates

variable {p n B : ℕ} {A : Mat ℤ p n} {b a : Vec ℤ p} {t : ℝ}
  {S : Finset (Fin p)} {x : Vec ℝ n}

-- A successful affine subroutine can be sequenced with another program.
-- Keep its entire execution cost, including the widths of its answer.
def Paid (t : ℝ) (q : AffineCode) (x : Value) (a : Cost) (y : Value) :=
  Trace t q x a y ∧ y.words ≤ a.time ∧ y.width ≤ a.bits

section
variable {x : Value}

end

private theorem later {a b : Cost} {y : Value}
    (h : y.words ≤ b.time ∧ y.width ≤ b.bits) :
    y.words ≤ (a.join b).time ∧ y.width ≤ (a.join b).bits := by
  simp only [Cost.join]; omega

private theorem extract (t : ℝ) (p : AffineCode) : RunSpec.extracts (p.run t) (Paid t p) := by
  induction p with
  | ordinary q =>
    intro x post h
    obtain ⟨a,y,e,r⟩ := h
    exact ⟨_,_,⟨fun _ o ↦ ⟨_,_,e,o⟩,(Seed.Euclidean.integer_sized e).2.2.2⟩,r⟩
  | compare =>
    intro x post h
    obtain ⟨v,rfl,h⟩ := h
    refine ⟨_,_,⟨fun _ o ↦ ⟨v,rfl,o⟩,?_⟩,h⟩
    simp [Cost.step,Value.words,Value.width]
    exact Nat.one_le_pow _ _ (by omega)
  | pair p q i j =>
    intro x post h
    rw [AffineCode.run,RunSpec.pair] at h
    obtain ⟨a,y,⟨hy,wy,sy⟩,h⟩ := i _ _ h
    obtain ⟨b,z,⟨hz,wz,sz⟩,h⟩ := j _ _ h
    refine ⟨_,_,⟨fun _ o ↦ hy _ (hz _ o),?_⟩,h⟩
    simp only [Cost.pair, Cost.join, Value.words, Value.width]
    omega
  | comp p q i j =>
    intro x post h
    rw [AffineCode.run,RunSpec.comp] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    obtain ⟨b,z,hz,h⟩ := j _ _ h
    exact ⟨_,_,⟨fun _ o ↦ hy.1 _ (hz.1 _ o),later hz.2⟩,h⟩
  | branch p q r i j k =>
    intro x post h
    rw [AffineCode.run,RunSpec.branch] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    cases y with
    | bit v =>
      cases v
      · obtain ⟨b,z,hz,h⟩ := k _ _ h
        exact ⟨_,_,⟨fun _ o ↦ hy.1 _ (hz.1 _ o),later hz.2⟩,h⟩
      · obtain ⟨b,z,hz,h⟩ := j _ _ h
        exact ⟨_,_,⟨fun _ o ↦ hy.1 _ (hz.1 _ o),later hz.2⟩,h⟩
    | _ => contradiction
  | tab p q i j =>
    intro x post h
    rw [AffineCode.run,RunSpec.tab] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    cases y with
    | idx n =>
      obtain ⟨b,z,hz,h⟩ := RunSpec.tab_extract j (x := x) (n := n) h
      refine ⟨_,_,⟨fun _ o ↦ hy.1 _ (AP.tabulate (a := b) (v := z) (fun i ↦ (hz i).1) _ o),
        later ?_⟩,h⟩
      have hs : ∑ i, (z i).words ≤ ∑ i, (b i).time := sum_le_sum fun i _ ↦ (hz i).2.1
      have hsq : n + 1 ≤ (n + 1)^2 := Nat.le_self_pow (by decide) _
      refine ⟨?_,Finset.sup_le fun i _ ↦ (hz i).2.2.trans (Cost.many_le (a := b) i).2.2⟩
      simp only [Value.words, Cost.many]
      omega
    | _ => contradiction
  | loop p q r i j k =>
    intro x post h
    rw [AffineCode.run,RunSpec.loop] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    cases y with
    | idx n =>
      obtain ⟨b,z,hz,h⟩ := j _ _ h
      obtain ⟨c,f,hf,ht,hres⟩ := RunSpec.loop_extract k (init := z) (x := x) (n := n) h
      subst z
      refine ⟨_,_,⟨fun _ o ↦ hy.1 _ (hz.1 _ (AP.iterate (v := f) (a := c)
        (fun i ↦ (ht i).1) _ o)),later ?_⟩,hres⟩
      cases n with
      | zero =>
        have := hz.2
        simp only [Cost.join]; omega
      | succ n =>
        have h1 := (ht ⟨n,Nat.lt_succ_self n⟩).2
        have h2 := Cost.many_le (a := c) ⟨n,Nat.lt_succ_self n⟩
        exact later ⟨h1.1.trans h2.1,h1.2.trans h2.2.2⟩
    | _ => contradiction

def Call (q : AffineCode) (t : ℝ) (d e s : ℕ) (x y : Value) :=
  ∃ a, Paid t q x a y ∧ a.calls = 0 ∧ a.time ≤ (s+2)^d ∧ a.bits ≤ (s+x.width+2)^e

theorem choose_call {q : AffineCode} {d e s : ℕ} {x : Value} {P : Value → Prop}
    (h : q.Runs t d e s x P) : ∃ y, Call q t d e s x y ∧ P y := by
  obtain ⟨a,y,hy,hc,ht,hw,hp⟩ := extract t q x _ h
  exact ⟨y,⟨a,hy,hc,ht,hw⟩,hp⟩

theorem invoke {Ω : Type} {E : Env Ω} {q : AffineCode} {d e : ℕ}
    {s : Ω → ℕ} {x y : Ω → Value} {t : Ω → ℝ}
    (hs : Time E.N s) (hx : SP E x) (h : ∀ u, Call q (t u) d e (s u) (x u) (y u)) :
    AP E t y := by
  intro r
  choose a hy hc ht hw using h
  obtain ⟨fx,p,b,hp,hc',ht',hw'⟩ := AP.plain (t := t) hx r
  have tt := ((hs.add (.const 2)).pow d).mono ht
  have ww := (((hs.of_time.add fx.2).add (.const 2)).pow e).mono hw
  exact ⟨⟨tt.mono fun u ↦ (hy u).2.1,ww.mono fun u ↦ (hy u).2.2⟩,.comp p q,
    fun u ↦ (b u).join (a u),fun u _ o ↦ hp u _ ((hy u).1 _ o),
    fun u ↦ by simp [Cost.join,hc,hc'],(ht'.add tt).add (.const 1),hw'.max ww⟩

theorem farkas_ne (A : Mat ℤ p n) :
    (poly (boxDual A) (realVec (boxTarget p 0 1))).Nonempty := by
  exact ⟨0,box_iff.mpr (by simp)⟩

theorem bit_bound (ha : short A B) : ∀ i j, (A i j).natAbs.size ≤ B+1 := by
  intro i j
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := ha i j
  have := Nat.one_le_two_pow (n := B)
  omega

def question (A : Mat ℤ p n) (B : ℕ) (b a : Vec ℤ p) :=
  Value.pair (lpInput (boxDual A) (whole (boxTarget p (0 : Vec ℤ n) 1)) (whole (-b)) (B+1))
    (.fractions (whole (-a)))

def costSize (p n B : ℕ) := (p+(n+n)+p)+p+(B+1)

theorem target_small (p n B : ℕ) :
    PolynomialRightSide p (B+1) 2 (whole (boxTarget p (0 : Vec ℤ n) 1)) := by
  refine le_trans (b := 3) ?_ ((show 3 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left (by omega) _))
  simp only [Value.fractions,Value.width,Value.integerVector,Value.rats,whole,
    boxTarget,target_zero,max_le_iff]
  constructor
  · refine Finset.sup_le fun i _ ↦ ?_
    cases i using Fin.addCases <;> simp [Fin.append_left,Fin.append_right]
  refine Finset.sup_le fun i _ ↦ ?_
  simp

-- Claim E.A on the Farkas polytope. The objective has coefficients
-- −b and −a, and the right side contains only zeros and ones.
structure Oracle where
  q : AffineCode
  d : ℕ
  e : ℕ
  solves : ∀ {p n B} {A : Mat ℤ p n}, short A B → ∀ (b a : Vec ℤ p) (t : ℝ),
    ∃ y : Fractions p, Call q t d e (costSize p n B) (question A B b a) (.fractions y) ∧
      Dual A 0 y.val ∧ ∀ v ∈ poly (boxDual A) (realVec (boxTarget p 0 1)),
        line b a t ⬝ᵥ toReal y.val ≤ line b a t ⬝ᵥ v

theorem hasOracle : Nonempty Oracle := by
  obtain ⟨q,d,e,hq⟩ := equationsForOptimalFace.2.2.1 2
  refine ⟨q,d,e,?_⟩
  intro p n B A h b a t
  have he {m : ℕ} (v : Vec ℤ m) : ratVec ℝ (whole v).val = realVec v := by
    rw [whole_val]; exact cast_int v
  have h' := hq _ _ (B+1) (boxDual A) (whole (boxTarget p (0 : Vec ℤ n) 1))
    (whole (-b)) (whole (-a)) (bit_bound (box_short h)) (target_small p n B)
  dsimp only at h'
  simp only [he] at h'
  obtain ⟨_,hc,y,rfl,hy,hm⟩ := choose_call (h' (farkas_ne A) (box_bdd ..) t)
  refine ⟨y,hc,(box_q.mp hy).1,fun v hv ↦ ?_⟩
  have hn : realVec (-b) + t • realVec (-a) = -line b a t := by ext; simp [line]; ring
  have g := hm v hv
  rw [hn,neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at g
  exact g

def oracle : Oracle := Classical.choice hasOracle

def witness (A : Mat ℤ p n) (B : ℕ) (b a : Vec ℤ p) (t : ℝ) :=
  if h : short A B then (oracle.solves h b a t).choose else whole 0

theorem witness_ok (h : short A B) (b a : Vec ℤ p) (t : ℝ) :
    let y := witness A B b a t
    Call oracle.q t oracle.d oracle.e (costSize p n B) (question A B b a) (.fractions y) ∧
      Dual A 0 y.val ∧ ∀ v ∈ poly (boxDual A) (realVec (boxTarget p 0 1)),
        line b a t ⬝ᵥ toReal y.val ≤ line b a t ⬝ᵥ v := by
  unfold witness
  rw [dite_eq_left h]
  exact (oracle.solves h b a t).choose_spec

theorem alternative (ha : short A B) (b a : Vec ℤ p) (t : ℝ) :
    let y := (witness A B b a t).val
    Dual A 0 y ∧ ((poly A (line b a t)).Nonempty ↔ 0 ≤ line b a t ⬝ᵥ toReal y) := by
  obtain ⟨_,hy,hm⟩ := witness_ok ha b a t
  refine ⟨hy,?_,?_⟩
  · rintro ⟨x,hx⟩
    have h := dotProduct_le_dotProduct_of_nonneg_right hx hy.pos
    rw [hy.dot,realVec_zero,zero_dotProduct] at h
    exact h
  intro h
  apply ((realMat A).exists_mulVec_le_iff (line b a t)).mpr
  intro v hv he
  let d := 1 + ∑ i, v i
  have hd : 0 < d := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ ↦ hv i)
  have hu : d⁻¹ • v ∈ poly (boxDual A) (realVec (boxTarget p 0 1)) := by
    refine box_iff.mpr ⟨⟨smul_nonneg (inv_pos.mpr hd).le hv,?_⟩,fun i ↦ ?_⟩
    · rw [mulVec_smul,mulVec_transpose,he,smul_zero,realVec_zero]
    rw [Pi.smul_apply,smul_eq_mul,Nat.cast_one,inv_mul_le_iff₀ hd,mul_one]
    exact (single_le_sum (f := v) (fun i _ ↦ hv i) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hh := h.trans (hm _ hu)
  rw [dotProduct_smul,smul_eq_mul,dotProduct_comm] at hh
  exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hd)

theorem signed_iff :
    x ∈ poly (rows A S) (line (rhs b S) (rhs a S) t) ↔
    x ∈ poly A (line b a t) ∧ ∀ i ∈ S, (realMat A *ᵥ x) i = line b a t i := by
  have he (i : Fin p) :
      (realMat (rows A S) *ᵥ x) (i.natAdd p) = -(realMat (restrictRows A S) *ᵥ x) i := by
    simp only [rows,realMat,mulVec,Matrix.map_apply,stack_right,Matrix.neg_apply,
      Int.coe_castRingHom,Int.cast_neg,dotProduct,neg_mul,sum_neg_distrib]
  have hf (i : Fin p) :
      line (rhs b S) (rhs a S) t (i.natAdd p) = if i ∈ S then -line b a t i else 0 := by
    by_cases h : i ∈ S <;> simp only [line,rhs,Pi.add_apply,Pi.smul_apply,realVec_apply,
      Fin.append_right,Pi.neg_apply,restrictVec,h,ite_true,ite_false,Int.cast_neg,Int.cast_zero,
      smul_eq_mul] <;> ring
  have hg (i : Fin p) :
      (realMat (rows A S) *ᵥ x) (i.castAdd p) = (realMat A *ᵥ x) i := by
    simp only [rows,realMat,mulVec,Matrix.map_apply,stack_left]
  have hh (i : Fin p) : line (rhs b S) (rhs a S) t (i.castAdd p) = line b a t i := by
    simp only [line,rhs,Pi.add_apply,Pi.smul_apply,realVec_apply,Fin.append_left]
  simp only [poly,Set.mem_ofPred_eq,Pi.le_def,Fin.forall_fin_add,he,hf,hg,hh,restricted]
  apply and_congr_right
  intro hx
  constructor
  · intro h i hi
    exact le_antisymm (hx i) (by simpa only [ite_eq_left hi,neg_le_neg_iff] using h i)
  intro h i
  by_cases hi : i ∈ S <;> simp [hi,h]

def can (A : Mat ℤ p n) (b a : Vec ℤ p) (t : ℝ) (S : Finset (Fin p)) :=
  (poly (rows A S) (line (rhs b S) (rhs a S) t)).Nonempty

def addRow (A : Mat ℤ p n) (b a : Vec ℤ p) (t : ℝ) (S : Finset (Fin p)) (i : Fin p) :=
  if can A b a t (insert i S) then insert i S else S

def scan (A : Mat ℤ p n) (b a : Vec ℤ p) (t : ℝ) : ℕ → Finset (Fin p)
  | 0 => ∅
  | k+1 => if h : k < p then addRow A b a t (scan A b a t k) ⟨k,h⟩ else scan A b a t k

theorem scan_ok (hne : (poly A (line b a t)).Nonempty) (k : ℕ) :
    let S := scan A b a t k
    can A b a t S ∧ ∀ i : Fin p, i.val < k → can A b a t (insert i S) → i ∈ S := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨⟨x,signed_iff.mpr ⟨hx,by simp [scan]⟩⟩,fun i hi ↦ by omega⟩
  | succ k ih =>
    let S := scan A b a t k
    let T := scan A b a t (k+1)
    have h : S ⊆ T ∧ can A b a t T := by
      unfold T
      rw [scan]
      split
      · unfold addRow
        split
        · exact ⟨subset_insert _ _,by assumption⟩
        exact ⟨Subset.rfl,ih.1⟩
      exact ⟨Subset.rfl,ih.1⟩
    refine ⟨h.2,fun i hi htest ↦ ?_⟩
    have g : can A b a t (insert i S) := by
      obtain ⟨z,hz⟩ := htest
      obtain ⟨hz,hz'⟩ := signed_iff.mp hz
      exact ⟨z,signed_iff.mpr ⟨hz,fun j hj ↦ hz' j (insert_subset_insert i h.1 hj)⟩⟩
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|e
    · subst k
      rw [scan,dite_eq_left i.isLt,addRow,ite_eq_left g]
      exact mem_insert_self ..
    exact h.1 (ih.2 i e g)

-- A direction fixing the retained rows cannot reach any new tight row.
theorem determined {v : Vec ℝ p} (hx : x ∈ poly A v)
    (keep : ∀ z ∈ poly A v, (∀ i ∈ S, (realMat A *ᵥ z) i = v i) →
      ∀ i, (realMat A *ᵥ z) i = v i → i ∈ S)
    (hs : ∀ i ∈ S, (realMat A *ᵥ x) i = v i)
    (d : Vec ℝ n) (hd : ∀ i ∈ S, (realMat A *ᵥ d) i = 0) :
    realMat A *ᵥ d ≤ 0 := by
  intro j
  by_contra! hj
  let P := univ.filter fun i ↦ 0 < (realMat A *ᵥ d) i
  obtain ⟨i,hi,hm⟩ := P.exists_min_image
    (fun i ↦ (v i - (realMat A *ᵥ x) i) / (realMat A *ᵥ d) i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hp := (mem_filter.mp hi).2
  have hn : i ∉ S := fun hi ↦ hp.ne' (hd i hi)
  let s := (v i - (realMat A *ᵥ x) i) / (realMat A *ᵥ d) i
  have pos : 0 ≤ s := div_nonneg (sub_nonneg.mpr (hx i)) hp.le
  have hz : x + s • d ∈ poly A v := by
    intro l
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hl : 0 < (realMat A *ᵥ d) l
    · exact le_sub_iff_add_le'.mp ((le_div_iff₀ hl).mp (hm _ (mem_filter.mpr ⟨mem_univ _,hl⟩)))
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos (le_of_not_gt hl))).trans (hx l)
  apply hn
  refine keep _ hz (fun l hl ↦ ?_) i ?_
  · rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hd l hl,smul_zero,add_zero,hs l hl]
  rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold s
  rw [div_mul_cancel₀ _ hp.ne']
  abel

theorem pins (hbox : Boxed A) (hne : (poly A (line b a t)).Nonempty) :
    let S := scan A b a t p
    ∃ x ∈ poly A (line b a t), (∀ i ∈ S, (realMat A *ᵥ x) i = line b a t i) ∧
      ∀ d : Vec ℝ n, (∀ i ∈ S, (realMat A *ᵥ d) i = 0) → d = 0 := by
  let S := scan A b a t p
  obtain ⟨⟨x,hx⟩,ht⟩ := scan_ok hne p
  obtain ⟨hx,hs⟩ := signed_iff.mp hx
  have keep (z) (hz : z ∈ poly A (line b a t)) (he : ∀ i ∈ S, (realMat A *ᵥ z) i = line b a t i)
      (i) (hi : (realMat A *ᵥ z) i = line b a t i) : i ∈ S := by
    refine ht i i.isLt ⟨z,signed_iff.mpr ⟨hz,?_⟩⟩
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · exact hi
    exact he l hl
  refine ⟨x,hx,hs,fun d hd ↦ ?_⟩
  have le := determined hx keep hs d hd
  ext j
  obtain ⟨i,k,hi,hk⟩ := hbox j
  have u := le i
  have v := le k
  rw [reading hi,Int.cast_one,one_mul,Pi.zero_apply] at u
  rw [reading hk,Int.cast_neg,Int.cast_one,neg_one_mul,Pi.zero_apply,neg_nonpos] at v
  exact le_antisymm u v

def fit (A : Mat ℤ p n) (S : Finset (Fin p)) (b : Vec ℤ p) :=
  (normal (restrictRows A S) (restrictVec b S)).1

def point (A : Mat ℤ p n) (b a : Vec ℤ p) (t : ℝ) :=
  let S := scan A b a t p
  toReal (fit A S b).val + t • toReal (fit A S a).val

theorem normal_readings (M : Mat ℤ p n) (b a : Vec ℤ p) (t : ℝ) (v : Vec ℝ n)
    (hv : realMat M *ᵥ v = line b a t) :
    realMat M *ᵥ (v - (toReal (normal M b).1.val + t • toReal (normal M a).1.val)) = 0 := by
  have hb := normal_eq M b
  have ha := normal_eq M a
  rw [mulVec_sub,sub_eq_zero] at hb ha
  rw [← mulVecLin_apply,← LinearMap.mem_ker,← ker_mulVecLin_transpose_mul_self,
    LinearMap.mem_ker,mulVecLin_apply,← mulVec_mulVec,mulVec_sub,hv,line,mulVec_add,
    mulVec_smul,mulVec_sub,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,hb,ha,sub_self]

theorem point_ok (hbox : Boxed A) (hne : (poly A (line b a t)).Nonempty) :
    point A b a t ∈ poly A (line b a t) ∧
    ∀ z : Vec ℝ n, (∀ i, (realMat A *ᵥ point A b a t) i = line b a t i →
      (realMat A *ᵥ z) i = 0) → z = 0 := by
  let S := scan A b a t p
  obtain ⟨x,hx,hs,hu⟩ := pins hbox hne
  have e : realMat (restrictRows A S) *ᵥ x = line (restrictVec b S) (restrictVec a S) t := by
    ext i
    rw [restricted]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi,hs i hi]; simp [line,restrictVec,hi]
    simp [line,restrictVec,hi]
  have eq : x = point A b a t := by
    apply sub_eq_zero.mp
    apply hu
    intro i hi
    have h : (realMat (restrictRows A S) *ᵥ (x - point A b a t)) i = 0 :=
      congrFun (normal_readings _ _ _ _ _ e) i
    rw [restricted,ite_eq_left hi] at h
    exact h
  rw [← eq]
  exact ⟨hx,fun z hz ↦ hu z fun i hi ↦ hz i (hs i hi)⟩

section
variable {Ω : Type} {E : Env Ω} {p n B : Ω → ℕ} {t : Ω → ℝ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {b a : ∀ u, Vec ℤ (p u)} {S : ∀ u, Finset (Fin (p u))}
  {v : ∀ u, Fractions (p u)}

theorem witness_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .integerVector (b u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) (hs : ∀ u, short (A u) (B u)) :
    AP E t (fun u ↦ .fractions (witness (A u) (B u) (b u) (a u) (t u))) := by
  have hi : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (p u) (p u))) :=
    hA.len.identityMatrix.congr fun u ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (p u) (p u)) by
      ext; simp [overQ,Matrix.one_apply])
  have hm := stackProgram (dualProgram hA hn) hi
  have hc := zeroProgram hn
  have ht := appendProgram (zeroProgram hA.len) (appendProgram hc (negProgram hc))
  have hu : SP E (fun u ↦ .integerVector (fun _ : Fin (p u) ↦ ((1 : ℕ) : ℤ))) :=
    hA.len.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp
  have hq : SP E (fun u ↦ question (A u) (B u) (b u) (a u)) :=
    ((hB.add (Run.one E)).both (hm.both ((whole_prog (appendProgram ht hu)).both
      (whole_prog (negProgram hb))))).both (whole_prog (negProgram ha))
  exact invoke ((hm.len.idx_time.add hA.len.idx_time).add (hB.add (Run.one E)).idx_time)
    hq (fun u ↦ (witness_ok (hs u) _ _ _).1)

theorem dot_prog (hb : SP E (fun u ↦ .integerVector (b u))) (ha : SP E (fun u ↦ .integerVector (a u))) :
    SP E (fun u ↦ .rat ((b u ⬝ᵥ a u : ℤ) : ℚ)) :=
  (hb.dot ha).congr fun _ ↦ by simp [dotProduct]

theorem test_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .integerVector (b u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) (hs : ∀ u, short (A u) (B u)) :
    AP E t (fun u ↦ .bit (decide (poly (A u) (line (b u) (a u) (t u))).Nonempty)) := by
  let y := fun u ↦ witness (A u) (B u) (b u) (a u) (t u)
  refine (witness_prog (t := t) hA hB hn hb ha hs).share fun D l hy ↦ ?_
  have hz := clearProgram hy
  have h : Scalar D t (fun u ↦ -(line (b u) (a u) (t u) ⬝ᵥ realVec (clearVec (y u)))) := by
    refine ⟨fun u ↦ -(b u ⬝ᵥ clearVec (y u)),fun u ↦ -(a u ⬝ᵥ clearVec (y u)),
      (dot_prog (hb.pull l) hz).negQ.congr (by simp [y]),
      (dot_prog (ha.pull l) hz).negQ.congr (by simp [y]),fun u ↦ ?_⟩
    dsimp only
    rw [line,add_dotProduct,smul_dotProduct,smul_eq_mul]
    simp [dotProduct]
    ring
  refine h.nonpos.congr fun u ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  rw [clear_real,dotProduct_smul,smul_eq_mul,neg_nonpos,mul_nonneg_iff_of_pos_left (factor_pos _)]
  exact (alternative (hs u) (b u) (a u) (t u)).2.symm

theorem row_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .integerVector (b u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) (hs : ∀ u, short (A u) (B u))
    (hS : SP E (fun u ↦ .mask (S u))) {i : ∀ u, Fin (p u)} (hi : SP E (fun u ↦ .idx (i u).val)) :
    AP E t (fun u ↦ .mask (addRow (A u) (b u) (a u) (t u) (S u) (i u))) := by
  have hi' := hS.insert hi
  have h : AP E t (fun u ↦ .bit (decide (can (A u) (b u) (a u) (t u) (insert (i u) (S u))))) :=
    test_prog (stackProgram hA (minus (restrict_prog hA hn hi'))) hB hn
      (appendProgram hb (negProgram (restrict_vec_prog hb hi')))
      (appendProgram ha (negProgram (restrict_vec_prog ha hi'))) (fun u ↦ short_rows (hs u) _)
  refine h.share fun D l hf ↦ .plain ((hf.ite (hi'.pull l) (hS.pull l)).congr ?_)
  intro u; unfold addRow; dsimp only [id]; split <;> rfl

theorem scan_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .integerVector (b u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) (hs : ∀ u, short (A u) (B u)) :
    AP E t (fun u ↦ .mask (scan (A u) (b u) (a u) (t u) (p u))) := by
  have hp := hA.len.idx_time
  refine AP.fold (s := fun u k ↦ .mask (scan (A u) (b u) (a u) (t u) k)) hA.len hA.len.empty
    (Storage.masks hp) ?_ ?_
  · simp only [Seed.Integral.Fits,Value.mask_words,Value.mask_width]
    exact ⟨(hp.add hp).add (.const 1),.const 0⟩
  intro D l hi hS
  refine AP.congr (row_prog (t := fun i ↦ t i.1) (hA.pull l) (hB.pull l) (hn.pull l) (hb.pull l)
    (ha.pull l) (fun i ↦ hs i.1) hS (i := fun i ↦ i.2) hi) ?_
  intro i
  rw [scan,dite_eq_left i.2.isLt]

theorem fit_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hS : SP E (fun u ↦ .mask (S u))) (hb : SP E (fun u ↦ .integerVector (b u))) :
    SP E (fun u ↦ .fractions (fit (A u) (S u) (b u))) :=
  normal_prog (restrict_prog hA hn hS) hn (restrict_vec_prog hb hS)

end

section
variable {b : Fractions p}

-- Solve for the constant term and the slope on the same set of rows.
-- Undo the common denominator used to scale the primal variables.
def recovered (A : Mat ℤ p n) (b : Fractions p) (a : Vec ℤ p) (t : ℝ) :=
  let S := scan A (clearVec b) (slope b a) t p
  let f := fun v ↦ divideBy (fit A S v) (factor b) (positive b)
  withResult (.pair (.fractions (f (clearVec b))) (.fractions (f (slope b a))))

theorem scaled_back (h : (poly A (line (clearVec b) (slope b a) t)).Nonempty) :
    (poly A (slice b a t)).Nonempty := by
  obtain ⟨x,hx⟩ := h
  refine ⟨(factor b : ℝ)⁻¹ • x,(slice_mem ..).mpr ?_⟩
  rw [smul_inv_smul₀ (factor_pos b).ne']
  exact hx

theorem recovered_ok (hbox : Boxed A) (hne : (poly A (slice b a t)).Nonempty) :
    ∃ u v : Fractions n, recovered A b a t = withResult (.pair (.fractions u) (.fractions v)) ∧
      let x := toReal u.val + t • toReal v.val
      x ∈ poly A (slice b a t) ∧
      ∀ z : Vec ℝ n, (∀ i, (realMat A *ᵥ x) i = slice b a t i → (realMat A *ᵥ z) i = 0) → z = 0 := by
  let S := scan A (clearVec b) (slope b a) t p
  let f := fun v ↦ divideBy (fit A S v) (factor b) (positive b)
  let x := toReal (f (clearVec b)).val + t • toReal (f (slope b a)).val
  have hx : (factor b : ℝ) • x = point A (clearVec b) (slope b a) t := by
    unfold x f
    rw [smul_add,smul_comm (factor b : ℝ) t,divide_real,divide_real]
    rfl
  obtain ⟨hp,hd⟩ := point_ok hbox (slice_ne hne)
  refine ⟨f (clearVec b),f (slope b a),rfl,(slice_mem ..).mpr (hx.symm ▸ hp),fun z hz ↦ hd z ?_⟩
  intro i hi
  rw [← hx,mulVec_smul,slice_eq,Pi.smul_apply,Pi.smul_apply,smul_right_inj (factor_pos b).ne'] at hi
  exact hz _ hi

def reply (A : Mat ℤ p n) (B : ℕ) (b : Fractions p) (a : Vec ℤ p) (t : ℝ) :=
  if (poly A (slice b a t)).Nonempty then recovered A b a t
  else Value.pair (.bit false) (.fractions (witness A B (clearVec b) (slope b a) t))

theorem reply_ok (ha : short A B) (hbox : Boxed A) (b : Fractions p) (a : Vec ℤ p) (t : ℝ) :
    AffineFeasibilityReply A (slice b a t) t (reply A B b a t) := by
  unfold reply
  split
  · rename_i h
    obtain ⟨u,v,e,hx,hd⟩ := recovered_ok hbox h
    exact .inr ⟨u,v,e,hx,fun _ ↦ hd⟩
  rename_i h
  obtain ⟨hy,he⟩ := alternative ha (clearVec b) (slope b a) t
  have hl := lt_of_not_ge fun h' ↦ h (scaled_back (he.mpr h'))
  rw [slice_eq,smul_dotProduct,smul_eq_mul] at hl
  have hl' := neg_of_mul_neg_right hl (factor_pos b).le
  exact .inl ⟨_,rfl,hy.nonneg,by have e := hy.eq; rw [vec_zero] at e; exact e,hl'⟩

end

section
variable {Ω : Type} {E : Env Ω} {p n B : Ω → ℕ} {t : Ω → ℝ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {a : ∀ u, Vec ℤ (p u)} {b : ∀ u, Fractions (p u)}

theorem recover_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .fractions (b u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) (hs : ∀ u, short (A u) (B u)) :
    AP E t (fun u ↦ recovered (A u) (b u) (a u) (t u)) := by
  have hv := clearProgram hb
  have hw := negProgram (times_prog (factors hb) ha)
  refine (scan_prog (t := t) hA hB hn hv hw hs).share fun D l hS ↦ .plain ?_
  have h := fit_prog (hA.pull l) (hn.pull l) hS (hv.pull l)
  have k := fit_prog (hA.pull l) (hn.pull l) hS (hw.pull l)
  exact (Run.yes D).both ((divide_prog h ((factors hb).pull l)).both (divide_prog k ((factors hb).pull l)))

theorem reply_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .fractions (b u)))
    (ha : SP E (fun u ↦ .integerVector (a u))) (hs : ∀ u, short (A u) (B u)) :
    AP E t (fun u ↦ reply (A u) (B u) (b u) (a u) (t u)) := by
  have hv := clearProgram hb
  have hw := negProgram (times_prog (factors hb) ha)
  have test : AP E t (fun u ↦ .bit (decide (poly (A u) (slice (b u) (a u) (t u))).Nonempty)) :=
    (test_prog (t := t) hA hB hn hv hw hs).congr fun _ ↦
      congrArg Value.bit (decide_eq_decide.mpr ⟨scaled_back,slice_ne⟩)
  refine test.split ?_ ?_
  · intro D l
    refine AP.congr (recover_prog (t := fun i ↦ t i.1) (hA.pull l) (hB.pull l) (hn.pull l)
      (hb.pull l) (ha.pull l) (fun i ↦ hs i.1)) ?_
    intro i; unfold reply; rw [ite_eq_left i.2]
  intro D l
  have h := witness_prog (t := fun i ↦ t i.1) (hA.pull l) (hB.pull l) (hn.pull l)
    (hv.pull l) (hw.pull l) (fun i ↦ hs i.1)
  refine AP.congr ((AP.plain (Run.no D)).pair h) ?_
  intro i; unfold reply; rw [ite_eq_right i.2]; rfl

end

structure Problem extends Question where
  a : Vec ℤ p
  bounds : Fractions 2
  t : ℝ
  small : short A B
  box : Boxed A

namespace Problem
variable (I : Problem)
def src := Value.pair I.toQuestion.src (.pair (.integerVector I.a) (.fractions I.bounds))

theorem words : Time (fun I : Problem ↦ I.size) (fun I ↦ I.src.words) := by
  have hp : Time (fun I : Problem ↦ I.size) (fun I ↦ I.p) :=
    Small.base.mono fun I ↦ by unfold Question.size; omega
  refine (((Question.words.pull toQuestion).add (((hp.add hp).add (.const 1)).add
    (.const 12))).add (.const 1)).mono ?_
  intro I; simp [src,Value.fractions,Value.integerVector,Value.words,Value.rats]

theorem algorithm : AffineFeasibility := by
  let E := make (fun I : Problem ↦ I.size) src words
  have h : Act E (fun I ↦ .pair I.toQuestion.src
      (.pair (.integerVector I.a) (.fractions I.bounds))) := Act.arg E rfl
  have arg : SP E (fun I ↦ .pair I.toQuestion.src
      (.pair (.integerVector I.a) (.fractions I.bounds))) := Run.arg E
  have run := reply_prog (t := Problem.t) arg.fst.snd.fst arg.fst.fst.fst arg.fst.fst.snd
    arg.fst.snd.snd arg.snd.fst (fun I ↦ I.small)
  obtain ⟨q,d,e,hq⟩ := finish (N := fun I : Problem ↦ I.size) (src := src) (h := words)
    (accept := fun I ↦ AffineFeasibilityReply I.A (slice I.b I.a I.t) I.t)
    (run (ready (E := E) (fun _ ↦ rfl) h h.snd.snd (fun _ ↦ by decide)))
    (fun I ↦ reply_ok I.small I.box I.b I.a I.t)
  exact ⟨q,d,e,fun p n B A a b bounds ha hb t _ _ ↦
    hq ⟨⟨p,n,B,A,b⟩,a,bounds,t,short_of ha,boxed_of hb⟩⟩
end Problem

end feasibilityAndRecovery_aux_program

/-- Claim E.B (Feasibility and recovery). With arbitrary rational right side and integral
matrix as in Lemma 2.1, return a Farkas certificate or a point, a vertex in full column rank.
With no inequalities, true followed by false encodes the feasible zero vector.
On the slices of Claim E.C, comparisons and primal recovery are affine in t. -/
theorem feasibilityAndRecovery :
    (∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p),
      (∀ i j, (A i j).natAbs.size ≤ B) →
      let input := Value.pair (.pair (.idx B) (.idx n)) (.pair (.integerMatrix A) (.fractions b))
      Runs q d e (p+n+B) input (FeasibilityReply A b.val)) ∧
    AffineFeasibility := by
  obtain ⟨q,d,e,h⟩ := Certificates.Question.solve
  refine ⟨⟨q,d,e,fun p n B A b _ ↦ h ⟨p,n,B,A,b⟩⟩, ?_⟩
  exact feasibilityAndRecovery_aux_program.Problem.algorithm

/-- Lemma E.1 (LP with one arbitrary column). Return a finite optimum, an improving ray and
point, or infeasibility. Only the other columns enter the operation parameter B. Register
sizes depend on the full input, including the arbitrary last column. -/
theorem lpWithOneArbitraryColumn :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p (n+1))
      (b : Fractions p) (c : Fractions (n+1)), (∀ i (j : Fin n), (A i j.castSucc).natAbs.size ≤ B) →
      Runs q d e (p+n+1+B) (lpInput A b c B) (ArbitraryColumnReply A b.val c.val) := by
  obtain ⟨q,d,e,h⟩ := Certificates.arbitrary
  exact ⟨q,d,e,fun p n B A b c _ ↦ h p n B A b c⟩

/-- Claim E.C. Report infeasibility by a false first bit, or an optimal point by the
two arrays of coefficients u and v of x = u + tv. -/
def AffineReply {n : ℕ} (F : Vec ℝ n → Prop) (c : Vec ℚ n) (t : ℝ) (out : Value) :=
  (out = noResult ∧ ¬∃ x, F x) ∨ ∃ u v : Fractions n,
    out = withResult (.pair (.fractions u) (.fractions v)) ∧
    let x := ratVec ℝ u.val + t • ratVec ℝ v.val
    F x ∧ ∀ y, F y → ratVec ℝ c ⬝ᵥ y ≤ ratVec ℝ c ⬝ᵥ x

namespace dependenceOnAdjoinedVariable_aux_program

open equationsForOptimalFace_aux_program feasibilityAndRecovery_aux_program LP Finset Certificates

section
variable {p n : ℕ} {A : Mat ℤ p n} {a : Vec ℤ p} {b : Fractions p} {t : ℝ}
  {S : Finset (Fin p)} {x : Vec ℝ n}

-- Doubling the rows imposes the chosen equations while retaining the original bounds.
def signed (b : Fractions p) (S : Finset (Fin p)) : Fractions (p+p) :=
  ⟨rhs b.num S,Fin.append b.den b.den,by
    intro i; cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> apply b.pos⟩

theorem boxed (h : FixedBoxRows A a) (S : Finset (Fin p)) :
    FixedBoxRows (rows A S) (rhs a S) := by
  intro j s hs
  obtain ⟨i,hi,ha⟩ := h j s hs
  refine ⟨i.castAdd p,?_,?_⟩
  · ext k; rw [rows,stack_left,hi]
  simp [rhs,ha]

theorem face_iff :
    x ∈ poly (rows A S) (slice (signed b S) (rhs a S) t) ↔
    x ∈ poly A (slice b a t) ∧ ∀ i ∈ S, (realMat A *ᵥ x) i = slice b a t i := by
  have he (i : Fin p) :
      (realMat (rows A S) *ᵥ x) (i.natAdd p) = -(realMat (restrictRows A S) *ᵥ x) i := by
    simp only [rows,realMat,mulVec,Matrix.map_apply,stack_right,Matrix.neg_apply,
      Int.coe_castRingHom,Int.cast_neg,dotProduct,neg_mul,sum_neg_distrib]
  have hf (i : Fin p) :
      slice (signed b S) (rhs a S) t (i.natAdd p) = if i ∈ S then -slice b a t i else 0 := by
    simp only [equationsForOptimalFace_aux_program.slice,signed,toReal,ratVec,Fractions.val,
      rhs,Pi.sub_apply,Pi.smul_apply,Fin.append_right,realVec_apply]
    by_cases h : i ∈ S <;> simp [restrictVec,h]; ring
  have hg (i : Fin p) :
      (realMat (rows A S) *ᵥ x) (i.castAdd p) = (realMat A *ᵥ x) i := by
    simp only [rows,realMat,mulVec,Matrix.map_apply,stack_left]
  have hh (i : Fin p) : slice (signed b S) (rhs a S) t (i.castAdd p) = slice b a t i := by
    simp [equationsForOptimalFace_aux_program.slice,signed,toReal,ratVec,Fractions.val,rhs]
  simp only [poly,Set.mem_ofPred_eq,Pi.le_def,Fin.forall_fin_add,he,hf,hg,hh,restricted]
  apply and_congr_right
  intro hx
  constructor
  · intro h i hi
    exact le_antisymm (hx i) (by simpa only [ite_eq_left hi,neg_le_neg_iff] using h i)
  intro h i
  by_cases hi : i ∈ S <;> simp [hi,h]

theorem feasible_flag {out : Value} (h : AffineFeasibilityReply A (slice b a t) t out) :
    ∃ y, out = Value.pair (.bit (decide (poly A (slice b a t)).Nonempty)) y := by
  rcases h with ⟨y,e,hp,he,hv⟩ | ⟨u,v,e,hx,_⟩
  · have hy : Dual A 0 y.val := ⟨by rw [vec_zero]; exact he,hp⟩
    have hn : ¬ (poly A (slice b a t)).Nonempty := by
      rintro ⟨z,hz⟩
      have hh := dotProduct_le_dotProduct_of_nonneg_right hz hy.pos
      rw [hy.dot,realVec_zero,zero_dotProduct] at hh
      exact (not_lt.mpr hh) hv
    rw [decide_eq_false hn]; exact ⟨_,e⟩
  have hn : (poly A (slice b a t)).Nonempty := ⟨_,hx⟩
  rw [decide_eq_true hn]; exact ⟨_,e⟩

def Face (A : Mat ℤ p n) (a : Vec ℤ p) (b : Fractions p) (c : Fractions n) (t : ℝ)
    (S : Finset (Fin p)) :=
  ∀ x ∈ poly A (slice b a t), (∀ y ∈ poly A (slice b a t), toReal c.val ⬝ᵥ y ≤ toReal c.val ⬝ᵥ x) ↔
    ∀ i ∈ S, (realMat A *ᵥ x) i = slice b a t i

theorem on_optimum {out : Value} {c : Fractions n} (h : FixedBoxRows A a)
    (hn : (poly A (slice b a t)).Nonempty) (he : Face A a b c t S)
    (hr : AffineFeasibilityReply (rows A S) (slice (signed b S) (rhs a S) t) t out) :
    AffineReply (fun z ↦ z ∈ poly A (slice b a t)) c.val t out := by
  obtain ⟨x,hx,hm⟩ := ((boxed_of h).compact _).exists_isMaxOn hn
    (f := fun v ↦ toReal c.val ⬝ᵥ v) (continuous_const.dotProduct continuous_id).continuousOn
  have hne : (poly (rows A S) (slice (signed b S) (rhs a S) t)).Nonempty :=
    ⟨x,face_iff.mpr ⟨hx,(he x hx).mp (fun _ hy ↦ hm hy)⟩⟩
  obtain ⟨y,ey⟩ := feasible_flag hr
  rw [decide_eq_true hne] at ey
  rcases hr with ⟨_,e,_⟩|⟨u,v,e,hv,_⟩
  · rw [e] at ey; simp at ey
  obtain ⟨hf,ht⟩ := face_iff.mp hv
  exact .inr ⟨u,v,e,hf,(he _ hf).mpr ht⟩

end

section
variable {Ω : Type} {E : Env Ω} {p n B : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
  {a : ∀ u, Vec ℤ (p u)} {b : ∀ u, Fractions (p u)} {bounds : Ω → Fractions 2}
  {S : ∀ u, Finset (Fin (p u))}

def query {m k : ℕ} (A : Mat ℤ m k) (B : ℕ) (a : Vec ℤ m) (b : Fractions m) (bounds : Fractions 2) :=
  Value.pair (.pair (.pair (.idx B) (.idx k)) (.pair (.integerMatrix A) (.fractions b)))
    (.pair (.integerVector a) (.fractions bounds))

theorem signed_prog (hb : SP E (fun u ↦ .fractions (b u))) (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .fractions (signed (b u) (S u))) := by
  have h : SP E (fun u ↦ .integerVector (b u).num) := hb.fst
  exact (appendProgram h (negProgram (restrict_vec_prog h hs))).both
    (Run.concat (U := fun _ ↦ ℕ) (encode := fun _ i ↦ .rat i)
      (x := fun u ↦ (b u).den) (y := fun u ↦ (b u).den) hb.snd hb.snd)

theorem query_prog (hA : SP E (fun u ↦ .integerMatrix (A u))) (hB : SP E (fun u ↦ .idx (B u)))
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ .integerVector (a u)))
    (hb : SP E (fun u ↦ .fractions (b u))) (hu : SP E (fun u ↦ .fractions (bounds u)))
    (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ query (rows (A u) (S u)) (B u+1) (rhs (a u) (S u)) (signed (b u) (S u)) (bounds u)) :=
  (((hB.add (Run.one E)).both hn).both
    ((stackProgram hA (minus (restrict_prog hA hn hs))).both (signed_prog hb hs))).both
      ((appendProgram ha (negProgram (restrict_vec_prog ha hs))).both hu)

end

structure Instance extends Slice where
  bits : ∀ i j, (A i j).natAbs.size ≤ B
  fixed : FixedBoxRows A a
  lo : bounds.val 0 ≤ t
  hi : t ≤ (bounds.val 1 : ℝ)

namespace Instance

abbrev Valid := {I : Instance // I.valid}

def accepts (I : Instance) :=
  AffineReply (fun z ↦ z ∈ poly I.A (slice I.b I.a I.t)) I.c.val I.t

theorem test {E : Env Instance} (arg : SP E (fun I ↦ I.src)) :
    AP E (fun I ↦ I.t) (fun I ↦ .bit (decide I.valid)) := by
  obtain ⟨q,d,e,hq⟩ := feasibilityAndRecovery.2
  have h (I : Instance) : ∃ y, Call q I.t d e I.size (query I.A I.B I.a I.b I.bounds)
      (.pair (.bit (decide I.valid)) y) := by
    obtain ⟨o,ho,hr⟩ := choose_call (hq _ _ _ _ _ _ _ I.bits I.fixed I.t I.lo I.hi)
    obtain ⟨y,ey⟩ := feasible_flag (b := I.b) (a := I.a) hr
    exact ⟨y,ey ▸ ho⟩
  choose y hy using h
  have hn := arg.fst.snd.snd.snd.fst.len
  have hx := arg.fst.snd.fst
  have hb := arg.fst.fst
  have run := invoke ((hx.len.idx_time.add hn.idx_time).add hb.idx_time)
    (((hb.both hn).both (hx.both arg.fst.snd.snd.fst)).both arg.snd) hy
  exact run.share fun _ _ h ↦ AP.plain h.fst

-- On a feasible slice first identify the optimal face, then recover a point on it.
theorem masks :
    ∃ (q : AffineCode) (d e : ℕ) (S : ∀ I : Valid, Finset (Fin I.val.p)), ∀ I : Valid,
      Call q I.val.t d e I.val.size I.val.src (.mask (S I)) ∧
      Face I.val.A I.val.a I.val.b I.val.c I.val.t (S I) := by
  obtain ⟨q,d,e,hq⟩ := equationsForOptimalFace.2.2.2
  have h (I : Valid) : ∃ S : Finset (Fin I.val.p),
      Call q I.val.t d e I.val.size I.val.src (.mask S) ∧
      Face I.val.A I.val.a I.val.b I.val.c I.val.t S := by
    let J := I.val
    obtain ⟨_,hc,S,rfl,_,_,he⟩ := choose_call (hq _ _ _ J.A J.a J.b J.c J.bounds J.bits J.fixed
      J.t J.lo J.hi I.property)
    exact ⟨S,hc,he⟩
  choose S hs using h
  exact ⟨q,d,e,S,hs⟩

def second (I : Instance) (S : Finset (Fin I.p)) :=
  query (rows I.A S) (I.B+1) (rhs I.a S) (signed I.b S) I.bounds

def size' (I : Instance) := I.p + I.p + I.n + (I.B+1)

theorem recover {S : ∀ I : Valid, Finset (Fin I.val.p)}
    (he : ∀ I : Valid, Face I.val.A I.val.a I.val.b I.val.c I.val.t (S I)) :
    ∃ (q : AffineCode) (d e : ℕ) (y : Valid → Value), ∀ I : Valid,
      Call q I.val.t d e I.val.size' (I.val.second (S I)) (y I) ∧ I.val.accepts (y I) := by
  obtain ⟨q,d,e,hq⟩ := feasibilityAndRecovery.2
  have h (I : Valid) : ∃ y,
      Call q I.val.t d e I.val.size' (I.val.second (S I)) y ∧ I.val.accepts y := by
    let J := I.val
    obtain ⟨y,hc,hr⟩ := choose_call (hq _ _ _ _ _ (signed J.b (S I)) J.bounds
      (bit_bound (short_rows J.small _)) (boxed J.fixed (S I)) J.t J.lo J.hi)
    exact ⟨y,hc,on_optimum J.fixed I.property (he I) hr⟩
  choose y hy using h
  exact ⟨q,d,e,y,hy⟩

theorem solve {E : Env Instance} (arg : SP E (fun I ↦ I.src)) :
    ∃ out, AP E (fun I ↦ I.t) out ∧ ∀ I : Instance, I.accepts (out I) := by
  obtain ⟨q,d,e,S,hs⟩ := masks
  obtain ⟨r,f,g,y,hy⟩ := recover (S := S) (fun I ↦ (hs I).2)
  let out (I : Instance) := if h : I.valid then y ⟨I,h⟩ else noResult
  refine ⟨out,(test arg).split ?_ ?_,?_⟩
  · intro D l
    have input := arg.pull l
    have hp := input.fst.snd.fst.len.idx_time
    have hn := input.fst.snd.snd.snd.fst.len.idx_time
    have hb := input.fst.fst.idx_time
    have face : AP D (fun I ↦ I.val.t) (fun I ↦ .mask (S I)) :=
      invoke ((hp.add hn).add hb) input (fun I ↦ (hs I).1)
    refine face.share fun F m hS ↦ ?_
    have src := input.pull m
    have hA := src.fst.snd.fst
    have hB := src.fst.fst
    have hn' := src.fst.snd.snd.snd.fst.len
    have h := query_prog hA hB hn' src.snd.fst src.fst.snd.snd.fst src.snd.snd hS
    have p := hA.len.idx_time
    have run : AP F (fun I ↦ I.val.t) y := invoke
      (((p.add p).add hn'.idx_time).add (hB.add (Run.one F)).idx_time) h (fun I ↦ (hy I).1)
    refine AP.congr run ?_
    intro I
    simp [out,I.property]
  · intro D _
    refine AP.plain (Run.congr ((Run.no D).both (Run.no D)) ?_)
    intro I
    simp [out,I.property,noResult]
  intro I
  unfold out
  split
  · exact (hy _).2
  rename_i h
  exact .inl ⟨rfl,h⟩

theorem program :
    ∃ (q : AffineCode) (d e : ℕ), ∀ I : Instance, q.Runs I.t d e I.size I.src I.accepts := by
  have h := Slice.words.pull toSlice
  let E := make (fun I : Instance ↦ I.size) (fun I ↦ I.src) h
  have act : Act E (fun I ↦ I.src) := Act.arg E rfl
  obtain ⟨out,run,ok⟩ := solve (E := E) (Run.arg E)
  exact finish (h := h) (accept := accepts)
    (run (ready (E := E) (fun _ ↦ rfl) act act.snd.snd (fun _ ↦ by decide))) ok

end Instance

end dependenceOnAdjoinedVariable_aux_program

/-- Claim E.C (Dependence on the adjoined variable). In the proof of Lemma E.1 assume finite
bounds on t and bound rows for x independent of t. Affine comparisons at t suffice to
report infeasibility or give an optimal point u + tv. The coefficients u and v are fixed
along each branch. -/
theorem dependenceOnAdjoinedVariable :
    ∃ (q : AffineCode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (a : Vec ℤ p)
      (b : Fractions p) (c : Fractions n) (bounds : Fractions 2),
      (∀ i j, (A i j).natAbs.size ≤ B) →
      FixedBoxRows A a →
      ∀ t : ℝ, bounds.val 0 ≤ t → t ≤ (bounds.val 1 : ℝ) →
      let input := Value.pair (lpInput A b c B) (.pair (.integerVector a) (.fractions bounds))
      let F := fun x ↦ realMat A *ᵥ x ≤ ratVec ℝ b.val - t • intVec ℝ a
      q.Runs t d e (p+n+B) input (AffineReply F c.val t) := by
  obtain ⟨q,d,e,hq⟩ := dependenceOnAdjoinedVariable_aux_program.Instance.program
  exact ⟨q,d,e,fun p n B A a b c bounds hA hb t lo hi ↦ hq
    ⟨⟨⟨p,n,B,A,b,c⟩,a,bounds,t,equationsForOptimalFace_aux_program.short_of hA,
      equationsForOptimalFace_aux_program.boxed_of hb⟩,hA,hb,lo,hi⟩⟩

/-- Lemma E.3. Choose an integral preimage for each unoriented circuit line. -/
def Images {p n : ℕ} (R : Mat ℤ p n) (V : Finset (Vec ℤ n)) :=
  let line := fun x ↦ Submodule.span ℝ ({x} : Set (Vec ℝ p))
  let L := fun v ↦ line (intVec ℝ (R *ᵥ v))
  Set.InjOn L V ∧ (∀ v ∈ V, R *ᵥ v ≠ 0) ∧
    L '' V = (fun f ↦ line (intVec ℝ f)) '' {f | Circuit (columns R) f}

/-- Lemma E.3 (i). In an affine translate of a rational space intersected with
a box, bound the distance in the original coordinates. -/
def AffineSpaceBound {n : ℕ} (m : ℕ) (F : Vec ℝ n → Prop) (x₀ : Vec ℝ n)
    (opt : Vec ℤ n → Prop) :=
  ∀ U, RationalSpace (n := n) U → ∀ a l u,
    (∀ y, F y ↔ y - a ∈ U ∧ RealIntervals l u y) →
    ∃ x, opt x ∧ ∀ i, |(x i : ℝ) - x₀ i| ≤
      (((Module.finrank ℝ U + m - 1) * μ U : ℕ) : ℝ)

/-- Lemma E.3 (ii), equation (E.2). For intervals on the row image, use a separate
bound for each row, taking the maximum over the chosen integral preimages. -/
def RowImageBound {n : ℕ} (m : ℕ) (F : Vec ℝ n → Prop) (x₀ : Vec ℝ n)
    (opt : Vec ℤ n → Prop) :=
  ∀ (p : ℕ) (R : Mat ℤ p n) l u V, (∀ y, F y ↔ RealIntervals l u (realMat R *ᵥ y)) →
    Images R V → ∃ x, opt x ∧ ∀ i, |(realMat R *ᵥ (intVec ℝ x - x₀)) i| ≤
      ((((overQ R).rank + m - 1) * V.sup (fun v ↦ ((R *ᵥ v) i).natAbs) : ℕ) : ℝ)

/-- Lemma E.3 (Proximity in two coordinate systems), parts (i) and (ii).
Every given real minimum has a nearby labelled integer optimum when feasible.
The directional estimate (E.2) uses zero for the empty maximum. -/
theorem proximityInTwoCoordinateSystems :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ) (c : Vec ℚ n) (γ : Vec G n) (r : G)
      (F : Vec ℝ n → Prop) (x₀ : Vec ℝ n), F x₀ →
      (∀ y, F y → ratVec ℝ c ⬝ᵥ x₀ ≤ ratVec ℝ c ⬝ᵥ y) →
      let feasible := fun x ↦ F (intVec ℝ x) ∧ evaluate γ x = r
      let opt := fun x ↦ feasible x ∧ ∀ y, feasible y → evaluate c x ≤ evaluate c y
      (∃ x, feasible x) →
        (AffineSpaceBound (Fintype.card G) F x₀ opt ∧ RowImageBound (Fintype.card G) F x₀ opt) := by
  intro G _ _ n c γ r F x hx hm feasible opt hne
  constructor
  · intro U hu a l u hF
    have h0 := ((hF x).mp hx).1
    refine Distance.proximity γ c r F x hx hm (LinearMap.id (R := ℝ)) hu (fun _ ↦ μ U)
      (fun f hf ↦ ⟨f,1,one_pos,by simp,fun i ↦ ?_⟩) l u ?_ hne
    · have hb := (circuitEntries.1 _ _ hu).2 f hf i
      change |(f i : ℝ)| ≤ _
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast hb
    intro y
    rw [hF]
    apply and_congr_left
    intro _
    change y-a ∈ U ↔ y-x ∈ U
    exact ⟨fun h ↦ by simpa using U.sub_mem h h0,
      fun h ↦ by simpa using U.add_mem h h0⟩
  intro p R l u V hF hV
  let B := fun i ↦ V.sup (fun v ↦ ((R *ᵥ v) i).natAbs)
  have lift (f) (hf : Circuit (columns R) f) :
      ∃ (d : Vec ℤ n) (b : ℝ), 0 < b ∧
        realMat R *ᵥ intVec ℝ d = b • intVec ℝ f ∧ ∀ i, |(realMat R *ᵥ intVec ℝ d) i| ≤ (B i : ℝ) := by
    let line := fun y ↦ Submodule.span ℝ ({y} : Set (Vec ℝ p))
    have he : line (intVec ℝ f) ∈ (fun v ↦ line (intVec ℝ (R *ᵥ v))) '' (V : Set (Vec ℤ n)) := by
      rw [hV.2.2]
      exact ⟨f,hf,rfl⟩
    obtain ⟨v,hv,he⟩ := he
    have hv' : intVec ℝ (R *ᵥ v) ∈ line (intVec ℝ f) := by
      rw [← he]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hv'
    have hb0 : b ≠ 0 := by
      intro hz
      exact hV.2.1 v hv (MinorBounds.realVec_eq_zero.mp (hb.symm.trans (by rw [hz,zero_smul])))
    have heq : realMat R *ᵥ intVec ℝ v = b • intVec ℝ f :=
      (MinorBounds.realVec_mulVec R v).symm.trans hb.symm
    have hvb (i) : |(realMat R *ᵥ intVec ℝ v) i| ≤ (B i : ℝ) := by
      have hb : ((R *ᵥ v) i).natAbs ≤ B i :=
        Finset.le_sup (f := fun z ↦ ((R *ᵥ z) i).natAbs) hv
      rw [show realMat R *ᵥ intVec ℝ v = intVec ℝ (R *ᵥ v) from (MinorBounds.realVec_mulVec R v).symm]
      unfold intVec
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast hb
    rcases lt_or_gt_of_ne hb0 with h | h
    · have hneg : intVec ℝ (-v) = -intVec ℝ v := by ext; simp [intVec]
      exact ⟨-v,-b,neg_pos.mpr h,by rw [hneg,mulVec_neg,heq,neg_smul],
        fun i ↦ by rw [hneg,mulVec_neg,Pi.neg_apply,abs_neg]; exact hvb i⟩
    exact ⟨v,b,h,heq,hvb⟩
  have hb (y) : F y ↔ (realMat R).mulVecLin y - (realMat R).mulVecLin x ∈ columns R ∧
      RealIntervals l u ((realMat R).mulVecLin y) := by
    rw [hF]
    exact ⟨fun h ↦ ⟨⟨y-x,map_sub _ _ _⟩,h⟩,fun h ↦ h.2⟩
  have hr := Distance.proximity γ c r F x hx hm (realMat R).mulVecLin
    (U := columns R) ⟨n,R,rfl⟩ B lift l u hb hne
  rw [Distance.columns_rank] at hr
  exact hr

end GroupOptimization.GroupConstrainedIP
