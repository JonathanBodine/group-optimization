import TrimodularIP.Algorithm.Margin
import TrimodularIP.Representatives.Duality

/-!
# Lemma 3.1 · The infinity-distance LP

The description of X is a rational system with designated output coordinates.
Only the rational primal and dual solutions are used to produce a reply.
The far case separates every real point in the projection.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Margin

open Matrix Finset
variable {k m n : ℕ}

/-- A projection of a system of rational linear inequalities. -/
structure Shadow (k : ℕ) where
  n : ℕ
  m : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  b : Query m
  coord : Fin k → Fin n

abbrev realMatrix {ι κ : Type} (A : Matrix ι κ ℚ) := A.map (Rat.castHom ℝ)

theorem cast_product {ι : Type} [Fintype ι] (a b : ι → ℚ) :
    (fun i ↦ (a i : ℝ)) ⬝ᵥ (fun i ↦ (b i : ℝ)) = ((a ⬝ᵥ b : ℚ) : ℝ) := by
  simp [dotProduct]

/-- A nonempty rational system has a rational solution even when its
interior is empty. Apply the nonnegative elimination matrix to a real
witness before using the rational projection equivalence. -/
theorem rational_feasible {A : Matrix (Fin m) (Fin n) ℚ} {b : Query m}
    (x : Point n) (hx : realMatrix A *ᵥ x ≤ liftQ b) :
    ∃ z : Query n, A *ᵥ z ≤ b := by
  obtain ⟨ρ, _, T, ht, hA, proj⟩ := FourierMotzkin.exists_projection A
    (0 : Matrix (Fin m) Unit ℚ) b
  have h : realMatrix T *ᵥ (realMatrix A *ᵥ x) ≤ realMatrix T *ᵥ liftQ b := by
    intro i
    exact dotProduct_le_dotProduct_of_nonneg_left hx (fun j ↦ by
      change 0 ≤ (T i j : ℝ)
      exact_mod_cast ht i j)
  rw [mulVec_mulVec, realMatrix, realMatrix, ← Matrix.map_mul, hA] at h
  have good : 0 ≤ T *ᵥ b := by
    intro i
    have hi := h i
    simp [mulVec, dotProduct, liftQ] at hi
    change 0 ≤ ∑ j, T i j * b j
    exact_mod_cast hi
  simpa using (proj 0).mpr (by simpa using good)

namespace Shadow

variable (P : Shadow k)

def points : Set (Point k) :=
  {w | ∃ x : Point P.n, realMatrix P.A *ᵥ x ≤ liftQ P.b ∧ w = x ∘ P.coord}

def displayed (x : Query P.n) := x ∘ P.coord

theorem rational_mem {x : Query P.n} (h : P.A *ᵥ x ≤ P.b) :
    liftQ (P.displayed x) ∈ P.points := by
  refine ⟨liftQ x,fun i ↦ ?_,rfl⟩
  change (fun j ↦ (P.A i j : ℝ)) ⬝ᵥ (fun j ↦ (x j : ℝ)) ≤ (P.b i : ℝ)
  rw [cast_product]
  exact Rat.cast_le.mpr (h i)

theorem rational_iff : P.points.Nonempty ↔ ∃ x : Query P.n, P.A *ᵥ x ≤ P.b := by
  constructor
  · rintro ⟨_,x,hx,_⟩
    exact rational_feasible x hx
  · rintro ⟨x,hx⟩
    exact ⟨_, P.rational_mem hx⟩

abbrev Rows := Fin P.m ⊕ (Fin k ⊕ Fin k)
abbrev Space := Query P.n × ℚ

/-- The primal constraints A x ≤ b, x∘π − t ≤ y, −x∘π − t ≤ −y. -/
def constraints : P.Space →ₗ[ℚ] (P.Rows → ℚ) :=
  LinearMap.pi fun r ↦ r.elim
    (fun i ↦ (LinearMap.proj i).comp (P.A.mulVecLin.comp (LinearMap.fst ..)))
    (fun s ↦ s.elim
      (fun i ↦ (LinearMap.proj (P.coord i)).comp (LinearMap.fst ..) - LinearMap.snd ..)
      (fun i ↦ -((LinearMap.proj (P.coord i)).comp (LinearMap.fst ..)) - LinearMap.snd ..))

def rhs (y : Query k) : P.Rows → ℚ := Sum.elim P.b (Sum.elim y (-y))

theorem constraints_iff (x : Query P.n) (t : ℚ) (y : Query k) :
    P.constraints (x,t) ≤ P.rhs y ↔
      P.A *ᵥ x ≤ P.b ∧ ∀ i, |P.displayed x i - y i| ≤ t := by
  constructor
  · intro h
    refine ⟨fun i ↦ h (.inl i),fun i ↦ abs_le.mpr ?_⟩
    have hp : P.displayed x i - t ≤ y i := h (.inr (.inl i))
    have hn : -P.displayed x i - t ≤ -y i := h (.inr (.inr i))
    constructor <;> linarith
  · rintro ⟨h,h'⟩ (i | (i|i))
    · exact h i
    · change P.displayed x i - t ≤ y i
      linarith [(abs_le.mp (h' i)).2]
    · change -P.displayed x i - t ≤ -y i
      linarith [(abs_le.mp (h' i)).1]

/-- A rational dual equality is also an identity on real vectors. It
suffices to check its values on the standard basis. -/
theorem real_identity (μ : Query P.m) (a : Query k)
    (hc : ∀ z : Query P.n, μ ⬝ᵥ (P.A *ᵥ z) + a ⬝ᵥ P.displayed z = 0)
    (x : Point P.n) :
    liftQ μ ⬝ᵥ (realMatrix P.A *ᵥ x) + liftQ a ⬝ᵥ (x ∘ P.coord) = 0 := by
  let L : Point P.n →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ liftQ μ ⬝ᵥ (realMatrix P.A *ᵥ v) + liftQ a ⬝ᵥ (v ∘ P.coord)
      map_add' := fun v w ↦ by
        rw [mulVec_add, dotProduct_add,
          show (v + w) ∘ P.coord = v ∘ P.coord + w ∘ P.coord from rfl, dotProduct_add]
        abel
      map_smul' := fun c v ↦ by
        rw [mulVec_smul, dotProduct_smul,
          show (c • v) ∘ P.coord = c • (v ∘ P.coord) from rfl, dotProduct_smul,
          RingHom.id_apply, smul_add] }
  have vanishes (z : Query P.n) : L (liftQ z) = 0 := by
    have hz : realMatrix P.A *ᵥ liftQ z = liftQ (P.A *ᵥ z) :=
      funext fun i ↦ cast_product (P.A i) z
    change liftQ μ ⬝ᵥ (realMatrix P.A *ᵥ liftQ z) + liftQ a ⬝ᵥ (liftQ z ∘ P.coord) = 0
    rw [hz, show liftQ z ∘ P.coord = liftQ (P.displayed z) from rfl]
    unfold liftQ
    rw [cast_product, cast_product, ← Rat.cast_add, hc, Rat.cast_zero]
  have hL : L = 0 := by
    apply (Pi.basisFun ℝ (Fin P.n)).ext
    intro i
    rw [Pi.basisFun_apply, LinearMap.zero_apply]
    have he : liftQ (Pi.single i 1) = Pi.single i 1 := by
      ext j
      by_cases h : j = i <;> simp [liftQ, h]
    rw [← he]
    exact vanishes _
  exact show L x = 0 by rw [hL, LinearMap.zero_apply]

/-- A primal point and multipliers for the distance LP. -/
structure Certificate (y : Query k) where
  x : Query P.n
  t : ℚ
  μ : Query P.m
  alpha : Query k
  beta : Query k
  feasible : P.A *ᵥ x ≤ P.b
  close : ∀ i, |P.displayed x i - y i| ≤ t
  nonneg : 0 ≤ μ
  pos : 0 ≤ alpha
  neg : 0 ≤ beta
  normalized : ∑ i, (alpha i + beta i) = 1
  identity : ∀ z, μ ⬝ᵥ (P.A *ᵥ z) + (alpha - beta) ⬝ᵥ P.displayed z = 0
  optimal : -t = μ ⬝ᵥ P.b + (alpha - beta) ⬝ᵥ y

/-- A nonempty rational LP admits rational optimal primal and dual data.
The free t coordinate gives the normalization of the multipliers. -/
theorem certificate_exists (hk : 0 < k) (hne : P.points.Nonempty)
    (y : Query k) : Nonempty (P.Certificate y) := by
  obtain ⟨v,hv⟩ := P.rational_iff.mp hne
  have feasible : ∃ z, P.constraints z ≤ P.rhs y :=
    ⟨(v,∑ i, |P.displayed v i - y i|), (P.constraints_iff ..).mpr
      ⟨hv,fun i ↦ single_le_sum (f := fun j ↦ |P.displayed v j - y j|)
          (fun j _ ↦ abs_nonneg _) (mem_univ i)⟩⟩
  have bounded : ∃ B : ℚ, ∀ z : P.Space, P.constraints z ≤ P.rhs y → -z.2 ≤ B := by
    refine ⟨0,?_⟩
    rintro ⟨z,t⟩ h
    exact neg_nonpos.mpr ((abs_nonneg _).trans
      (((P.constraints_iff z t y).mp h).2 ⟨0,hk⟩))
  obtain ⟨⟨x,t⟩,d,hx,hd,he,hopt,_⟩ := finiteLPDuality P.constraints (P.rhs y)
    (-(LinearMap.snd ..)) feasible bounded
  let μ : Query P.m := fun i ↦ d (.inl i)
  let α : Query k := fun i ↦ d (.inr (.inl i))
  let β : Query k := fun i ↦ d (.inr (.inr i))
  obtain ⟨h1,h2⟩ := (P.constraints_iff x t y).mp hx
  refine ⟨⟨x,t,μ,α,β,h1,h2,fun i ↦ hd (.inl i),fun i ↦ hd (.inr (.inl i)),
    fun i ↦ hd (.inr (.inr i)),?_,?_,?_⟩⟩
  · have ht := he (0,1)
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type] at ht
    change μ ⬝ᵥ (P.A *ᵥ 0) + ((∑ i, α i * ((0 : Query P.n) (P.coord i) - 1)) +
      ∑ i, β i * (-(0 : Query P.n) (P.coord i) - 1)) = -1 at ht
    simp [sum_neg_distrib] at ht
    rw [sum_add_distrib]
    linarith
  · intro z
    have h := he (z,0)
    rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type] at h
    change μ ⬝ᵥ (P.A *ᵥ z) + ((∑ i, α i * (P.displayed z i - 0)) +
      ∑ i, β i * (-P.displayed z i - 0)) = -0 at h
    rw [sub_dotProduct,sub_eq_add_neg]
    simpa [dotProduct,sum_neg_distrib] using h
  · rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type] at hopt
    change -t = μ ⬝ᵥ P.b + (α ⬝ᵥ y + β ⬝ᵥ (-y)) at hopt
    rwa [sub_dotProduct,sub_eq_add_neg,← dotProduct_neg]

namespace Certificate

variable {P : Shadow k} {y : Query k} (c : P.Certificate y)

/-- Use the optimal displayed point or the difference of the two sets
of nonnegative multipliers, exactly as in the two branches in Lemma 3.1. -/
def reply : Projection k :=
  if c.t ≤ eps k then .near (P.displayed c.x) else .far (c.alpha - c.beta)

theorem unit : unitCut (c.alpha - c.beta) := by
  intro i
  have total := c.normalized
  have h : c.alpha i + c.beta i ≤ 1 := by
    rw [← total]
    exact single_le_sum (f := fun j ↦ c.alpha j + c.beta j)
      (fun j _ ↦ add_nonneg (c.pos j) (c.neg j)) (mem_univ i)
  have hp : 0 ≤ c.alpha i := c.pos i
  have hn : 0 ≤ c.beta i := c.neg i
  have : |c.alpha i - c.beta i| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  rw [Pi.sub_apply]
  exact_mod_cast this

theorem separates {w : Point k} (hw : w ∈ P.points) :
    (c.t : ℝ) ≤ product (c.alpha - c.beta) w y := by
  obtain ⟨x,hx,rfl⟩ := hw
  have hμ : 0 ≤ liftQ c.μ := fun i ↦ by
    change (0 : ℝ) ≤ (c.μ i : ℝ)
    exact_mod_cast (show 0 ≤ c.μ i from c.nonneg i)
  have h1 := dotProduct_le_dotProduct_of_nonneg_left hx hμ
  have h2 := P.real_identity c.μ _ c.identity x
  have h3 : -(c.t : ℝ) = liftQ c.μ ⬝ᵥ liftQ P.b +
      liftQ (c.alpha - c.beta) ⬝ᵥ liftQ y := by
    unfold liftQ
    rw [cast_product,cast_product,← Rat.cast_add,← c.optimal,Rat.cast_neg]
  change (c.t : ℝ) ≤ liftQ (c.alpha - c.beta) ⬝ᵥ ((x ∘ P.coord) - liftQ y)
  rw [dotProduct_sub]
  linarith

theorem valid : Projection.ValidFor P.points y c.reply := by
  unfold reply
  split
  · exact ⟨P.rational_mem c.feasible, fun i ↦ (c.close i).trans (by assumption)⟩
  · rename_i h
    exact ⟨c.unit,fun w hw ↦ lt_of_lt_of_le (Rat.cast_lt.mpr (lt_of_not_ge h)) (c.separates hw)⟩

end Certificate

/-- The geometric and query-complexity part of Lemma 3.1 for an explicit
LP. A rational primal/dual solver may return any optimal certificates.
On a nonempty positive-dimensional instance, the returned search either
halts with a valid answer or certifies emptiness of the unknown target. -/
theorem distance_search (hk : 0 < k) (box : ∀ w ∈ P.points, cube w)
    {S : Set (Point k)} (sub : S ⊆ P.points) {α : Type} {accept : α → Prop}
    (solver : ∀ y : Query k, P.Certificate y)
    (oracle : Query k → Reply k α)
    (ho : ∀ u, liftQ u ∈ P.points → Valid S accept u (1 / 2) (oracle u)) :
    match walk (ask (fun y ↦ (solver y).reply) oracle) (32 * k^4 + 1) 0 with
    | some b => accept b
    | none => S = ∅ :=
  projectedSearch hk box sub (fun y _ ↦ (solver y).valid) ho

end Shadow

end GroupOptimization.TrimodularIP.Margin
