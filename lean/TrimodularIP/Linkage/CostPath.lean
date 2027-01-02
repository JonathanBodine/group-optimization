import TrimodularIP.Linkage.Refine

/-! # A two-segment path of costs with only parallel simultaneous lift ties (§6)

Genericity for position spans and avoidance of ties between arbitrary
distinct lifts are recorded separately. We work in the open cone of
costs positive on every nonzero vector of the zero fiber.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}

def Mix (a b : Form n) (t : ℝ) : Form n := (1-t) • a + t • b

def SimpleTies (W : Finset (Fin n → ℝ)) (f : Form n) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, f x = 0 → f y = 0 → ∃ s : ℝ, y = s • x

def liftTieSet (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (h : LocalData D F γ I) :
    Finset (Fin n → ℝ) :=
  I.biUnion fun i ↦
    let U := ((finite_lifts h i).image realVec).toFinset
    U.offDiag.image (fun a ↦ a.1 - a.2)

theorem mem_liftTieSet (h : LocalData D F γ I) {z : Fin n → ℝ} :
    z ∈ liftTieSet D I h ↔ ∃ i ∈ I, ∃ x ∈ Lifts D I i, ∃ y ∈ Lifts D I i, x ≠ y ∧ z = x - y := by
  simp only [liftTieSet,mem_biUnion,mem_image,mem_offDiag,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨i,hi,⟨x,y⟩,⟨hx,hy,hn⟩,rfl⟩
    exact ⟨i,hi,x,hx,y,hy,hn,rfl⟩
  rintro ⟨i,hi,x,hx,y,hy,hn,rfl⟩
  exact ⟨i,hi,(x,y),⟨hx,hy,hn⟩,rfl⟩

def PositiveOnE (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (c : Form n) : Prop :=
  ∀ x ∈ fiber D I ∅, x ≠ 0 → 0 < c x

omit [Fintype ι] in
theorem PositiveOnE.mix {a b : Form n} (ha : PositiveOnE D I a) (hb : PositiveOnE D I b)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : PositiveOnE D I (Mix a b t) := by
  intro x hx hn
  change 0 < (1-t) * a x + t * b x
  rcases ht.1.eq_or_lt with h|h
  · simpa [← h] using ha x hx hn
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ha x hx hn).le)
    (mul_pos h (hb x hx hn))

/-- The extra hyperplanes at the breakpoint exclude the intersections of
two distinct tie hyperplanes along the segment from a. -/
def tieTests (W : Finset (Fin n → ℝ)) (a : Form n) :=
  (W ×ˢ W).image fun q ↦ a q.1 • q.2 - a q.2 • q.1

theorem simple_segment {W : Finset (Fin n → ℝ)} {a b : Form n}
    (ha : ∀ x ∈ W, a x ≠ 0) (hb : ∀ z ∈ tieTests W a, z ≠ 0 → b z ≠ 0)
    (t : ℝ) : SimpleTies W (Mix a b t) := by
  intro x hx y hy fx fy
  have hn := ha x hx
  change (1-t) * a x + t * b x = 0 at fx
  change (1-t) * a y + t * b y = 0 at fy
  have ht : t ≠ 0 := by rintro rfl; simp [hn] at fx
  have h : a x • y - a y • x = 0 := by
    by_contra h
    apply hb _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩) h
    apply (mul_eq_zero.mp (show t * b (a x • y - a y • x) = 0 from ?_)).resolve_left ht
    simp only [map_sub,map_smul,smul_eq_mul]
    linear_combination a x * fy - a y * fx
  refine ⟨(a x)⁻¹ * a y,?_⟩
  rw [mul_smul,← sub_eq_zero.mp h,inv_smul_smul₀ hn]

open Filter Topology

theorem positive_generic_avoiding (hm : MassRows D F γ) {a : Form n}
    (hg : Generic D a) (ha : PositiveOnE D I a) (V : Finset (Fin n → ℝ)) :
    ∃ b, Generic D b ∧ PositiveOnE D I b ∧ ∀ x ∈ V, x ≠ 0 → b x ≠ 0 := by
  obtain ⟨c,hc,_,hv⟩ := perturb hm a 0 (by simp) V
  have avoid (x : V) : ∀ᶠ t : ℝ in 𝓝[>] 0, x.val ≠ 0 → (c + t • a) x.val ≠ 0 := by
    by_cases hx : x.val = 0
    · simp [hx]
    exact (avoid_change _ (Or.inl (hv _ x.property hx) :
      c x.val ≠ 0 ∨ a x.val ≠ 0)).mono fun _ h _ ↦ h
  obtain ⟨t,⟨ht,hn⟩,hp⟩ := (((hg.change c).and (eventually_all.mpr avoid)).and
    self_mem_nhdsWithin).exists
  refine ⟨_,ht,?_,fun x hx ↦ hn ⟨x,hx⟩⟩
  intro x hx hne
  have h := ha x hx hne
  exact add_pos (h.trans_le (hc x hx.1)) (mul_pos (show 0 < t from hp) h)

/-- Each closed segment stays in the open cost cone. Its endpoints avoid
every tie, and every simultaneous tie lies on a single line of differences. -/
def TieSegment (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (W : Finset (Fin n → ℝ))
    (a b : Form n) : Prop :=
  Generic D a ∧ Generic D b ∧ (∀ x ∈ W, a x ≠ 0 ∧ b x ≠ 0) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, PositiveOnE D I (Mix a b t) ∧ SimpleTies W (Mix a b t)

theorem costPath (hm : MassRows D F γ) (W : Finset (Fin n → ℝ)) (a b : Form n)
    (ga : Generic D a) (gb : Generic D b) (pa : PositiveOnE D I a) (pb : PositiveOnE D I b)
    (ha : ∀ x ∈ W, a x ≠ 0) (hb : ∀ x ∈ W, b x ≠ 0) :
    ∃ c, TieSegment D I W a c ∧ TieSegment D I W c b := by
  obtain ⟨c,gc,pc,hc⟩ := positive_generic_avoiding hm ga pa (W ∪ tieTests W a ∪ tieTests W b)
  have hn (x) (hx : x ∈ W) : c x ≠ 0 :=
    hc x (by simp [hx]) (by rintro rfl; exact ha _ hx (map_zero _))
  refine ⟨c,⟨ga,gc,fun x hx ↦ ⟨ha x hx,hn x hx⟩,fun t ht ↦
    ⟨pa.mix pc ht,simple_segment ha (fun z hz ↦ hc z (by simp [hz])) t⟩⟩,
    gc,gb,fun x hx ↦ ⟨hn x hx,hb x hx⟩,fun t ht ↦ ⟨pc.mix pb ht,?_⟩⟩
  rw [show Mix c b t = Mix b c (1-t) by unfold Mix; rw [sub_sub_cancel,add_comm]]
  exact simple_segment hb (fun z hz ↦ hc z (by simp [hz])) _

/-- Specialization to all pairs of distinct lifts on every unit fiber. -/
theorem liftCostPath (h : LocalData D F γ I) (a b : Form n)
    (ga : Generic D a) (gb : Generic D b) (pa : PositiveOnE D I a) (pb : PositiveOnE D I b)
    (ha : ∀ i ∈ I, Set.InjOn a (Lifts D I i)) (hb : ∀ i ∈ I, Set.InjOn b (Lifts D I i)) :
    ∃ c, TieSegment D I (liftTieSet D I h) a c ∧ TieSegment D I (liftTieSet D I h) c b := by
  apply costPath h.rows _ a b ga gb pa pb
  · intro z hz
    obtain ⟨i,hi,x,hx,y,hy,hn,rfl⟩ := (mem_liftTieSet h).mp hz
    rw [map_sub,sub_ne_zero]
    exact fun he ↦ hn (ha i hi hx hy he)
  intro z hz
  obtain ⟨i,hi,x,hx,y,hy,hn,rfl⟩ := (mem_liftTieSet h).mp hz
  rw [map_sub,sub_ne_zero]
  exact fun he ↦ hn (hb i hi hx hy he)

end GroupOptimization.TrimodularIP.Linkage
