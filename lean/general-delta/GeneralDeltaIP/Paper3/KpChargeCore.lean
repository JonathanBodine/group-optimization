import GeneralDeltaIP.Paper3.KpChargeReduce

/-!
# A local response on a section and its implementation by physical pins
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} {k : ℕ} {X : Space E} {A D : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R T Y : Set M} {i : E} {w : Bits E}

def ordinary (R : Set M) (f : Bits E →ₗ[ZMod 2] Bits M) :
    Bits E →ₗ[ZMod 2] Bits (M ⊕ E) where
  toFun w := Sum.elim (R.indicator (f w)) 0
  map_add' x y := by
    funext a
    rcases a with a|a
    · by_cases ha : a ∈ R <;> simp [ha]
    simp
  map_smul' b x := by
    funext a
    rcases a with a|a
    · by_cases ha : a ∈ R <;> simp [ha]
    simp

theorem ordinary_eq (w : Bits E) :
    ordinary R f w = Sum.elim (R.indicator (f w)) 0 := rfl

theorem ordinary_support (hw : w ∈ privateSpace X t i) :
    support (ordinary R f w) ⊆ (Sum.inl '' sees X t f R i ∪ {Sum.inr i}) := by
  rintro (a|e) nz
  · change R.indicator (f w) a ≠ 0 at nz
    have ar := Set.support_indicator_subset nz
    rw [Set.indicator_of_mem ar] at nz
    exact .inl ⟨a,⟨⟨_,⟨_,hw,rfl⟩,nz⟩,ar⟩,rfl⟩
  exact (nz rfl).elim

theorem single_support {a : E} (ha : a ∈ A) : support (Pi.single a 1 : Bits E) ⊆ A := by
  intro j hj
  by_cases eq : j = a
  · exact eq.symm ▸ ha
  exact (hj (by simp [eq])).elim

variable [Fintype E] [Fintype M]

theorem ordinary_dot (vis : Visible X t f g R Y) {p : Bits M} (zero : Set.EqOn p 0 Y)
    (v : Bits E) (hw : w ∈ X) :
    ordinary R f w ⬝ᵥ Sum.elim p v = f w ⬝ᵥ p + g w ⬝ᵥ (0 : Bits (Fin k)) := by
  rw [dotProduct_zero,add_zero,ordinary_eq,dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inr,Sum.elim_inl,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ R
  · rw [Set.indicator_of_mem ha]
  rw [Set.indicator_of_notMem ha,zero_mul]
  by_cases nz : f w a ≠ 0
  · rw [zero ((vis.live _ hw nz).resolve_left ha),Pi.zero_apply,mul_zero]
  rw [not_ne_iff.mp nz,zero_mul]

/-- A local response on the section A, with clean witnesses at arbitrary
hub prices. Only the forward price test on individual labels is needed. -/
structure Core (X : Space E) (A : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (i : E) (T : Set M) where
  pins : Set E
  inside : pins ⊆ A
  resp : Bits E →ₗ[ZMod 2] Bits (M ⊕ E)
  support : ∀ w, Function.support (resp w) ⊆ (Sum.inl '' T ∪ {Sum.inr i})
  kills : ∀ e ∈ pins, resp (Pi.single e 1) = 0
  read : ∀ p : Bits M, Set.EqOn p 0 Y → ∀ x : Bits E, Traced X f g x p 0 →
    (∀ e ∈ pins, x e = 0) →
    ∃ v : Bits E, ∀ e ∈ A, x e = resp (Pi.single e 1) ⬝ᵥ Sum.elim p v
  conserve : ∀ w ∈ X, resp w = ordinary R f w
  graph : (T.Nontrivial ∧
      ∃ j : M → E, (∀ a ∈ T, j a ∈ A ∧
        resp (Pi.single (j a) 1) = Relations.pair (.inl a) (.inr i)) ∧
        ∀ p u x, Traced X f g x p u → (∀ e ∈ pins, x e = 0) →
          ∃ c : ZMod 2, ∀ a ∈ T, x (j a) = p a + c) ∨
    ((∀ w, resp w (.inr i) = 0) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        T = {a,b} ∧ ∃ e ∈ A,
          resp (Pi.single e 1) = Relations.pair (.inl a) (.inl b) ∧
          ∀ p u x, Traced X f g x p u → (∀ e ∈ pins, x e = 0) →
            x e = p a + p b)

theorem Core.realize (c : Core X A f g R Y i T) {p : Bits M} {x : Bits E}
    (zero : Set.EqOn p 0 Y) (tr : Traced X f g x p 0) (off : ∀ e ∈ c.pins, x e = 0) :
    ∃ v : Bits E, ∀ w, Function.support w ⊆ A → w ⬝ᵥ x = c.resp w ⬝ᵥ Sum.elim p v := by
  obtain ⟨v,read⟩ := c.read p zero x tr off
  refine ⟨v,?_⟩
  intro w hw
  have form : w = ∑ e, w e • (Pi.single e 1 : Bits E) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = ∑ e, (w e • (Pi.single e 1 : Bits E)) ⬝ᵥ x := by rw [← sum_dotProduct,← form]
    _ = ∑ e, c.resp (w e • Pi.single e 1) ⬝ᵥ Sum.elim p v := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases nz : w e ≠ 0
      · rw [smul_dotProduct,single_dotProduct,one_mul,map_smul,smul_dotProduct,read e (hw nz)]
      simp [not_ne_iff.mp nz]
    _ = _ := by rw [← sum_dotProduct,← map_sum,← form]

def Core.choice (vis : Visible X t f g R Y)
    (c : Core (privateSpace X t i) (t ⁻¹' {i}) f g R Y i (sees X t f R i)) :
    Choice X t f g R Y i where
  pins := c.pins
  inside := c.inside
  resp := c.resp
  support := c.support
  conserve := c.conserve
  graph := c.graph
  free := by
    intro p zero x
    constructor
    · exact fun h ↦ c.realize zero h.1 h.2
    rintro ⟨v,read⟩
    constructor
    · intro w hw
      rw [read _ (Section.mem.mp hw).2,c.conserve _ hw,ordinary_dot vis zero v (Section.mem.mp hw).1]
    intro e he
    have hit := read _ (single_support (c.inside he))
    rwa [single_dotProduct,one_mul,c.kills e he,zero_dotProduct] at hit

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
