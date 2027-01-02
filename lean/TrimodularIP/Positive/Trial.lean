import TrimodularIP.Positive.OneVertex

/-!
# A tangent trial with a designated set of active leaves

A trial retains one or two anchors A and examines a set J of other
sites. The support restrictions are applied before forming the
tangent cone.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {P : Set ι} {d : ℤ} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ : ℝ}

def region (S : Set ι) (I A J : Finset ι) :=
  {i | i ∈ S ∧ (i ∈ I → i ∈ A ∪ J)}

structure Trial (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
    (j : κ) (v : Fin n → ℝ) (d : ℤ) (S : Set ι) (I A J : Finset ι) : Prop where
  data : Local D F γ j S I
  anchor : A ⊆ I
  leaves : J ⊆ I
  disjoint : Disjoint A J
  base : On D (region S I A J) v
  zero : ∀ i ∈ J, (realMat D *ᵥ v) i = 0
  chart : Chart D F γ v d

theorem Trial.display (h : Trial D F γ j v d S I A J) :
    Display D F j v (region S I A J) A J := by
  refine ⟨h.base,h.zero,fun x hx ↦ ?_⟩
  have hw : Within (region S I A J) S I (A ∪ J) :=
    ⟨fun _ hi ↦ hi.1,fun _ hi hi' ↦ hi'.2 hi⟩
  rw [h.data.eq x (hx.mono hw.1),← hw.sum (union_subset h.anchor h.leaves) hx,
    sumAt,sumAt,sumAt,sum_union h.disjoint,add_comm]

structure Step (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v : Fin n → ℝ) (S : Set ι) (y : Fin n → ℝ) (u : ι ⊕ κ → ℤ) : Prop where
  onFace : On D S y
  circuit : Circuit (T D F v).range u
  eq : T D F v y = realVec u
  nonneg : 0 ≤ u

def active (D : Matrix ι (Fin n) ℤ) (J : Finset ι) (y : Fin n → ℝ) :=
  J.filter fun i ↦ (realMat D *ᵥ y) i ≠ 0


theorem Trial.reads (h : Trial D F γ j v d S I A J)
    (hs : Step D F v (region S I A J) y u) {i : ι} (hi : i ∈ active D J y) :
    (realMat D *ᵥ y) i = 1 := by
  obtain ⟨hi,hne⟩ := mem_filter.mp hi
  have he : (realMat D *ᵥ y) i = (u (.inl i):ℝ) :=
    (T_old (h.zero i hi)).symm.trans (congrFun hs.eq _)
  rw [he,Int.cast_ne_zero] at hne
  have hl : 0 ≤ u (.inl i) := hs.nonneg _
  have hb := abs_le.mp (h.chart.unit.unit _ hs.circuit (.inl i))
  rw [he, show u (.inl i) = 1 by omega, Int.cast_one]

theorem Trial.count (h : Trial D F γ j v d S I A J)
    (hs : Step D F v (region S I A J) y u) :
    sumAt D J y = ((active D J y).card:ℝ) := by
  have he : sumAt D (active D J y) y = sumAt D J y :=
    sum_subset (filter_subset _ _) fun i hi hn ↦ not_ne_iff.mp fun e ↦ hn (mem_filter.mpr ⟨hi,e⟩)
  rw [← he,sumAt,sum_congr rfl (fun i hi ↦ h.reads hs hi)]
  simp

theorem Trial.visible (h : Trial D F γ j v d S I A J)
    (hs : Step D F v (region S I A J) y u) :
    Within (supp D v ∪ (supp D y \ supp D v)) S I (A ∪ active D J y) := by
  constructor
  · rintro i (hi|hi)
    · exact (h.base hi).1
    · exact (hs.onFace hi.1).1
  intro i hi he
  rcases he with he|he
  · rcases mem_union.mp ((h.base he).2 hi) with e|e
    · exact mem_union_left _ e
    exact False.elim (he (h.zero i e))
  rcases mem_union.mp ((hs.onFace he.1).2 hi) with e|e
  · exact mem_union_left _ e
  exact mem_union_right _ (mem_filter.mpr ⟨e,he.1⟩)

omit [Fintype ι] in
theorem On.add_smul (hv : On D P v) (hy : On D P y) (t : ℝ) :
    On D P (v + t • y) := by
  intro i hi
  by_contra hn
  exact hi (by simp [mulVec_add,mulVec_smul,hv.off hn,hy.off hn])

theorem Trial.patch (h : Trial D F γ j v d S I A J)
    (hc : Context D F γ j S I L ℓ δ) (hs : Step D F v (region S I A J) y u)
    {b : ℝ} (hb : b < 1/12)
    (hfee : fee ℓ (supp D v) + oldLoss D κ v ℓ ⬝ᵥ T D F v y +
      (A ∪ active D J y).card * δ ≤ b) :
    ∃ P, On D P v ∧ On D P y ∧ Within P S I (A ∪ active D J y) ∧
      fee ℓ P ≤ b ∧ Patch D F γ j P (A ∪ active D J y) := by
  have hu := union_subset h.anchor ((filter_subset _ _).trans h.leaves :
    active D J y ⊆ I)
  have he := (fee_union hc.loss.nonneg (supp D v) (supp D y \ supp D v)).trans
    (add_le_add le_rfl (hc.loss.direction hs.nonneg hs.eq))
  have he' := (add_le_add he (le_refl (((A ∪ active D J y).card:ℝ) * δ))).trans hfee
  obtain ⟨P,hp,hw,hf,hpatch⟩ := hc.patch hu (h.visible hs) (he'.trans_lt hb)
  refine ⟨P,fun _ hi ↦ hp (Or.inl hi),?_,hw,hf.trans he',hpatch⟩
  intro i hi
  by_cases e : i ∈ supp D v
  · exact hp (Or.inl e)
  exact hp (Or.inr ⟨hi,e⟩)

end GroupOptimization.TrimodularIP.Positive
