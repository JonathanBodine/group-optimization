import GeneralDeltaIP.Paper5.Real
import GeneralDeltaIP.Paper5.TensorMany

/-! # The multi-prime set-lattice transversal, Theorem 5.7 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℝ}

theorem rationalReward (h : RealReward L F) :
    ∃ f : Finset V → ℚ, Reward L f ∧ ∀ X ∈ L, 0 < F X ↔ 0 < f X := by
  let a (b : Finset V × Finset V) :=
    F (b.1 ∩ b.2) + F (b.1 ∪ b.2) - (F b.1 + F b.2)
  obtain ⟨φ,r⟩ := finiteSigns (L.image F ∪ (L ×ˢ L).image a)
  refine ⟨fun X ↦ φ (F X),
    ⟨h.empty,h.union,h.inter,by rw [h.zero,map_zero],?_⟩,
    fun X m ↦ (r _ (mem_union_left _ (mem_image_of_mem F m))).1⟩
  intro X Y hx hy
  have z := (r (a (X,Y)) (mem_union_right _ (mem_image_of_mem a
    (mem_product.mpr ⟨hx,hy⟩)))).2 (sub_nonneg.mpr (h.sup hx hy))
  simpa only [a,map_sub,map_add,sub_nonneg] using z

theorem realHit {g d : ℕ} :
    ∃ t : ℕ, ∀ {V H : Type} [Fintype V] [DecidableEq V] [AddCommGroup H] [Fintype H]
      {L : Finset (Finset V)} {F : Finset V → ℝ} {f : Finset V → H},
      Fintype.card H ≤ g → RealReward L F → Degree d f →
      (∀ X ∈ L, 0 < F X → f X ≠ f ∅) → Transversal L F t := by
  obtain ⟨t,law⟩ := polynomialHits g d
  refine ⟨t,?_⟩
  intro V H _ _ _ _ L F f size h deg rule
  obtain ⟨u,r,s⟩ := rationalReward h
  obtain ⟨P,small,hit⟩ := law H size r deg (fun X hx e ↦
    le_of_not_gt fun m ↦ rule X hx ((s X hx).mpr m) e)
  exact ⟨P,small,fun X hx m ↦ not_disjoint_iff_nonempty_inter.mp
    fun z ↦ not_le.mpr ((s X hx).mp m) (hit X hx z)⟩

theorem primeTransversal : PrimeTransversal := by
  intro r q d _ prime _
  let : ∀ i, NeZero (q i) := fun i ↦ ⟨(prime i).ne_zero⟩
  let H := (i : Fin r) → ZMod (q i)
  obtain ⟨t,law⟩ := realHit (g := Fintype.card H) (d := univ.sup d)
  refine ⟨t,?_⟩
  intro V _ _ L F f h low rule
  apply law (H := H) (f := fun X i ↦ f i X) le_rfl h
    (multiDegree (f := f) fun i ↦ (low i).1.weaken (le_sup (mem_univ i)))
  intro X hx m e
  obtain ⟨i,hi⟩ := rule X hx m
  exact (low i).2 ((congrFun e i).symm.trans hi)

end GroupOptimization.GeneralDeltaIP.Paper.S5
