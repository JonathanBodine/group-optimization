import TrimodularIP.Linkage.Refine

/-! # Simultaneously selected pairs and their incident directions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {v e : Fin n → ℝ}

def Corner (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x : Fin n → ℝ) :=
  ∀ y ∈ kernel D I, Below D y x → y = 0

theorem Optimal.corner (ho : Optimal D I c x) (hg : Generic D c) (hx : 0 ≤ realMat D *ᵥ x) :
    Corner D I x := by
  let Z := (I : Set ι) ∪ {i | position D i x = 0}
  have he (y) (hy : Fixed D Z y) : c y = 0 := by
    have hm : y ∈ kernel D I := mem_kernel.mpr fun i hi ↦ hy i (.inl hi)
    have hp := ho.tangent hx hm (fun i hi ↦ (hy i (.inr hi)).ge)
    have hn := ho.tangent hx ((kernel D I).neg_mem hm)
      (fun i hi ↦ by rw [map_neg,hy i (.inr hi),neg_zero])
    rw [map_neg] at hn
    exact le_antisymm (neg_nonneg.mp hn) hp
  intro y hy hz
  exact hg Z he y fun i hi ↦ hi.elim (fun h ↦ mem_kernel.mp hy i h) (hz i)

theorem Best.optimal (hx : Best D I P i x) (h : LocalData D F γ I) :
    Optimal D I P x := by
  intro y hy he
  apply hx.2 y
  refine ⟨hy,fun j hj ↦ ?_⟩
  have hv := mem_kernel.mp he j hj
  rw [mulVec_sub,Pi.sub_apply,sub_eq_zero] at hv
  exact hv.trans ((hx.mem h).2 _ hj)

theorem Best.pair (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I c) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hx : Best D I c i x) (hy : Best D I c j y) : Optimal D I c (x + y) := by
  let p : Bool → ι := fun b ↦ if b then j else i
  let u : Bool → Fin n → ℝ := fun b ↦ if b then y else x
  have hp : LiftFamily D I p u := by
    refine ⟨?_,?_,?_⟩
    · rintro (_|_) <;> simp [p,hi,hj]
    · rintro (_|_) (_|_) <;> simp [p,hne,hne.symm]
    rintro (_|_)
    · exact hx.1
    exact hy.1
  have he : Selected D I p u c := ⟨hp,hf,by rintro (_|_);exact hx.2;exact hy.2⟩
  have hc : (univ.image p).card ≤ 2 := card_image_le.trans (by simp)
  have hm : NoMulti D I (univ.image p) :=
    small hn (by omega) (fun h ↦ by have := h.1;omega)
  simpa [Fintype.sum_bool,u,add_comm] using he.optimal h hm

structure Pair (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n)
    (i j : ι) (x y : Fin n → ℝ) : Prop where
  first : Best D I P i x
  second : Best D I P j y
  corner : Corner D I (x+y)
  optimal : Optimal D I P (x+y)

theorem Pair.swap (h : Pair D I P i j x y) : Pair D I P j i y x :=
  ⟨h.second,h.first,by rw [add_comm];exact h.corner,by rw [add_comm];exact h.optimal⟩

theorem choosePair (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I P) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (hx : Best D I P i x) :
    ∃ y, Pair D I P i j x y := by
  obtain ⟨c,hg,hc,hx',ht⟩ := refineLift h hf hi hx
  obtain ⟨y,hy⟩ := best_exists h hc hj
  have hy' := ht j hj y hy
  refine ⟨y,hx,hy',?_,Best.pair h hn hf hi hj hne hx hy'⟩
  apply (Best.pair h hn hc hi hj hne hx' hy).corner hg
  rw [mulVec_add]
  exact add_nonneg (hx.mem h).1 (hy.mem h).1

end GroupOptimization.TrimodularIP.Linkage
