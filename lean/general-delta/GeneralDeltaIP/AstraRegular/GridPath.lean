import GeneralDeltaIP.AstraRegular.GridDegree

/-! # Constructing a grid along a weighted path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

/-- A representation with each edge multiplied by a nonzero scalar. -/
theorem scaled_grid {E : Type} {n : ℕ} {V : Space 𝕜 E}
    (pot : Bits 𝕜 E → Vertex n → 𝕜)
    (lift : ∀ p : Vertex n → 𝕜, ∃ x ∈ V, pot x = p)
    (edge : ∀ e : Edge n, ∃ (a : E) (b : 𝕜ˣ), ∀ x ∈ V, x a = ↑b * difference 𝕜 n (pot x) e) :
    ScaledMinor V (gradient 𝕜 n) := by
  choose f c hf using edge
  have inj : Injective f := by
    intro e d eq
    apply GridBasis.distinguish (𝕜 := 𝕜)
    intro p
    obtain ⟨x,hx,rfl⟩ := lift p
    have q := (hf e x hx).symm.trans ((congrArg x eq).trans (hf d x hx))
    simpa [(c e).ne_zero,(c d).ne_zero] using (show ↑(c e) * difference 𝕜 n (pot x) e = 0 ↔
      ↑(c d) * difference 𝕜 n (pot x) d = 0 from by rw [q])
  have eq : Replication.copies V f = scale c (gradient 𝕜 n) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨pot x,rfl⟩,funext fun i ↦ (hf i x hx).symm⟩
    rintro ⟨_,⟨p,rfl⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩ := lift p
    exact ⟨x,hx,funext fun i ↦ hf i x hx⟩
  refine ⟨c,?_⟩
  rw [← eq]
  exact (Minor.refl (U := V)).has.read_inj inj


namespace PathGrid


variable {n : ℕ} {E : Type} {V : Space 𝕜 E} {g : Vertex n → E}

def potential (y : Bits 𝕜 (Vertex n)) (v : Vertex n) : 𝕜 :=
  ∑ k : Fin (n+1), if k ≤ v.2 then y (v.1,k) else 0

theorem start_level (y : Bits 𝕜 (Vertex n)) (i : Fin (n+1)) :
    potential y (i,0) = y (i,0) := by
  unfold potential
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp
  intro j _ ne
  exact ite_eq_right (fun h ↦ ne (le_antisymm h (Fin.zero_le _)))

theorem step (y : Bits 𝕜 (Vertex n)) (i : Fin (n+1)) (j : Fin n) :
    potential y (i,j.succ) = potential y (i,j.castSucc) + y (i,j.succ) := by
  have inc (k : Fin (n+1)) :
      (if k ≤ j.succ then y (i,k) else 0) =
      (if k ≤ j.castSucc then y (i,k) else 0) + (if k = j.succ then y (i,k) else 0) := by
    by_cases eq : k = j.succ
    · have lt : j.castSucc < j.succ := Nat.lt_succ_self _
      simp [eq,lt.not_ge]
    have same : k ≤ j.succ ↔ k ≤ j.castSucc := by
      change k.val ≤ j.val + 1 ↔ k.val ≤ j.val
      have : k.val ≠ j.val + 1 := fun h ↦ eq (Fin.ext h)
      omega
    simp [same,eq]
  simp only [potential,inc,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem onto [Fintype 𝕜] : Surjective (potential (𝕜 := 𝕜) (n := n)) := by
  apply Finite.injective_iff_surjective.mp
  intro x y eq
  funext ⟨i,j⟩
  induction j using Fin.induction with
  | zero => rw [← start_level x i,← start_level y i,eq]
  | succ k _ =>
    have same := congrFun eq (i,k.succ)
    rw [step,step,eq] at same
    exact add_left_cancel same

theorem realize [Fintype 𝕜] (inj : Injective g) (basis : IsBasis V (Set.range g)) (q : Bits 𝕜 (Vertex n)) :
    ∃ x ∈ V, potential (x ∘ g) = q := by
  obtain ⟨y,rfl⟩ := onto q
  have full : project V (Set.range g) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact basis.1
  let target (a : Set.range g) := extend g y 0 a.val
  obtain ⟨x,hx,same⟩ := mem_project.mp (show target ∈ project V (Set.range g) from
    full.ge Submodule.mem_top)
  refine ⟨x,hx,congrArg potential (funext fun i ↦ ?_)⟩
  exact (congrFun same ⟨g i,Set.mem_range_self _⟩).trans (inj.extend_apply y 0 i)

/-- Horizontal readings and vertical increments give a scaled grid minor.
The nonzero coefficients of the two endpoints are normalized along the path. -/
theorem minor [Fintype 𝕜] (inj : Injective g) (basis : IsBasis V (Set.range g))
    (horizontal : ∀ i : Fin n, ∃ a b : 𝕜ˣ, ∀ j : Fin (n+1), ∃ e, ∀ x ∈ V,
      x e = potential (x ∘ g) (i.castSucc,j) * ↑a + potential (x ∘ g) (i.succ,j) * ↑b) :
    ScaledMinor V (gradient 𝕜 n) := by
  choose a b hab using horizontal
  let d := Fin.induction (motive := fun _ : Fin (n+1) ↦ 𝕜ˣ) 1
    (fun i c ↦ -(b i) * c / a i)
  have stepD (i : Fin n) : d i.succ = -(b i) * d i.castSucc / a i := by
    simp only [d, Fin.induction_succ]
  let pot (x : Bits 𝕜 E) (v : Vertex n) := ↑(d v.1) * potential (x ∘ g) v
  apply scaled_grid pot
  · intro p
    obtain ⟨x,hx,eq⟩ := realize inj basis (fun v ↦ p v / ↑(d v.1))
    refine ⟨x,hx,funext fun v ↦ ?_⟩
    simp only [pot,eq]
    field_simp
  intro e
  simp only [GridBasis.value]
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · obtain ⟨e,h⟩ := hab i j
    refine ⟨e,a i / d i.castSucc,fun x hx ↦ ?_⟩
    rw [h x hx]
    simp only [GridBasis.start,GridBasis.finish,Sum.elim_inl,pot,stepD,Units.val_div_eq_div_val,
      Units.val_mul,Units.val_neg]
    field_simp
    ring
  refine ⟨g (i,j.succ),-(d i)⁻¹,fun x _ ↦ ?_⟩
  change (x ∘ g) (i,j.succ) = ↑(-(d i)⁻¹ : 𝕜ˣ) * (↑(d i) * potential (x ∘ g) (i,j.castSucc) -
    ↑(d i) * potential (x ∘ g) (i,j.succ))
  rw [step]
  simp only [Units.val_neg,Units.val_inv_eq_inv_val]
  field_simp
  ring

end PathGrid

end

section

namespace PathGrid


variable {n : ℕ} {E : Type} [Fintype E] {V : Space 𝕜 E} {g : Vertex n → E}
    {w : E → Bits 𝕜 E}

theorem pair_sum (y : Bits 𝕜 (Vertex n)) (i : Fin n) (j : Fin (n+1)) (u v : 𝕜) :
    (∑ a : Vertex n, y a * (if a.2 ≤ j then
      (if a.1 = i.castSucc then u else if a.1 = i.succ then v else 0) else 0)) =
      potential y (i.castSucc,j) * u + potential y (i.succ,j) * v := by
  rw [Fintype.sum_prod_type]
  have ne : i.castSucc ≠ i.succ := (show i.castSucc < i.succ from Nat.lt_succ_self _).ne
  have inner (a : Fin (n+1)) :
      (∑ b : Fin (n+1), y (a,b) * (if b ≤ j then
        (if a = i.castSucc then u else if a = i.succ then v else 0) else 0)) =
      (if a = i.castSucc then potential y (a,j) * u else 0) +
      (if a = i.succ then potential y (a,j) * v else 0) := by
    by_cases first : a = i.castSucc
    · simp [potential,first,ne,mul_ite,sum_mul,ite_mul]
    by_cases last : a = i.succ
    · simp [potential,last,ne.symm,mul_ite,sum_mul,ite_mul]
    simp [first,last]
  simp only [inner,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem horizontal (inj : Injective g) (basis : IsBasis V (Set.range g))
    (axes : Axes V (Set.range g) w) (i : Fin n) (j : Fin (n+1)) (e : E) (u v : 𝕜)
    (reading : ∀ a : Vertex n, w (g a) e =
      if a.2 ≤ j then (if a.1 = i.castSucc then u else if a.1 = i.succ then v else 0) else 0)
    (x : Bits 𝕜 E) (hx : x ∈ V) :
    x e = potential (x ∘ g) (i.castSucc,j) * u + potential (x ∘ g) (i.succ,j) * v := by
  have all (B : Set E) (eq : B = Set.range g) : B.toFinset = univ.image g := by
    ext a
    simp [eq]
  have val := congrFun (basis.expand axes hx) e
  rw [all _ rfl,sum_image inj.injOn,Finset.sum_apply] at val
  simp only [Pi.smul_apply,smul_eq_mul,reading] at val
  exact val.trans (pair_sum (x ∘ g) i j u v)

end PathGrid

end

section

theorem pathGrid [Fintype 𝕜] : PathGrid 𝕜 := by
  intro E T _ _ l n U Y F r c w p tab path size excluded
  let level := Fin.castLE size
  let g (a : Vertex n) := r (p a.1,level a.2)
  have pos (a : Vertex n) : (p a.1,level a.2) ∈ levelSet F l :=
    ⟨path.mem a.1,Set.mem_univ _⟩
  have inj : Injective g := by
    intro a b same
    have pair := tab.inj (pos a) (pos b) same
    apply Prod.ext
    · exact path.inj (congrArg Prod.fst pair)
    exact Fin.ext (congrArg (fun q : T × Fin l ↦ q.2.val) pair)
  let B := r '' levelSet F l
  let D := B \ Set.range g
  have sub : Set.range g ⊆ B := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,pos a,rfl⟩
  have rest : B \ D = Set.range g := by
    ext i
    have le : i ∈ Set.range g → i ∈ B := fun h ↦ sub h
    simp only [D,Set.mem_sdiff]
    tauto
  obtain ⟨basis,axes⟩ := tab.axes.retained tab.basis (show D ⊆ B from Set.sdiff_subset)
  change IsBasis (center U D) (B \ D) at basis
  change Axes (center U D) (B \ D) w at axes
  rw [rest] at basis axes
  apply (paddedExclusion n U D excluded).1.1
  apply PathGrid.minor inj basis
  intro i
  obtain ⟨A,mem,pairs⟩ := path.pairs i
  obtain ⟨a,alive,left⟩ := tab.bit _ (path.mem i.castSucc) A mem
  obtain ⟨b,blive,right⟩ := tab.bit _ (path.mem i.succ) A mem
  have na := alive.mpr ((pairs i.castSucc).mpr (.inl rfl))
  have nb := blive.mpr ((pairs i.succ).mpr (.inr rfl))
  refine ⟨Units.mk0 a na,Units.mk0 b nb,?_⟩
  intro j
  refine ⟨c A (level j),PathGrid.horizontal inj basis axes i j _ a b ?_⟩
  rintro ⟨s,k⟩
  have order : level k ≤ level j ↔ k ≤ j := Iff.rfl
  by_cases first : s = i.castSucc
  · subst s
    simpa only [g,order,ite_true] using left (level k) (level j)
  by_cases last : s = i.succ
  · subst s
    simpa only [g,order,ite_eq_right first,ite_true] using right (level k) (level j)
  obtain ⟨v,nz,read⟩ := tab.bit _ (path.mem s) A mem
  have z : v = 0 := not_ne_iff.mp (fun h ↦ (pairs s).mp (nz.mp h) |>.elim first last)
  simp [g,read,z,first,last]

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
