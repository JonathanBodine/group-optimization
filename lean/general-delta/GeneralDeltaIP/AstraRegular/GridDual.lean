import GeneralDeltaIP.AstraRegular.GridCode

/-! # Oriented face boundaries and the two polarities of grid minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix Replication
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

namespace Faces


variable {I J : Type} [Fintype I] [DecidableEq J]

def scatter (f : I → J) : (I → 𝕜) →ₗ[𝕜] (J → 𝕜) :=
  ∑ i, (LinearMap.proj i).smulRight (Pi.single (f i) 1)

theorem at_image {f : I → J} (inj : Injective f) (x : I → 𝕜) (i : I) :
    scatter f x (f i) = x i := by
  rw [scatter,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro k _ ne
  simp [show f i ≠ f k from fun eq ↦ ne (inj eq.symm)]

theorem off_image {f : I → J} {j : J} (away : ∀ i, f i ≠ j) (x : I → 𝕜) :
    scatter f x j = 0 := by
  simp [scatter,LinearMap.sum_apply,Finset.sum_apply,Ne.symm (away _)]

theorem dot [Fintype J] (f : I → J) (x : I → 𝕜) (y : J → 𝕜) :
    y ⬝ᵥ scatter f x = ∑ i, x i * y (f i) := by
  simp [scatter,LinearMap.sum_apply,dotProduct_sum,dotProduct_smul,dotProduct_single]

variable {n : ℕ}

abbrev Face (n : ℕ) := Fin n × Fin n

def bottom (x : Face n) : Edge n := .inl (x.1,x.2.castSucc)
def top (x : Face n) : Edge n := .inl (x.1,x.2.succ)
def left (x : Face n) : Edge n := .inr (x.1.castSucc,x.2)
def right (x : Face n) : Edge n := .inr (x.1.succ,x.2)

theorem bottom_inj : Injective (bottom (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [bottom]

theorem top_inj : Injective (top (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [top]

theorem left_inj : Injective (left (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [left]

theorem right_inj : Injective (right (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [right]

def cycle (n : ℕ) : (Face n → 𝕜) →ₗ[𝕜] (Edge n → 𝕜) :=
  scatter bottom - scatter top - scatter left + scatter right

theorem perpendicular : LinearMap.range (cycle (𝕜 := 𝕜) n) ≤ dual (gradient 𝕜 n) := by
  rintro _ ⟨x,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨y,rfl⟩
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,dotProduct_add,dotProduct_sub,dot,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ _
  simp [bottom,top,left,right,difference]
  ring

def across : Edge n → Edge (n+1)
  | .inl (i,j) => right (i.castSucc,j)
  | .inr (i,j) => top (i,j.castSucc)

theorem across_inj : Injective (across (n := n)) := by
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;> simp [across,right,top]

def sign : Edge n → 𝕜ˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

theorem value (x : Face (n+1) → 𝕜) (e : Edge n) :
    cycle (n+1) x (across e) = ↑(sign (𝕜 := 𝕜) e) * difference 𝕜 n x e := by
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply]
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · let a := across (Sum.inl (i,j))
    have zero₁ : scatter bottom x a = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have zero₂ : scatter top x a = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have l : scatter left x a = x (i.succ,j) := at_image left_inj x (i.succ,j)
    have r : scatter right x a = x (i.castSucc,j) := at_image right_inj x (i.castSucc,j)
    rw [zero₁,zero₂,l,r]
    simp [sign,difference,sub_eq_add_neg,add_comm]
  let a := across (Sum.inr (i,j))
  have zero₁ : scatter left x a = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have zero₂ : scatter right x a = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have b : scatter bottom x a = x (i,j.succ) := at_image bottom_inj x (i,j.succ)
  have t : scatter top x a = x (i,j.castSucc) := at_image top_inj x (i,j.castSucc)
  rw [zero₁,zero₂,b,t,sub_zero,add_zero]
  simp [sign,difference]

theorem first (x : Face (n+1) → 𝕜) :
    cycle (n+1) x (bottom (0,0)) = x (0,0) := by
  have zero₁ : scatter top x (bottom (0,0)) = 0 := off_image (by simp [top,bottom]) x
  have zero₂ : scatter left x (bottom (0,0)) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have zero₃ : scatter right x (bottom (0,0)) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,
    at_image bottom_inj,zero₁,zero₂,zero₃,sub_zero,add_zero]

end Faces

end

section

namespace Faces

variable {n : ℕ}

theorem constant {x : Vertex n → 𝕜} (zero : difference 𝕜 n x = 0) (i j : Fin (n+1)) :
    x (i,j) = x (0,0) := by
  have along : x (i,j) = x (0,j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have eq : x (k.castSucc,j) - x (k.succ,j) = 0 := congrFun zero (.inl (k,j))
      exact (sub_eq_zero.mp eq).symm.trans ih
  refine along.trans ?_
  clear along
  induction j using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have eq : x (0,k.castSucc) - x (0,k.succ) = 0 := congrFun zero (.inr (0,k))
    exact (sub_eq_zero.mp eq).symm.trans ih

theorem nullity (n : ℕ) : finrank 𝕜 (LinearMap.ker (difference 𝕜 n)) ≤ 1 := by
  let t : Vertex n → 𝕜 := fun _ ↦ 1
  have sub : LinearMap.ker (difference 𝕜 n) ≤ Submodule.span 𝕜 {t} := by
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x (0,0),?_⟩
    funext ⟨i,j⟩
    simpa [t] using (constant (LinearMap.mem_ker.mp hx) i j).symm
  have ne : t ≠ 0 := fun eq ↦ one_ne_zero (congrFun eq (0,0))
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton ne)

theorem cycle_inj (n : ℕ) : Injective (cycle (𝕜 := 𝕜) (n+1)) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have zero := LinearMap.mem_ker.mp hx
  have flat : difference 𝕜 n x = 0 := funext fun e ↦
    (mul_eq_zero.mp ((value x e).symm.trans (congrFun zero (across e)))).resolve_left
      (sign (𝕜 := 𝕜) e).ne_zero
  have base : x (0,0) = 0 := (first x).symm.trans (congrFun zero _)
  change x = 0
  exact funext fun ⟨i,j⟩ ↦ (constant flat i j).trans base

theorem basis (n : ℕ) : LinearMap.range (cycle (n+1)) = dual (gradient 𝕜 (n+1)) := by
  apply Submodule.eq_of_le_of_finrank_le perpendicular
  have rank := (difference 𝕜 (n+1)).finrank_range_add_finrank_ker
  rw [finrank_pi] at rank
  have ker := nullity (𝕜 := 𝕜) (n+1)
  have duality := finrank_add_finrank_dual (gradient 𝕜 (n+1))
  have sizes : Fintype.card (Edge (n+1)) + 1 =
      Fintype.card (Vertex (n+1)) + Fintype.card (Face (n+1)) := by
    simp only [Edge,Vertex,Face,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [LinearMap.finrank_range_of_inj (cycle_inj (𝕜 := 𝕜) n),finrank_pi]
  unfold gradient at duality ⊢
  omega

end Faces

theorem dualGrid : DualGrid 𝕜 := by
  intro n
  have eq : Replication.copies (dual (gradient 𝕜 (n+1))) Faces.across = scale Faces.sign (gradient 𝕜 n) := by
    rw [← Faces.basis]
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨_,⟨y,rfl⟩,funext fun e ↦ (Faces.value y e).symm⟩
    rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,⟨y,rfl⟩,funext fun e ↦ Faces.value y e⟩
  refine ⟨Faces.sign,?_⟩
  rw [← eq]
  exact Minor.refl.has.read_inj Faces.across_inj

end

section

theorem gradient_minor {m n : ℕ} (le : m ≤ n) : HasMinor (gradient 𝕜 n) (gradient 𝕜 m) := by
  let a := Fin.castLE le
  let b := Fin.castLE (Nat.succ_le_succ le)
  have ia : Injective a := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n)) eq)
  have ib : Injective b := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n+1)) eq)
  let v : Vertex m → Vertex n := Prod.map b b
  let f : Edge m → Edge n := Sum.map (Prod.map a b) (Prod.map b a)
  have iv : Injective v := ib.prodMap ib
  have inj : Injective f := (ia.prodMap ib).sumMap (ib.prodMap ia)
  have read_edge (p : Vertex n → 𝕜) :
      read 𝕜 f (difference 𝕜 n p) = difference 𝕜 m (p ∘ v) := by
    funext i
    cases i <;> rfl
  have eq : Replication.copies (gradient 𝕜 n) f = gradient 𝕜 m := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨_,(read_edge p).symm⟩
    rintro ⟨p,rfl⟩
    have ext : extend v p 0 ∘ v = p := funext (iv.extend_apply p 0)
    exact ⟨_,⟨extend v p 0,rfl⟩,by rw [read_edge,ext]⟩
  rw [← eq]
  exact (Minor.refl (U := gradient 𝕜 n)).has.read_inj inj

theorem bothPolarities_of_dual (h : DualGrid 𝕜) : BothPolarities 𝕜 := by
  intro E _ n U excluded
  refine ⟨fun g ↦ excluded (g.trans (ScaledMinor.of_has (gradient_minor (Nat.le_succ n)))),?_⟩
  intro g
  have opp := g.dual
  rw [dual_dual] at opp
  exact excluded (opp.trans (h n))

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
