import GeneralDeltaIP.Paper3.SparseTransfer

/-!
# Collecting readings over a partition
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

abbrev Word (K I : Type) := I → K

def Even [Fintype V] (A : I → Word K V) := ∀ i, ∑ v, A i v = 0


def restrictions (A : I → Word K V) (X : Set V) (i : I) :=
  restrictCoords K X (A i)


def collect [Fintype V] (A : I → Word K V) (q : V → W) (i : I) (w : W) :=
  ∑ v, if q v = w then A i v else 0


def frame [Fintype V] (A : R → Word K V) : Code K (V ⊕ R) :=
  LinearMap.range ({
    toFun := fun x ↦ Sum.elim x (readings A x)
    map_add' := by intro x y; ext (i|i) <;> simp
    map_smul' := by intro c x; ext (i|i) <;> simp
  } : Word K V →ₗ[K] Word K (V ⊕ R))


theorem collectRows [Fintype V] [Fintype W] (A : I → V → K) (q : V → W) :
    (∀ u, readings (collect A q) u = readings A (u ∘ q)) ∧
    (Even A → Even (collect A q)) := by
  constructor
  · intro u
    funext i
    change collect A q i ⬝ᵥ u = A i ⬝ᵥ (u ∘ q)
    rw [dotProduct,dotProduct]
    simp only [collect,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_eq_single_of_mem (q v) (mem_univ _)]
    · simp
    intro w _ ne
    simp [ne.symm]
  intro even i
  unfold collect
  rw [sum_comm]
  refine Eq.trans ?_ (even i)
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_eq_single_of_mem (q v) (mem_univ _)]
  · simp
  intro w _ ne
  simp [ne.symm]


theorem transfer [Fintype V] [Fintype W] (A : I → V → K) (q : V → W)
    (X : Set V) (fixed : Switch.Fixed q X)
    (ind : LinearIndependent K (restrictions A X)) :
    LinearIndependent K (restrictions (collect A q) (q '' X)) := by
  let j : X → q '' X := fun v ↦ ⟨q v,Set.mem_image_of_mem q v.property⟩
  apply LinearIndependent.of_comp (read K j)
  have eq : read K j ∘ restrictions (collect A q) (q '' X) = restrictions A X := by
    funext i v
    change collect A q i (q v) = A i v
    unfold collect
    rw [sum_eq_single_of_mem v.val (mem_univ _)]
    · simp
    intro u _ ne
    exact ite_eq_right (fun h ↦ ne (fixed _ v.property _ h))
  rwa [eq]


theorem rowMinor [Fintype V] (a z : E → V) (A : I → V → K) (f : J → I)
    (inj : Injective f) : HasMinor (system a z A) (system a z (A ∘ f)) := by
  refine (Grid.readMinor _ _).mpr ⟨∅,Sum.map id f,injective_id.sumMap inj,
    fun _ ↦ Set.notMem_empty _,?_⟩
  ext w
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,_,rfl⟩
    exact ⟨u,by funext k; cases k <;> rfl⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,⟨u,rfl⟩,fun _ h ↦ h.elim,by funext k; cases k <;> rfl⟩



omit [Field K] in
theorem connected {S : Set V} (h : BoxGrid.Tied a b S) (x : V → K)
    (agree : ∀ e, a e ∈ S → b e ∈ S → x (a e) = x (b e)) :
    ∀ u ∈ S, ∀ v ∈ S, x u = x v := by
  intro u hu v hv
  have same := h (fun i ↦ if x i = x v then 1 else 0)
    (fun e ha hb ↦ by rw [agree e ha hb]) u hu v hv
  by_contra ne
  simp [ne] at same

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
