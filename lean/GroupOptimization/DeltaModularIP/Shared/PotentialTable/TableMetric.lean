import GroupOptimization.DeltaModularIP.Shared.TableCluster.TableCommon
import GroupOptimization.DeltaModularIP.Shared.Wall.Geometry

/-! # Full potential displays with a table of physical and vertex labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E F I V M W : Type} {a z : I → V} {T S : Relations.Rel F V} {U : Relations.Rel F I}
    {d : I → ℕ} {w : Bits F} {u : Bits V} {x : Bits I} {y : Bits (F ⊕ V)}

/-- Keep the physical coordinates and replace potentials by their differences. -/
def emit (F : Type) (a z : I → V) : Bits (F ⊕ V) →ₗ[ZMod 2] Bits (F ⊕ I) where
  toFun t := Sum.elim (phys F V t) (diff (ZMod 2) a z (marks F V t))
  map_add' x y := by ext (i|i) <;> simp
  map_smul' c x := by ext (i|i) <;> simp

variable [Fintype F] [Fintype V]

/-- A table word is an equation, with its physical entries first. -/
def display (a z : I → V) (T : Relations.Rel F V) : Relations.Rel F I := (dual T).map (emit F a z)

def canonical (a z : I → V) (U : Relations.Rel F I) : Relations.Rel F V := dual (U.comap (emit F a z))

def Balanced (a z : I → V) (T : Relations.Rel F V) :=
  ∀ t ∈ T, ∀ u, diff (ZMod 2) a z u = 0 → marks F V t ⬝ᵥ u = 0

end GroupOptimization.DeltaModularIP.Shared.PotentialTable

end

/-! # Dual incidence equations and the original wall coordinates -/


/-! # Pivoting on physical labels and correcting parity at one vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E F I V M W : Type} {a z : I → V} {T S : Relations.Rel F V} {U : Relations.Rel F I}
    {d : I → ℕ} {w : Bits F} {u : Bits V} {x : Bits I} {y : Bits (F ⊕ V)}

open TableEdit

def physical (F V : Type) := Set.range (Sum.inl : F → F ⊕ V)

end GroupOptimization.DeltaModularIP.Shared.PotentialTable

end

/-! # Balanced potential tables and distance between their displays -/

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open Binary Relations Matrix Subdivision

variable {F V I : Type} [Fintype F] [Fintype V]

/-- Balance means that every potential invisible to the display is
orthogonal to all the equations in the table. -/
theorem balanced_iff (a z : I → V) (T : Relations.Rel F V) :
    Balanced a z T ↔ LinearMap.ker (emit F a z) ≤ dual T := by
  constructor
  · intro h x hx
    have zero := LinearMap.mem_ker.mp hx
    have ph : phys F V x = 0 := funext fun i ↦ congrFun zero (.inl i)
    have df : diff (ZMod 2) a z (marks F V x) = 0 :=
      funext fun i ↦ congrFun zero (.inr i)
    refine mem_dual.mpr fun t ht ↦ ?_
    rw [dotProduct,Fintype.sum_sum_type]
    change phys F V t ⬝ᵥ phys F V x + marks F V t ⬝ᵥ marks F V x = 0
    rw [ph,dotProduct_zero,zero_add]
    exact h t ht _ df
  intro sub t ht u hu
  have mem : Sum.elim (0 : Bits F) u ∈ LinearMap.ker (emit F a z) := by
    apply LinearMap.mem_ker.mpr
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact congrFun hu j
  have eq := mem_dual.mp (sub mem) _ ht
  rw [dotProduct,Fintype.sum_sum_type] at eq
  change phys F V t ⬝ᵥ 0 + marks F V t ⬝ᵥ u = 0 at eq
  rwa [dotProduct_zero,zero_add] at eq

theorem uniqueness :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (T : Relations.Rel F V),
      canonical a z (display a z T) = T ↔ Balanced a z T := by
  intro F V I _ _ a z T
  rw [canonical,display,Submodule.comap_map_eq,balanced_iff]
  constructor
  · intro eq
    have same := congrArg dual eq
    rw [dual_dual] at same
    exact le_sup_right.trans_eq same
  intro sub
  rw [sup_eq_left.mpr sub,dual_dual]

theorem stability :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I] (a z : I → V) (T S : Relations.Rel F V),
      distance (display a z T) (display a z S) ≤ distance T S := by
  intro F V I _ _ _ a z T S
  exact (distance_map_le (dual T) (dual S) (emit F a z)).trans_eq (distance_dual T S)

end GroupOptimization.DeltaModularIP.Shared.PotentialTable

/-! # Correcting mark parity at a single vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.PotentialTable

open TableEdit Relations Module Finset
open scoped Classical

theorem parityFix :
    open Matrix Binary Function Cap Saturation in
    open Replication Subdivision in
    ∀ {F V I : Type} [Fintype I] [Fintype V] (o : V) (p : I → F) (f : Chart I (F ⊕ V)),
      Identity (Sum.inl ∘ p) f →
        ∃ g, Identity (Sum.inl ∘ p) g ∧ EvenMarks (LinearMap.range g) ∧
          loss f g ≤ 1 ∧ ∀ x e, e ≠ Sum.inr o → g x e = f x e := by
  intro F V I _ _ o p f id
  let total : Bits I →ₗ[ZMod 2] ZMod 2 :=
    ∑ v : V, (LinearMap.proj (Sum.inr v)).comp f
  let point : Bits (F ⊕ V) := Pi.single (.inr o) 1
  let g := f - total.smulRight point
  have same (x) (e) (ne : e ≠ Sum.inr o) : g x e = f x e := by
    simp [g,point,ne]
  refine ⟨g,fun x i ↦ (same x _ Sum.inl_ne_inr).trans (id x i),?_,?_,same⟩
  · rintro _ ⟨x,rfl⟩
    have eval : total x = ∑ v, f x (.inr v) := by
      unfold total
      rw [LinearMap.sum_apply]
      rfl
    change ∑ v, (f x (.inr v) - (total x • point) (.inr v)) = 0
    rw [sum_sub_distrib,← eval,sum_eq_single_of_mem o (mem_univ _)]
    · simp [point]
    intro v _ ne
    simp [point,ne]
  have sub : LinearMap.range (f - g) ≤ Submodule.span (ZMod 2) {point} := by
    unfold g
    rw [sub_sub_cancel]
    rintro _ ⟨x,rfl⟩
    exact Submodule.smul_mem _ (total x) (Submodule.subset_span (Set.mem_singleton point))
  have nz : point ≠ 0 := by
    intro h
    have := congrFun h (.inr o)
    simp [point] at this
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton nz)

end GroupOptimization.DeltaModularIP.Shared.PotentialTable
