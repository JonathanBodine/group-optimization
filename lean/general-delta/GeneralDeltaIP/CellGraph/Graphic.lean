import GeneralDeltaChallenges.CellEdges
import GeneralDeltaIP.Triangular.Pairing
import GeneralDeltaIP.Regularity.Closure
import GroupOptimization.TU.NetworkMatrices

/-! # Regularity of binary edge kernels

Orient each edge, adding one root for singleton supports and a root loop
for the zero column. Deleting the root row gives a totally unimodular
lift of the equations, so their binary kernel is regular by duality.
-/

namespace GroupOptimization.GeneralDeltaIP.Pair

open Binary Matrix Function Polyhedra
open scoped Classical

private theorem realize {V : Type} [Fintype V] {n : ℕ} (e : Fin n ≃ V)
    (x : V → ZMod 2) (h : Nat.card (support x) ≤ 2) :
    ∃ a b : Fin (n+1), ∀ j : Fin n,
      (((if b = j.succ then 1 else 0) - (if a = j.succ then 1 else 0) : ℤ) : ZMod 2) =
        x (e j) := by
  rw [Nat.card_coe_set_eq] at h
  have read (j) : x j = if j ∈ support x then 1 else 0 := by
    have binary : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    by_cases hz : x j = 0
    · simp [support,hz]
    simp [support,binary _ hz]
  have one : (-1 : ZMod 2) = 1 := by decide
  interval_cases hcard : (support x).ncard
  · refine ⟨0,0,fun j ↦ ?_⟩
    rw [read, ((Set.ncard_eq_zero).mp hcard)]
    simp
  · obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨0,(e.symm u).succ,fun j ↦ ?_⟩
    rw [read,hu]
    simp [Ne.symm (Fin.succ_ne_zero j),Equiv.symm_apply_eq]
    rw [show u = e j ↔ e j = u from eq_comm]
  obtain ⟨u,v,ne,hu⟩ := Set.ncard_eq_two.mp hcard
  refine ⟨(e.symm v).succ,(e.symm u).succ,fun j ↦ ?_⟩
  rw [read,hu]
  by_cases a : u = e j
  · have b : v ≠ e j := by rw [← a]; exact ne.symm
    simp [Equiv.symm_apply_eq,a,b]
  by_cases b : v = e j
  · simp [Equiv.symm_apply_eq,a,b,one]
  simp [Equiv.symm_apply_eq,a,b,Ne.symm a,Ne.symm b]

theorem graphicKernel : GraphicKernel := by
  intro ι V _ _ M edge
  let e := (Fintype.equivFin V).symm
  let t := Fintype.equivFin ι
  choose a b arc using fun i ↦ realize e _ (edge i)
  let G : Digraph (Fintype.card V + 1) (Fintype.card ι) := ⟨a ∘ t.symm,b ∘ t.symm⟩
  let T := G.incidence.submatrix Fin.succ t
  have eq : T.map (Int.castRingHom (ZMod 2)) = (LinearMap.toMatrix' M).submatrix e id := by
    ext j i
    simp only [T,G,Digraph.incidence,map_apply,Int.coe_castRingHom,submatrix_apply,
      Function.comp_apply,Equiv.symm_apply_apply,id_eq,LinearMap.toMatrix'_apply]
    exact arc i j
  have ker : LinearMap.ker M = dual (rowSpace T) := by
    ext x
    rw [LinearMap.mem_ker, Triangular.cycle_iff,eq]
    change M x = 0 ↔ ((LinearMap.toMatrix' M *ᵥ x) ∘ e) = 0
    rw [LinearMap.toMatrix'_mulVec]
    exact ⟨fun h ↦ by rw [h]; rfl,fun h ↦ funext fun i ↦
      by simpa using congrFun h (e.symm i)⟩
  rw [ker]
  exact Regular.dual ⟨_,T,(incidence_tu G).submatrix _ _,rfl⟩

end GroupOptimization.GeneralDeltaIP.Pair
