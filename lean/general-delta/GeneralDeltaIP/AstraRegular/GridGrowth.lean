import GeneralDeltaIP.AstraRegular.GridBasis

/-! # Normalizing the columns of a spanning layer -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

namespace Growth


theorem same_column (eq : hull U {i} = hull U {j}) :
    ∃ c : 𝕜ˣ, ∀ x ∈ U, x i = ↑c * x j := by
  have go {a b : E} (mem : a ∈ hull U {b}) (x : Bits 𝕜 E) (hx : x ∈ U)
      (zero : x b = 0) : x a = 0 := by
    apply (mem_hull U _ _).mp mem x
    exact ⟨hx,LinearMap.mem_ker.mpr (funext fun h ↦ (congrArg x
      (show h.val = b from h.property)).trans zero)⟩
  have f := go (eq.subset (sub_hull U {i} rfl))
  have g := go (eq.symm.subset (sub_hull U {j} rfl))
  by_cases zero : ∀ x ∈ U, x j = 0
  · exact ⟨1,fun x hx ↦ by rw [f x hx (zero x hx),zero x hx,mul_zero]⟩
  push Not at zero
  obtain ⟨y,hy,nz⟩ := zero
  have ny := mt (g y hy) nz
  refine ⟨Units.mk0 (y i / y j) (div_ne_zero ny nz),fun x hx ↦ ?_⟩
  have h := f _ (U.sub_mem hx (U.smul_mem (x j / y j) hy))
    (by simp [div_mul_cancel₀ _ nz])
  change x i - x j / y j * y i = 0 at h
  change x i = y i / y j * x j
  rw [sub_eq_zero.mp h]
  ring

theorem live_pair (ind : rk U J = J.ncard) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) :
    j ∉ hull (center U {i}) ∅ := by
  rw [hull_center,Set.empty_union]
  have rk2 := Capacity.sub_ind ind (Set.insert_subset hj (Set.singleton_subset_iff.mpr hi))
  rw [Set.ncard_insert_of_notMem (show j ∉ ({i} : Set E) from ne.symm),Set.ncard_singleton] at rk2
  have rk1 := Capacity.sub_ind ind (Set.singleton_subset_iff.mpr hi)
  rw [Set.ncard_singleton] at rk1
  change rk U (insert j {i}) ≠ rk U {i}
  omega


theorem normal (layer : Layer U P Q) (z : Bits 𝕜 E) (hz : z ∈ center U P)
    (hi : i ∈ Q) (nz : z i ≠ 0) (hj : j ∈ Q) (off : j ∉ P) : z j ≠ 0 := by
  have up : rk U (insert j P) ≠ rk U P :=
    fun h ↦ off ((show hull U P = P from layer.low).subset h)
  have sub := Set.insert_subset hj layer.sub
  have eq := layer.rise
  have low := Linking.mono U (Set.subset_insert j P)
  have high := Linking.mono U sub
  have cover := layer.high.hull_eq_of_rank sub (by omega)
  have mem := (mem_hull U (insert j P) i).mp (cover.symm.subset hi)
  intro zero
  apply nz
  refine mem z ⟨hz.1,LinearMap.mem_ker.mpr ?_⟩
  funext t
  rcases t with ⟨a,rfl|ha⟩
  · exact zero
  exact congrFun (LinearMap.mem_ker.mp hz.2) ⟨a,ha⟩

theorem lift_difference {z : Bits 𝕜 E} (hz : z ∈ U) (a : z i ≠ 0) (b : z j ≠ 0)
    (zero : z e = 0) (eq : hull (center U {i}) {e} = hull (center U {i}) {j}) :
    ∃ c : 𝕜ˣ, ∀ x ∈ U, x e = ↑c * (x i / z i - x j / z j) := by
  obtain ⟨c,h⟩ := same_column eq
  refine ⟨Units.mk0 (-(↑c * z j)) (neg_ne_zero.mpr (mul_ne_zero c.ne_zero b)),fun x hx ↦ ?_⟩
  have pin : x - (x i / z i) • z ∈ center U {i} := by
    refine ⟨U.sub_mem hx (U.smul_mem _ hz),LinearMap.mem_ker.mpr ?_⟩
    funext t
    have e : t.val = i := t.property
    simp [e,div_mul_cancel₀ _ a]
  have form := h _ pin
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zero,mul_zero,sub_zero] at form
  change x e = -(↑c * z j) * _
  rw [form]
  field_simp
  ring

end Growth

end

section

theorem layerGrowth : LayerGrowth 𝕜 := by
  intro E _ n U P Q excluded layer big
  obtain ⟨J,sub,_,same,add⟩ := rank_extend U ∅ (Q \ P)
  rw [Set.empty_union,Set.empty_union,layer.span] at same
  rw [Set.empty_union,rank_empty,zero_add] at add
  have nonempty : J.Nonempty := by
    by_contra h
    have hz : J.ncard = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty]
    have : 0 < (n+1)^2 := by positivity
    omega
  obtain ⟨a,ha⟩ := nonempty
  have miss : a ∉ hull U P := fun h ↦ (sub ha).2 ((show hull U P = P from layer.low).subset h)
  rw [mem_hull] at miss
  push Not at miss
  obtain ⟨z,hz,nz⟩ := miss
  have norm (i) (h : i ∈ J) := Growth.normal layer z hz (sub ha).1 nz (sub h).1 (sub h).2
  by_contra! small
  apply excluded.1
  refine gridBasis n U J add (big.trans (same.symm.trans add).le) z norm ?_
  intro i hi j hj ne
  let V := center U {i}
  have old := Growth.all_old layer.low layer.sub (sub hi).2 (small i (sub hi))
  have hit := singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne)
  rw [old] at hit
  obtain ⟨R,point,eq⟩ := hit
  obtain ⟨e,he,live,_⟩ := point_generator point
  have inside : R ⊆ P := point.2.2.trans (show hull U P = P from layer.low).subset
  have ht : e ∉ hull V ∅ := fun h ↦ live
    ((layer.low.mem_project (sub hi).2 (Set.empty_subset P) (inside he)).mp h)
  have image : hull V {e} = hull V {j} :=
    point_eq_hull (singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne))
      (eq ▸ sub_hull V R he) ht
  exact ⟨e,Growth.lift_difference hz.1 (norm i hi) (norm j hj)
    (congrFun (LinearMap.mem_ker.mp hz.2) ⟨e,inside he⟩) image⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
