import GeneralDeltaChallenges.AstraDiskSparse
import GeneralDeltaIP.Paper3.SparseResults
import GeneralDeltaIP.SparseRepair.Basic

/-! # The additive clique threshold

Pin all edges on the vertices seen in offending triangles. After at most b
rounds the pinned space consists of gradients. Use the free coordinates of
potentials that vanish on those vertices to realize the entire smaller clique.
-/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Module Function Paper.S3.Sparse Clique
open scoped Classical

variable {K : Type} [Field K] {n b p : ℕ}

private def grad (K : Type) [Field K] (n : ℕ) :=
  Subdivision.diff K (fun e : Edge n ↦ e.val.1) (fun e ↦ e.val.2)

private def inside (Z : Set (Fin n)) : Set (Edge n) :=
  {e | e.val.1 ∈ Z ∧ e.val.2 ∈ Z}

private def localZero (K : Type) [Field K] (Z : Set (Fin n)) :=
  LinearMap.ker (restrictCoords K (inside Z))

private theorem vanish {Z : Set (Fin n)} {x : Edge n → K} :
    x ∈ localZero K Z ↔ ∀ e ∈ inside Z, x e = 0 :=
  ⟨fun h e he ↦ congrFun (LinearMap.mem_ker.mp h) ⟨e,he⟩,
    fun h ↦ LinearMap.mem_ker.mpr (funext fun e ↦ h e e.property)⟩

private def star (z : Fin n) (x : Edge n → K) (v : Fin n) : K :=
  if lt : z < v then x ⟨(z,v),lt⟩ else 0

private theorem star_grad {z : Fin n} (hz : ∀ v, z ≤ v) (x : Fin n → K) (v : Fin n) :
    star z (grad K n x) v = x v - x z := by
  rcases (hz v).eq_or_lt with rfl|lt
  · simp [star]
  rw [star, dite_eq_left lt]
  rfl

private theorem pin_good (Q : Code K (Edge n)) :
    ∃ Z : Set (Fin n), Z.ncard ≤ 3 * deficit Q (full K n) ∧
      Q ⊓ localZero K Z ≤ full K n := by
  induction hd : deficit Q (full K n) using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    by_cases sub : Q ≤ full K n
    · exact ⟨∅, by simp, inf_le_left.trans sub⟩
    obtain ⟨x,hx,bad⟩ := Set.not_subset.mp (show ¬ (Q : Set (Edge n → K)) ⊆ (full K n : Set (Edge n → K)) from sub)
    have hn : 0 < n := by
      by_contra! h
      apply bad
      exact ⟨0, funext fun e ↦ by have := e.val.1.isLt; omega⟩
    let z : Fin n := ⟨0,hn⟩
    have skip : grad K n (star z x) ≠ x := fun h ↦ bad ⟨_,h⟩
    obtain ⟨e, err⟩ := Function.ne_iff.mp skip
    let T : Set (Fin n) := {z,e.val.1,e.val.2}
    let R := Q ⊓ localZero K T
    have lt : deficit R (full K n) < d := by
      rw [← hd]
      apply deficit_lt_of_constraint (C := localZero K T ⊔ full K n)
        inf_le_left (inf_le_right.trans le_sup_left) le_sup_right
      intro h
      obtain ⟨y,hy,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (h hx)
      have aux (v) (hv : v ∈ T) :
          star z (y + grad K n u) v = u v - u z := by
        rw [← star_grad (z := z) (fun i ↦ Nat.zero_le i.val)]
        unfold star
        split
        · rw [Pi.add_apply, vanish.mp hy _ ⟨Set.mem_insert _ _,hv⟩, zero_add]
        rfl
      apply err
      change star z (y + grad K n u) e.val.2 - star z (y + grad K n u) e.val.1 =
        y e + (u e.val.2 - u e.val.1)
      have he : e ∈ inside T := ⟨by simp [T],by simp [T]⟩
      rw [aux _ he.2, aux _ he.1, vanish.mp hy e he]
      abel
    obtain ⟨Z, size, good⟩ := ih _ lt R rfl
    refine ⟨T ∪ Z, ?_, ?_⟩
    · have small : T.ncard ≤ 3 := by
        have := Set.ncard_insert_le z {e.val.1,e.val.2}
        have hpair := Set.ncard_insert_le e.val.1 {e.val.2}
        unfold T
        rw [Set.ncard_singleton] at hpair
        omega
      exact (Set.ncard_union_le T Z).trans (by omega)
    intro w hw
    exact good ⟨⟨hw.1,vanish.mpr fun f hf ↦ vanish.mp hw.2 f ⟨.inl hf.1,.inl hf.2⟩⟩,
      vanish.mpr fun f hf ↦ vanish.mp hw.2 f ⟨.inr hf.1,.inr hf.2⟩⟩


/-- Interpolation at any number of free coordinates up to the dimension. -/
theorem free_points {V : Type} [Fintype V] (P : Code K V) (h : p ≤ finrank K P) :
    ∃ S : Set V, S.ncard = p ∧ ∀ x : V → K, ∃ y ∈ P, ∀ i ∈ S, y i = x i := by
  induction p with
  | zero => exact ⟨∅,by simp,fun x ↦ ⟨0,P.zero_mem,by simp⟩⟩
  | succ p ih =>
    obtain ⟨S,card,surj⟩ := ih (Nat.le_of_succ_le h)
    let M := P ⊓ LinearMap.ker (restrictCoords K S)
    have nz : M ≠ ⊥ := by
      have hm := finrank_map_add_finrank_inf_ker P (restrictCoords K S)
      have size := (P.map (restrictCoords K S)).finrank_le
      rw [finrank_pi, Set.fintypeCard_eq_ncard, card] at size
      intro eq
      change _ + finrank K M = _ at hm
      rw [eq, finrank_bot] at hm
      omega
    obtain ⟨w,hw,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have zero (j) (hj : j ∈ S) : w j = 0 :=
      congrFun (LinearMap.mem_ker.mp hw.2) ⟨j,hj⟩
    have off : i ∉ S := fun h ↦ hi (zero i h)
    refine ⟨insert i S, by rw [Set.ncard_insert_of_notMem off, card], ?_⟩
    intro x
    obtain ⟨y,hy,he⟩ := surj x
    refine ⟨y + ((x i-y i)/w i) • w, P.add_mem hy (P.smul_mem _ hw.1), ?_⟩
    rintro j (rfl|hj)
    · exact (congrArg (y j + ·) (div_mul_cancel₀ (x j-y j) hi)).trans (add_sub_cancel ..)
    simp [zero j hj, he j hj]

private theorem potentials (Q : Code K (Edge n)) (Z : Set (Fin n))
    (cost : distance (full K n) Q ≤ b) (small : p + b + Z.ncard ≤ n) :
    ∃ f : Fin p ↪o Fin n, (∀ i, f i ∉ Z) ∧
      ∀ a : Fin p → K, ∃ u, grad K n u ∈ Q ∧ (∀ v ∈ Z, u v = 0) ∧ u ∘ f = a := by
  let P := (full K n ⊓ Q).comap (grad K n)
  let W := P ⊓ LinearMap.ker (restrictCoords K Z)
  have ample : p ≤ finrank K W := by
    have hd := finrank_inf_comap_of_le_map ⊤ (grad K n)
      (X := full K n ⊓ Q) (by rw [Submodule.map_top]; exact inf_le_left)
    rw [top_inf_eq, top_inf_eq] at hd
    have dim := LinearMap.finrank_range_add_finrank_ker (grad K n)
    rw [finrank_pi, Fintype.card_fin] at dim
    change finrank K (full K n) + _ = _ at dim
    have hh := finrank_map_add_finrank_inf_ker P (restrictCoords K Z)
    have ub := (P.map (restrictCoords K Z)).finrank_le
    rw [finrank_pi, Set.fintypeCard_eq_ncard] at ub
    have lower := ((distance_le_iff _ _).mp cost).1
    change finrank K P = _ at hd
    change _ + finrank K W = _ at hh
    omega
  obtain ⟨S,card,free⟩ := free_points W ample
  let f := S.toFinset.orderEmbOfFin (by rw [Set.toFinset_card,Set.fintypeCard_eq_ncard]; exact card : S.toFinset.card = p)
  have inS (j) : f j ∈ S := Set.mem_toFinset.mp (S.toFinset.orderEmbOfFin_mem _ j)
  have zeros (u) (hu : u ∈ W) (v) (hv : v ∈ Z) : u v = 0 :=
    congrFun (LinearMap.mem_ker.mp hu.2) ⟨v,hv⟩
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    obtain ⟨u,hu,e⟩ := free (fun _ ↦ 1)
    exact zero_ne_one ((zeros u hu _ hi).symm.trans (e _ (inS i)))
  intro a
  obtain ⟨u,hu,e⟩ := free (Function.extend f a 0)
  exact ⟨u, hu.1.2, zeros _ hu, funext fun j ↦ (e _ (inS j)).trans (f.injective.extend_apply ..)⟩

private theorem extract_clique (Q : Code K (Edge n))
    (cost : distance (full K n) Q ≤ b) (size : p + 4*b ≤ n) :
    HasMinor Q (full K p) := by
  obtain ⟨Z,small,sub⟩ := pin_good Q
  have bd := (max_le_iff.mp ((distance_eq_max_deficit _ _).symm.le.trans cost)).2
  obtain ⟨f,off,rich⟩ := potentials Q Z cost (p := p) (by omega)
  let g : Edge p → Edge n := fun e ↦ ⟨(f e.val.1, f e.val.2), f.strictMono e.property⟩
  have inj : Injective g := fun _ _ e ↦ Subtype.ext (Prod.ext
    (f.injective (congrArg (fun x ↦ x.val.1) e))
    (f.injective (congrArg (fun x ↦ x.val.2) e)))
  apply (Grid.readMinor _ _).mpr
  refine ⟨inside Z,g,inj,fun e he ↦ off _ he.1,?_⟩
  ext x
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    obtain ⟨u, rfl⟩ := sub (show y ∈ Q ⊓ localZero K Z from ⟨hy,vanish.mpr zero⟩)
    exact ⟨u ∘ f, rfl⟩
  rintro ⟨a,rfl⟩
  obtain ⟨u,hu,zero,rfl⟩ := rich a
  refine ⟨_,hu,?_,rfl⟩
  intro e he
  change u e.val.2 - u e.val.1 = 0
  rw [zero _ he.2, zero _ he.1, sub_self]

theorem cliqueStability : CliqueStability := by
  rintro K E _ _ X Y p b close ⟨s,h⟩
  obtain ⟨Q,minor,d⟩ := Grid.transferMinor X Y _ h
  have bound := (distance_map_le _ _ (orient K s)).trans (d.trans close)
  change distance (turn s (turn s _)) (turn s Q) ≤ b at bound
  rw [turn_turn] at bound
  exact ((unsigned minor).trans (.forward s Q)).trans (unsigned (extract_clique _ bound le_rfl))

theorem sparseReadings : SparseReadings := ⟨separatedReadings,cliqueStability⟩

open Finset in
theorem extraction : Extraction := by
  intro ω s hω hs
  let m := (ω*ω)*s
  obtain ⟨r,test⟩ := oneList m ω
  refine ⟨r, ?_⟩
  intro K I V _ _ A C cost colors large
  let g := surjInv (Set.rangeFactorization_surjective (f := A))
  have eq (i : Set.range A) : A (g i) = i.val :=
    congrArg Subtype.val (surjInv_eq Set.rangeFactorization_surjective i)
  have inj : Injective (A ∘ g) := fun i j e ↦
    Subtype.ext ((eq i).symm.trans (e.trans (eq j)))
  rw [← Set.fintypeCard_eq_ncard] at large
  obtain ⟨a,x,ha,hx,diag⟩ := test (A ∘ g) large inj (fun i ↦ colors _) cost
  let f := fun i ↦ (A (g (a i)) (x (i,false)), A (g (a i)) (x (i,true)))
  have hit (i) (_ : i ∈ univ) : f i ∈ C ×ˢ C := mem_product.mpr ⟨colors _ _,colors _ _⟩
  let i₀ : Fin m := ⟨0, by unfold m; positivity⟩
  obtain ⟨v,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hit
    ⟨_,hit i₀ (mem_univ _)⟩ (n := s) (by
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul cost cost))
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq many
  let l := S.orderEmbOfFin sz
  have same (i) : f (l i) = v := (mem_filter.mp (sub (S.orderEmbOfFin_mem sz i))).2
  have ondiag (i) : A (g (a (l i))) (x (l i,false)) - A (g (a (l i))) (x (l i,true)) =
      v.1 - v.2 := congrArg (fun z ↦ z.1 - z.2) (same i)
  refine ⟨g ∘ a ∘ l, fun z ↦ x (l z.1,z.2), v.1 - v.2,
    (Injective.of_comp inj).comp (ha.comp l.injective),
    fun _ _ e ↦ Prod.ext (l.injective (Prod.mk.inj (hx e)).1) (Prod.mk.inj (hx e)).2, ?_, ?_⟩
  · let i : Fin s := ⟨0,hs⟩
    rw [← ondiag i]
    exact (diag _ _).mpr rfl
  intro i j
  split
  · rename_i h
    subst j
    exact ondiag i
  rename_i ne
  exact not_ne_iff.mp (fun h ↦ ne (l.injective ((diag _ _).mp h)))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
