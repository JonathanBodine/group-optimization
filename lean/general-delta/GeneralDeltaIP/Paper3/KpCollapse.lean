import GeneralDeltaIP.Paper3.KpTheta
import GeneralDeltaIP.Paper3.SparseCover
import GeneralDeltaIP.GroupLaws.Basic

/-! # Collapsing the coordinates of short errors in exterior readings -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

def foldSmall (S : Set M) (m : M) (a : M) := if a ∈ S then m else a

theorem fold_zero {S : Set M} (m : M) {x : Bits M} (sub : support x ⊆ S)
    (even : parity Set.univ x = 0) : collapse (foldSmall S m) x = 0 := by
  ext i
  rw [collapse_apply]
  by_cases h : m = i
  · subst i
    change _ = (0 : ZMod 2)
    rw [← even]
    simp only [parity,LinearMap.coe_mk,AddHom.coe_mk,Set.toFinset_univ]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    by_contra nz
    apply hj
    exact Set.mem_toFinset.mpr (show foldSmall S m j = m from ite_eq_left (sub nz))
  apply Finset.sum_eq_zero
  intro j hj
  have eq : foldSmall S m j = i := Set.mem_toFinset.mp hj
  exact by_contra fun nz ↦ h ((show foldSmall S m j = m from ite_eq_left (sub nz)).symm.trans eq)

theorem fold_rank (S : Set M) (m : M) :
    finrank (ZMod 2) (LinearMap.range (LinearMap.id - collapse (foldSmall S m))) ≤ S.ncard := by
  let d : Bits M →ₗ[ZMod 2] Bits M := LinearMap.id - collapse (foldSmall S m)
  let u := restrictCoords (ZMod 2) S
  have le : LinearMap.ker u ≤ LinearMap.ker d := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    classical
    rw [← basis_sum x, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · have h : x i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
      rw [h,zero_smul,map_zero]
    have eq : d (Pi.single i 1) = 0 := by
      simp [d,collapse_single,foldSmall,hi]
    rw [map_smul,eq,smul_zero]
  have a := u.finrank_range_add_finrank_ker
  have b := d.finrank_range_add_finrank_ker
  have c := Submodule.finrank_mono le
  have e : finrank (ZMod 2) (LinearMap.range u) ≤ finrank (ZMod 2) (S → ZMod 2) :=
    Submodule.finrank_le _
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at e
  change finrank (ZMod 2) (LinearMap.range d) ≤ _
  exact le_trans (Nat.le_of_add_le_add_right (show _ + finrank (ZMod 2) (LinearMap.ker u) ≤
    _ + finrank (ZMod 2) (LinearMap.ker u) from (Nat.add_le_add_left c _).trans
    (le_of_eq (b.trans a.symm)))) e

omit [Fintype M] in
theorem pair_short (i j : M) : wt (pair i j) ≤ 2 := by
  by_cases h : i = j
  · simp [h,self_pair,wt]
  rw [wt,support_pair h,Set.ncard_pair h]

theorem pair_even (i j : M) : parity Set.univ (pair i j) = 0 := by
  rw [pair,map_add,parity_single,parity_single]
  simp [double_zero]

theorem correct_pairs [Nonempty M] (f : Bits E →ₗ[ZMod 2] Bits M)
    (a c : Bits E → M) (W : Space M) (dim : finrank (ZMod 2) W ≤ k)
    (err : ∀ y, Pair.Elementary X y → f y - pair (a y) (c y) ∈ W) :
    ∃ g : Bits E →ₗ[ZMod 2] Bits M,
      Pair.Mapping X g ∧ finrank (ZMod 2) (X.map (f-g)) ≤ 7*k := by
  obtain ⟨S,bound,short⟩ := Sparse.cover W 6
  obtain ⟨m⟩ := ‹Nonempty M›
  let d := foldSmall S m
  let b (y) := pair (a y) (c y)
  have rule (x y) (hx : Pair.Elementary X x) (hy : Pair.Elementary X y)
      (hz : Pair.Elementary X (x+y)) :
      collapse d (b (x+y)) = collapse d (b x) + collapse d (b y) := by
    let z := b (x+y) + (b x + b y)
    have mem : z ∈ W := by
      have eq : z = (f x - b x) + (f y - b y) - (f (x+y) - b (x+y)) := by
        rw [map_add]
        unfold z
        have h : -(b x + b y) = b x + b y := neg_eq_of_add_eq_zero_right (twice _)
        calc
          _ = b (x+y) + -(b x + b y) := by rw [h]
          _ = _ := by abel
      rw [eq]
      exact W.sub_mem (W.add_mem (err x hx) (err y hy)) (err _ hz)
    have small (v) : wt (b v) ≤ 2 := pair_short _ _
    have size : wt z ≤ 6 := (weight_triangle _ _).trans (Nat.add_le_add (small _)
      ((weight_triangle _ _).trans (Nat.add_le_add (small _) (small _))))
    have even : parity Set.univ z = 0 := by simp only [z,b,map_add,pair_even,add_zero]
    have eq : collapse d z = 0 := fold_zero m (short _ mem size) even
    unfold z at eq
    rw [map_add,map_add] at eq
    exact (show ∀ v w : Bits M, v+w = 0 → v=w by
      intro v w h
      simpa only [add_assoc,twice,add_zero,zero_add] using congrArg (· + w) h) _ _ eq
  obtain ⟨g,hg⟩ := realize_theta (fun x ↦ collapse d (b x)) rule
  refine ⟨g,FreeRead.mapping X g (fun y hy ↦ ⟨_,_,(hg _ hy).trans (collapse_pair d _ _)⟩),?_⟩
  let R := LinearMap.range (LinearMap.id - collapse d)
  have sub : X.map (f-g) ≤ W ⊔ R := by
    refine Submodule.map_le_iff_le_comap.mpr ((span_elementary X).trans (Submodule.span_le.mpr ?_))
    intro y hy
    apply Submodule.mem_comap.mpr
    refine Submodule.mem_sup.mpr ⟨_,err y hy,_,⟨b y,rfl⟩,?_⟩
    change f y - b y + (b y - collapse d (b y)) = f y - g y
    rw [hg y hy]
    abel
  have sum := Submodule.finrank_sup_add_finrank_inf_eq W R
  change S.ncard ≤ 6 * finrank (ZMod 2) W at bound
  have low : finrank (ZMod 2) R ≤ S.ncard := fold_rank S m
  exact (Submodule.finrank_mono sub).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
