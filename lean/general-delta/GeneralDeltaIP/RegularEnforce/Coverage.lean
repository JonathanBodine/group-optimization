import GeneralDeltaChallenges.RegularEnforce
import GeneralDeltaIP.RegularShoreCode.Results
import GeneralDeltaIP.SmallSets.Results

/-! # Checking short equations by inclusion of projected spaces -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module GroupSFM GroupSFM.Machine BinaryCode Binary Stable
open scoped Classical

theorem coverage : Coverage := by
  intro n k U R
  constructor
  · intro ok S card x hx
    obtain ⟨r,hr,rfl⟩ := mem_upper.mp hx
    rw [← dual_dual (upper U S)]
    refine mem_dual.mpr fun y hy ↦ ?_
    let f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v ↦ PathCube.keep S v ⬝ᵥ y
        map_add' := by
          intro a b
          have h : PathCube.keep S (a+b) = PathCube.keep S a + PathCube.keep S b := by
            funext j
            by_cases hj : j ∈ S <;> simp [PathCube.keep,hj]
          rw [h,add_dotProduct]
        map_smul' := by
          intro c a
          have h : PathCube.keep S (c • a) = c • PathCube.keep S a := by
            funext j
            by_cases hj : j ∈ S <;> simp [PathCube.keep,hj]
          rw [h,smul_dotProduct]
          rfl }
    have sparse : SparseEquation k f := by
      refine ⟨S,card,fun v zero ↦ ?_⟩
      have hv : PathCube.keep S v = 0 := by
        funext j
        by_cases hj : j ∈ S
        · exact (ite_eq_left hj).trans (zero j hj)
        exact ite_eq_right hj
      change PathCube.keep S v ⬝ᵥ y = 0
      rw [hv,zero_dotProduct]
    have valid : U ≤ LinearMap.ker f := fun u hu ↦
      LinearMap.mem_ker.mpr (mem_dual.mp hy _ (mem_upper.mpr ⟨u,hu,rfl⟩))
    rw [dotProduct_comm]
    exact LinearMap.mem_ker.mp (ok f sparse valid hr)
  rintro agree f ⟨S,card,zero⟩ valid x hx
  obtain ⟨y,hy,eq⟩ := mem_upper.mp (agree S card (mem_upper.mpr ⟨x,hx,rfl⟩))
  have vanish : f (x-y) = 0 := by
    apply zero
    intro j hj
    exact sub_eq_zero.mpr (by simpa [PathCube.keep,hj] using congrFun eq j)
  rw [map_sub,LinearMap.mem_ker.mp (valid hy),sub_zero] at vanish
  exact LinearMap.mem_ker.mpr vanish

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A B : ∀ i, Mat (n i)}

private theorem inclusionCode (a : SP E (fun i ↦ matrix (A i)))
    (b : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ .bit (decide (space (B i) ≤ space (A i)))) := by
  have together := (basisCode a.len (combineCode a b)).1
  have first := (basisCode a.len a).1
  refine (together.le first).iff fun i ↦ ?_
  have rank_eq (M : Mat (n i)) : M.rank = finrank (ZMod 2) (space M) :=
    rank_eq_finrank_span_row M
  rw [rank_eq,rank_eq,combine_ok]
  constructor
  · intro bound
    exact le_sup_right.trans (Submodule.eq_of_le_of_finrank_le le_sup_left bound).ge
  intro sub
  rw [sup_eq_left.mpr sub]

theorem smallMaskCode (k : ℕ) {a : ∀ i, Fin ((n i+1)^k)}
    (dim : SP E (fun i ↦ .idx (n i))) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .mask (smallSet (Numbering.fin (n i)) k (a i))) := by
  have data := smallCode k (L := fun i ↦ Numbering.fin (n i)) (a := a) dim idx
  refine data.congr fun i ↦ ?_
  unfold Numbering.bits Numbering.table Numbering.fin Value.mask
  congr 1
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem coverageCode : CoverageCode := by
  intro k Ω E n A B a b
  let sets := fun i ↦ smallSet (Numbering.fin (n i)) k
  refine ((smallCount k a.len).all (R := fun i j ↦
    upper (space (B i)) (sets i j) ≤ upper (space (A i)) (sets i j)) ?_).iff fun i ↦ ?_
  · intro _ l j
    have mask := smallMaskCode k (a := fun i ↦ i.2) (a.len.pull l) j
    have left := (shoreCode (a.pull l) mask).1
    have right := (shoreCode (b.pull l) mask).1
    exact (inclusionCode left right).iff fun _ ↦ by
      rw [(shoreMatrices _ _).1,(shoreMatrices _ _).1]
  rw [coverage]
  constructor
  · intro all S hs
    obtain ⟨j,rfl⟩ := smallSet_covers (Numbering.fin (n i)) k S hs
    exact all j
  exact fun all j ↦ all _ (smallSet_card _ k j)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
