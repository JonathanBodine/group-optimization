import GeneralDeltaChallenges.RegularPorts
import GeneralDeltaIP.RegularShoreCode.Results
import GeneralDeltaIP.SignRegular.Results

/-! # Computing coordinates on the upper shore modulo the supported section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module BinaryCode GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ}

private def residues (A : Mat n) (S : Finset (Fin n)) :=
  up A S * (checks (down A S))ᵀ

private def coordinates (A : Mat n) (S : Finset (Fin n)) :=
  ((checks (down A S)).submatrix (BinaryCode.order (residues A S)) id)ᵀ

private theorem residue_space (A : Mat n) (S : Finset (Fin n)) :
    space (residues A S) =
      (upper (space A) S).map (checks (down A S)).mulVecLin := by
  rw [← (shoreMatrices A S).1]
  ext y
  rw [residues,mem_space_iff,Submodule.mem_map]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,(mem_space_iff _ _).mpr ⟨c,rfl⟩,by
      rw [mulVecLin_apply,← vecMul_transpose,vecMul_vecMul]⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨c,rfl⟩ := (mem_space_iff _ _).mp hx
  exact ⟨c,by rw [mulVecLin_apply,← vecMul_transpose,vecMul_vecMul]⟩

private theorem residue_kernel (A : Mat n) (S : Finset (Fin n)) :
    LinearMap.ker (checks (down A S)).mulVecLin = lower (space A) S := by
  ext x
  rw [LinearMap.mem_ker,mulVecLin_apply,← mem_dual_space,BinaryCode.dual,
    Binary.dual_dual,(shoreMatrices A S).2]

private theorem residue_count (A : Mat n) (S : Finset (Fin n)) :
    (keys (residues A S)).card = order (space A) S := by
  have le := (shores (space A) S).2.2.2.1
  have eq := Binary.finrank_map_add_finrank_inf_ker (upper (space A) S)
    (checks (down A S)).mulVecLin
  rw [residue_kernel,inf_eq_right.mpr le] at eq
  rw [(basisResult _).2.2.2,← rank_space,residue_space,← (shores (space A) S).2.2.2.2.1,
    Binary.codimSum_of_le le,← eq,Nat.add_sub_cancel]

private theorem coordinate_value (A : Mat n) (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    x ᵥ* coordinates A S = ((checks (down A S)).mulVecLin x) ∘ BinaryCode.order (residues A S) := by
  rw [coordinates,vecMul_transpose]
  rfl

private theorem coordinate_kernel (A : Mat n) (S : Finset (Fin n))
    (x : Fin n → ZMod 2) (hx : x ∈ upper (space A) S) :
    x ᵥ* coordinates A S = 0 ↔ x ∈ lower (space A) S := by
  rw [coordinate_value,← residue_kernel,LinearMap.mem_ker]
  constructor
  · intro eq
    have mem : (checks (down A S)).mulVecLin x ∈ space (residues A S) := by
      rw [residue_space]
      exact ⟨x,hx,rfl⟩
    exact congrArg Subtype.val ((SignTable.order_bijective (residues A S)).1
      (a₁ := ⟨_,mem⟩) (a₂ := 0) eq)
  intro eq
  rw [eq]
  rfl

private theorem coordinate_image (A : Mat n) (S : Finset (Fin n))
    (y : Fin (keys (residues A S)).card → ZMod 2) :
    ∃ x ∈ upper (space A) S, x ᵥ* coordinates A S = y := by
  obtain ⟨⟨z,hz⟩,eq⟩ := (SignTable.order_bijective (residues A S)).2 y
  change z ∘ BinaryCode.order (residues A S) = y at eq
  rw [residue_space] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x,hx,(coordinate_value A S x).trans eq⟩

private def arity (t : ℕ) := if t = 2 then 3 else t

private def expand (t : ℕ) : Box t (arity t) :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ j.val = 2 then 1 else 0

private theorem expand_one (x : Fin 1 → ZMod 2) : x ᵥ* expand 1 = x := by
  funext j
  fin_cases j
  simp [vecMul,dotProduct,expand]
  rfl

private theorem expand_two (x : Fin 2 → ZMod 2) :
    x ᵥ* expand 2 = ![x 0,x 1,x 0 + x 1] := by
  funext j
  fin_cases j <;> simp [vecMul,dotProduct,Fin.sum_univ_two,expand] <;> rfl

private theorem expand_kernel {t : ℕ} (few : t ≤ 2) (x : Fin t → ZMod 2) :
    x ᵥ* expand t = 0 ↔ x = 0 := by
  refine ⟨fun eq ↦ ?_,by rintro rfl; rw [zero_vecMul]⟩
  interval_cases t
  · exact Subsingleton.elim _ _
  · exact (expand_one x).symm.trans eq
  rw [expand_two] at eq
  funext j
  fin_cases j
  · exact congrFun eq (0 : Fin 3)
  exact congrFun eq (1 : Fin 3)

private theorem expand_image {t : ℕ} (few : t ≤ 2) (y : Fin (arity t) → ZMod 2) :
    (∃ x, x ᵥ* expand t = y) ↔ parity y := by
  interval_cases t
  · exact iff_of_true ⟨0,funext fun j ↦ Fin.elim0 j⟩ (fun h ↦ absurd h (by decide))
  · exact iff_of_true ⟨y,expand_one y⟩ (fun h ↦ absurd h (by decide))
  change (∃ x, x ᵥ* (expand 2 : Box 2 3) = y) ↔ @parity 3 y
  constructor
  · rintro ⟨x,rfl⟩
    rw [expand_two]
    exact fun _ ↦ rfl
  intro h
  refine ⟨![y (0 : Fin 3),y (1 : Fin 3)],?_⟩
  rw [expand_two]
  funext j
  fin_cases j
  · rfl
  · rfl
  exact (h rfl).symm

private theorem ports_ok (A : Mat n) (S : Finset (Fin n)) (small : order (space A) S ≤ 2) :
    Ports (space A) S (coordinates A S * expand (keys (residues A S)).card) := by
  have few := (residue_count A S).trans_le small
  refine ⟨?_,?_,?_⟩
  · rw [residue_count]
    generalize order (space A) S = t at small ⊢
    interval_cases t <;> rfl
  · intro x hx
    rw [← vecMul_vecMul,expand_kernel few,coordinate_kernel A S x hx]
  · intro y
    rw [← expand_image few]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x ᵥ* coordinates A S,vecMul_vecMul ..⟩
    rintro ⟨z,rfl⟩
    obtain ⟨x,hx,eq⟩ := coordinate_image A S z
    exact ⟨x,hx,by rw [← vecMul_vecMul,eq]⟩

private theorem expand_code {Ω : Type} {E : Env Ω} {t : Ω → ℕ}
    (ht : SP E (fun i ↦ .idx (t i))) :
    SP E (fun i ↦ .idx (arity (t i))) ∧ SP E (fun i ↦ matrix (expand (t i))) := by
  have size : SP E (fun i ↦ .idx (arity (t i))) := by
    refine ((ht.eq (Run.const E 2)).ite (Run.const E 3) ht).congr fun i ↦ ?_
    unfold arity
    split <;> rfl
  refine ⟨size,?_⟩
  refine ht.vec fun _ l j ↦ (size.pull l).vec fun F q u ↦ ?_
  refine (((j.pull q).eq u).disj (u.eq (Run.const F 2))).iff fun i ↦ ?_
  simp [expand]
  tauto

theorem portCode : PortCode := by
  intro Ω E n A S data mask low
  let t := fun i ↦ (keys (residues (A i) (S i))).card
  refine ⟨fun i ↦ arity (t i),fun i ↦ coordinates (A i) (S i) * expand (t i),
    fun i ↦ ports_ok _ _ (low i),?_⟩
  have size := data.snd.fst
  obtain ⟨upData,downData⟩ := shoreCode (B:=A) (S:=S) data.snd.snd mask
  have checked := dualCode size downData
  have res : SP E (fun i ↦ matrix (residues (A i) (S i))) :=
    product upData (transposeCode checked size) size
  have ids := (basisCode (A := fun i ↦ residues (A i) (S i)) size res).2.1
  have code : SP E (fun i ↦ matrix ((checks (down (A i) (S i))).submatrix
         (BinaryCode.order (residues (A i) (S i))) id)) := by
    refine ids.len.vec fun _ l j ↦ ?_
    have tag := (ids.pull l).get (i := fun i ↦ i.2) j
    exact (checked.pull l).get (i := fun i ↦ BinaryCode.order (residues (A i.1) (S i.1)) i.2) tag
  obtain ⟨p,transform⟩ := expand_code (t:=t) ids.len
  exact ⟨p,product (transposeCode code size) transform p⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
