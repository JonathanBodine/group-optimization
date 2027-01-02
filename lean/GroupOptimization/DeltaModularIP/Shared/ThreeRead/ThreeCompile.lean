import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularRelation

/-! # A signed lift preserving every additive relation on three labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

variable {N m r p h k q : ℕ}

def respects {E : Type} (U V : Submodule ℚ (E → ℚ)) :=
  ∀ i j k : E, (∀ u ∈ U, u i + u j = u k) → ∀ v ∈ V, v i + v j = v k

def relation (i j k : Fin N) : Fin N → ℚ :=
  Pi.single i 1 + Pi.single j 1 - Pi.single k 1

def tests (U : Submodule ℚ (Fin N → ℚ)) : Set (Fin N → ℚ) :=
  {w | w ∈ dual U ∧ ∃ i j k, w = relation i j k}

def cost (h k : ℕ) := Actual.defectBound h k + 6 * ForestLift.editBound h k

def radius (h k : ℕ) := ForestLift.editBound h k + cost h k

structure Answer (h k : ℕ) (L : Submodule ℚ (Fin N → ℚ))
    (A : Matrix (Fin N) (Fin p) ℤ) : Prop where
  simple : ∀ j, Gain.Reading.Simple (A j)
  root : Gain.Reading.grounded A
  exactAdd : respects L (readings ℚ A)
  near : distance L (readings ℚ A) ≤ radius h k
  cap : rho (readings ℚ A) ≤ 2 ^ cost h k
  packing : Stable.Clause.Packing (Gain.Reading.physical A) (cost h k)

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP

def result (h k : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (v : Value) :=
  ∃ (p : ℕ) (A : Matrix (Fin N) (Fin p) ℤ), v = .integerMatrix Aᵀ ∧ Answer h k (Cap.rowSpace H) A

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end

/-! # Repeated indices in the additive test include the zero test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

variable {N m r p h k q : ℕ}

theorem mem_relation (U : Submodule ℚ (Fin N → ℚ)) (i j k : Fin N) :
    relation i j k ∈ dual U ↔ ∀ u ∈ U, u i + u j = u k := by
  simp only [mem_dual,relation,dotProduct_sub,dotProduct_add,dotProduct_single,mul_one,
    sub_eq_zero]

theorem detect :
    ∀ {N : ℕ} (L U : Submodule ℚ (Fin N → ℚ)),
      respects L U ↔ ∀ w ∈ tests L, w ∈ dual U := by
  intro N L U
  constructor
  · rintro h _ ⟨mem,i,j,k,rfl⟩
    exact (mem_relation U i j k).mpr (h i j k ((mem_relation L i j k).mp mem))
  intro h i j k f
  exact (mem_relation U i j k).mp (h _ ⟨(mem_relation L i j k).mpr f,i,j,k,rfl⟩)

theorem respects.zero {E : Type} {U V : Submodule ℚ (E → ℚ)} (h : respects U V) (i : E)
    (off : ∀ u ∈ U, u i = 0) : ∀ v ∈ V, v i = 0 := by
  intro v hv
  have eq := h i i i (fun u hu ↦ by simp [off u hu]) v hv
  exact add_left_cancel (eq.trans (add_zero _).symm)

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end

/-! # A signed approximation without an input graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {r N : ℕ}

def answer (h b : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (y : Value) :=
  (¬ RecoverGraph.near (modTwo (Cap.rowSpace H)) b ∧ y = noResult) ∨
  ∃ v, result h (RecoverGraph.limit b) H v ∧ y = withResult v

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end

/-! # Primitive minors of signed incidence matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

def dyadic {E : Type} [Fintype E] (U : Submodule ℚ (E → ℚ)) :=
  ∀ d ∈ Cap.spectrum U, ∃ m : ℕ, d = 2^m

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Matrix Binary Actual GroupSFM GroupSFM.Machine GroupConstrainedIP IP
open scoped Classical

variable {N r : ℕ}

private def entry (H : Matrix (Fin r) (Fin N) ℤ) (x y z : Fin N) : Fractions N :=
  ⟨if relation x y z ∈ dual (Cap.rowSpace H) then
      Pi.single x 1 + Pi.single y 1 - Pi.single z 1 else 0,
    fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩

private theorem entry_val (H : Matrix (Fin r) (Fin N) ℤ) (x y z : Fin N) :
    (entry H x y z).val =
      if relation x y z ∈ dual (Cap.rowSpace H) then relation x y z else 0 := by
  funext j
  by_cases h : relation x y z ∈ dual (Cap.rowSpace H) <;>
    simp [entry, h, Fractions.val]
  simp [relation, Pi.single_apply]

private def triples (H : Matrix (Fin r) (Fin N) ℤ) (j : Fin (N*N*N)) : Fractions N :=
  let p : Fin (N*N) × Fin N := finProdFinEquiv.symm j
  let q : Fin N × Fin N := finProdFinEquiv.symm p.1
  entry H q.1 q.2 p.2

private theorem entry_code {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ} {x y z : ∀ i, Fin (N i)}
    (size : SP E (fun i ↦ .idx (N i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (a : SP E (fun i ↦ .idx (x i).val)) (b : SP E (fun i ↦ .idx (y i).val))
    (c : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ .fractions (entry (H i) (x i) (y i) (z i))) := by
  have unit {u : ∀ i, Fin (N i)} (key : SP E (fun i ↦ .idx (u i).val)) :
      SP E (fun i ↦ .rats (Pi.single (u i) 1)) := by
    refine size.vector fun F l j ↦ ?_
    refine ((j.eqFin (key.pull l)).ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
    simp [Pi.single_apply, apply_ite Value.rat]
  have test : SP E (fun i ↦ .rats (relation (x i) (y i) (z i))) := by
    refine size.vector fun _ l j ↦ ?_
    exact ((((unit a).pull l).entry j).addQ (((unit b).pull l).entry j)).subQ
      (((unit c).pull l).entry j)
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data
  have accept : SP E (fun i ↦ .bit (decide
      (relation (x i) (y i) (z i) ∈ dual (Cap.rowSpace (H i))))) := by
    refine (mat.len.all (R := fun i j ↦
      overQ (H i) j ⬝ᵥ relation (x i) (y i) (z i) = 0) ?_).iff ?_
    · exact fun F l j ↦ (((mat.pull l).line j).dot (test.pull l)).eqQ (Run.zeroQ F)
    intro i
    rw [Cap.dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply, funext_iff]
    rfl
  have zeros : SP E (fun i ↦ .rats (0 : Fin (N i) → ℚ)) :=
    size.vector fun F _ _ ↦ Run.zeroQ F
  have nums : SP E (fun i ↦ .integerVector (entry (H i) (x i) (y i) (z i)).num) := by
    refine (accept.ite test zeros).congr fun i ↦ ?_
    by_cases h : relation (x i) (y i) (z i) ∈ dual (Cap.rowSpace (H i)) <;>
      simp [h, Value.integerVector, entry] <;>
      congr 1
    funext j
    simp [relation, Pi.single_apply]
  have ones : SP E (fun i ↦ .rats (fun _ : Fin (N i) ↦ (↑(1 : ℕ) : ℚ))) :=
    size.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp
  exact nums.both ones

theorem compile :
    open Finset Module Function in
    open Cap Saturation Subdivision in
    ∀ {Ω : Type} {E : Env Ω} {r N : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ},
      SP E (fun i ↦ .idx (N i)) → SP E (fun i ↦ .integerMatrix (H i)) →
      ∃ (b : Ω → ℕ) (B : ∀ i, Fin (b i) → Fractions (N i)),
        (∀ i, b i ≤ N i ^ 3) ∧ SP E (fun i ↦ listData (B i)) ∧
          ∀ i, tests (Cap.rowSpace (H i)) ⊆ listed (B i) ∧ listed (B i) ⊆ insert 0 (tests (Cap.rowSpace (H i))) := by
  intro Ω E r N H size data
  refine ⟨fun i ↦ N i * N i * N i, fun i ↦ triples (H i), fun i ↦ by simp [pow_succ], ?_, ?_⟩
  · refine ((size.mul size).mul size).vec fun _ l j ↦ ?_
    have w := size.pull l
    exact entry_code w (data.pull l) (w.unpackRow w (w.unpackRow (w.mul w) j))
      (w.unpackVertex w (w.unpackRow (w.mul w) j))
      (w.unpackVertex (w.mul w) j)
  intro i
  constructor
  · rintro _ ⟨mem, x, y, z, rfl⟩
    refine ⟨finProdFinEquiv (finProdFinEquiv (x,y),z), ?_⟩
    simp [triples, entry_val, mem]
  rintro _ ⟨j, rfl⟩
  unfold triples
  dsimp only
  rw [entry_val]
  split
  · exact .inr ⟨by assumption, _, _, _, rfl⟩
  exact .inl rfl

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end
