import GeneralDeltaChallenges.PortExport
import GeneralDeltaIP.PortIntegral.Results
import GeneralDeltaIP.PortAttain.Results
import TrimodularIP.Sites.Matrix

/-! # Reading a primitive circuit supported in one block -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Circuits PortSign Function

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

private theorem blockLabel_inj (i : I) :
    Injective (fun j : E i ↦ (Sum.inl ⟨i,j⟩ : Labels E Y)) := by
  intro j k he
  simpa using he

private theorem block_support {i : I} {z : Labels E Y → ℚ}
    (h : ∀ j, z j ≠ 0 → own j = .inl i) :
    support z ⊆ Set.range (fun j : E i ↦ (Sum.inl ⟨i,j⟩ : Labels E Y)) := by
  rintro (⟨k,j⟩|y) nz
  · have e : k = i := Sum.inl.inj (h _ nz)
    subst k
    exact ⟨j,rfl⟩
  cases h _ nz

variable [Fintype Y] [Fintype I] [∀ i, Fintype (E i)]

private theorem single_mul {R : Type} (M : Matrix R (Labels E Y) ℚ)
    (i : I) (z : Labels E Y → ℚ) (h : ∀ j, z j ≠ 0 → own j = .inl i) :
    M *ᵥ z = M.submatrix id (fun j : E i ↦ .inl ⟨i,j⟩) *ᵥ
      (fun j ↦ z (.inl ⟨i,j⟩)) := by
  funext r
  symm
  refine Fintype.sum_of_injective _ (blockLabel_inj (E := E) (Y := Y) i) _ _
    ?_ (fun _ ↦ rfl)
  intro j out
  rw [show z j = 0 from by_contra fun nz ↦ out (block_support h nz),mul_zero]

theorem readingMat_block (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
    (i : I) (z : Labels E Y → ℚ) (h : ∀ j, z j ≠ 0 → own j = .inl i) :
    readingMat P C *ᵥ z =
      inject (P i).a (P i).b (P i).u (P i).v *ᵥ (fun j ↦ z (.inl ⟨i,j⟩)) :=
  single_mul _ i _ h

private theorem local_atom [DecidableEq I] (acrossBlocks : Across) (atomOf : CircuitAtom)
    (P : Parts E p t) (i : I) (z : Labels E Y → ℤ)
    (hz : Circuit (null (privateMat P Y)) z) (ownZ : ∀ j, z j ≠ 0 → own j = .inl i) :
    atom (dependencies (rat (P i).T)) (fun j ↦ (z (.inl ⟨i,j⟩) : ℚ)) := by
  let f : E i → Labels E Y := fun j ↦ .inl ⟨i,j⟩
  have inj : Injective f := blockLabel_inj i
  have global := atomOf _ _ hz
  refine ⟨?_,?_,?_⟩
  · have ker := (acrossBlocks P z).mp (mem_null.mp hz.elementary.mem) i
    exact funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec (P i).T (z ∘ f) j).symm.trans
      (by simp [show (P i).T *ᵥ (z ∘ f) = 0 from ker])
  · intro zero
    apply global.2.1
    funext j
    by_cases nz : z j = 0
    · simp [nz]
    obtain ⟨k,rfl⟩ := block_support (z := fun j ↦ (z j : ℚ))
      (fun j hj ↦ ownZ j (by simpa using hj)) (show (z j : ℚ) ≠ 0 by simpa)
    exact congrFun zero k
  intro y hy sub
  let w := Function.extend f y (0 : Labels E Y → ℚ)
  have at_f (j) : w (f j) = y j := inj.extend_apply y 0 j
  have supp {j} (nz : w j ≠ 0) : j ∈ Set.range f := by
    by_contra out
    exact nz (Function.extend_apply' _ _ _ out)
  have lab (j) (nz : w j ≠ 0) : own j = .inl i := by
    obtain ⟨k,rfl⟩ := supp nz
    rfl
  have mem : (privateMat P Y).map (Int.castRingHom ℚ) *ᵥ w = 0 := by
    rw [single_mul _ i w lab,show (fun j ↦ w (.inl ⟨i,j⟩)) = y from funext at_f]
    funext ⟨l,k⟩
    by_cases eq : l = i
    · subst l
      have ker : rat (P i).T *ᵥ y = 0 := hy
      simpa [mulVec,dotProduct,privateMat,rat] using congrFun ker k
    simp [mulVec,dotProduct,privateMat,eq]
  obtain ⟨a,eq⟩ := global.2.2 w mem (by
    intro j hj
    obtain ⟨k,rfl⟩ := supp hj
    exact sub (show y k ≠ 0 by rw [← at_f]; exact hj))
  exact ⟨a,funext fun k ↦ (at_f k).symm.trans (congrFun eq (f k))⟩

theorem exportOf (tu : IntegralTU) (acrossBlocks : Across) (atomOf : CircuitAtom) :
    Export := by
  intro I Y _ _ _ E _ p t P C good z hz b ownZ
  have unit := (TrimodularIP.Sites.UnitSpace.of_null (tu P good)).unit z hz
  cases b with
  | inl i =>
    let x := fun j : E i ↦ (z (.inl ⟨i,j⟩) : ℚ)
    have hx := local_atom acrossBlocks atomOf P i z hz ownZ
    have ch := integral (good i).1 (good i).2
    dsimp only
    rw [readingMat_block P C i _ (fun j hj ↦ ownZ j (by simpa using hj)),ch.output x hx.1]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx.2.1
    have abs : |x j| = 1 := by
      have nz : z (.inl ⟨i,j⟩) ≠ 0 := by simpa using hj
      have le := unit (.inl ⟨i,j⟩)
      have he := le_antisymm le (Int.add_one_le_of_lt (abs_pos.mpr nz))
      unfold x
      exact_mod_cast he
    rcases directions ch.tri x hx j hj with ⟨a,b⟩ | ⟨k,c,hc,eq⟩
    · exact Or.inl (by simp [a,b])
    have form : observe (P i).a x • (P i).u + observe (P i).b x • (P i).v =
        c • trio (P i).u (P i).v k := by
      rw [show observe (P i).a x = _ from congrArg Prod.fst eq,
        show observe (P i).b x = _ from congrArg Prod.snd eq]
      fin_cases k <;> simp [trio,named,smul_add]
    rw [form]
    rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (hc.trans abs) with rfl|rfl
    · exact .inr (.inl ⟨k,(one_smul _ _).symm⟩)
    exact .inr (.inr ⟨k,by simp⟩)
  | inr y =>
    have eq : readingMat P C *ᵥ (fun j ↦ (z j : ℚ)) =
        (z (.inr y) : ℚ) • C.col y := by
      funext r
      rw [mulVec,dotProduct,Finset.sum_eq_single (.inr y)]
      · exact mul_comm _ _
      · intro j _ ne
        have zero : z j = 0 := by
          by_contra nz
          cases j with
          | inl j => cases ownZ _ nz
          | inr k => exact ne (congrArg Sum.inr (Sum.inr.inj (ownZ _ nz)))
        simp [zero]
      simp
    have le := abs_le.mp (unit (.inr y))
    dsimp only
    rw [eq]
    rcases show z (.inr y) = 0 ∨ z (.inr y) = 1 ∨ z (.inr y) = -1 by omega with h|h|h <;>
      simp [permits,h]

end GroupOptimization.GeneralDeltaIP.PortMinor
