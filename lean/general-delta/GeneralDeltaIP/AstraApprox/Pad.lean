import GeneralDeltaChallenges.AstraTUJoin
import GeneralDeltaIP.AstraApprox.Join
import GeneralDeltaIP.PortJoin.Results
import GeneralDeltaIP.Glue.Results
import GeneralDeltaIP.Sum.Regular
import GeneralDeltaIP.RegularShoreCode.Results

/-! # Claim E.B. Reconstructing a join from two padded row lists. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Replication Module BinaryCode

variable {X Y I : Type} {m n r s k : ℕ}

theorem regularJoin [Fintype X] [Fintype Y] {U : Space (X ⊕ Fin k)} {V : Space (Y ⊕ Fin k)}
    (hu : Regular U) (hv : Regular V) (h : admissible U V) :
    Regular (join U V) := by
  apply Replication.regular
  rcases h with rfl|rfl|⟨rfl,a,b⟩
  · convert hu.directSum hv using 1
    ext x
    simp [mem_matching]
  · convert hu.matching_edge hv (.inr 0) (.inr 0) using 1
    ext x
    simp [mem_matching]
  exact PortChart.join U V Sum.inr Sum.inr hu hv a b

theorem pad_iff (f : I → Fin n) (hf : Function.Injective f) (T : Matrix (Fin r) I ℤ)
    (z : Bits (Fin n)) :
    z ∈ space (pad f T) ↔ z ∘ f ∈ rowSpace T := by
  let D := space (pad f T)
  let π := read (ZMod 2) f
  have own (i : Fin r) : π ((pad f T).row (i.castAdd n)) =
      (T.map (Int.castRingHom (ZMod 2))).row i := by
    funext j
    change (pad f T) (i.castAdd n) (f j) = _
    unfold pad
    rw [Matrix.of_apply]
    rw [Fin.append_left,dite_eq_left (show f j ∈ Set.range f from ⟨j,rfl⟩)]
    exact congrArg (fun t ↦ (T i t : ZMod 2)) (hf (show f j ∈ Set.range f from ⟨j,rfl⟩).choose_spec)
  have free (j : Fin n) : (pad f T).row (j.natAdd r) =
      if j ∈ Set.range f then 0 else Pi.single j 1 := by
    funext i
    simp only [Matrix.row,pad,Matrix.of_apply,Fin.append_right]
  have image : D.map π = rowSpace T := by
    rw [show D = Submodule.span (ZMod 2) (Set.range (pad f T).row) from rfl,
      Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      cases i using Fin.addCases with
      | left i =>
        rw [own]
        exact Submodule.subset_span ⟨i,rfl⟩
      | right j =>
        have zero : π ((pad f T).row (j.natAdd r)) = 0 := by
          rw [free]
          split
          · exact map_zero _
          next hj =>
            funext i
            exact Pi.single_eq_of_ne (show f i ≠ j from fun h ↦ hj ⟨i,h⟩) _
        rw [zero]
        exact (rowSpace T).zero_mem
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨_,⟨_,rfl⟩,own i⟩
  rw [← image]
  refine ⟨fun h ↦ ⟨_,h,rfl⟩,?_⟩
  rintro ⟨u,hu,he⟩
  suffices z - u ∈ D from (sub_add_cancel z u) ▸ D.add_mem this hu
  have dec : z - u = ∑ i, (z - u) i • (Pi.single i 1 : Bits (Fin n)) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [ne.symm]
    · simp
  rw [dec]
  apply D.sum_mem
  intro j _
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    have eq : u (f i) = z (f i) := congrFun he i
    rw [Pi.sub_apply,eq,sub_self,zero_smul]
    exact D.zero_mem
  apply D.smul_mem
  have eq := free j
  rw [ite_eq_right h] at eq
  exact Submodule.subset_span ⟨_,eq⟩

def merge (A : Matrix (Fin r) (Fin (m+k)) (ZMod 2))
    (B : Matrix (Fin s) (Fin (m+k)) (ZMod 2)) :=
  (checks (RecoverRegular.combine (checks A) (checks B))).submatrix id (Fin.castAdd k : Fin m → _)

private theorem shift {A : Type} (d : A → Fin m) (h : Function.Injective d) :
    Function.Injective (Sum.elim (fun x ↦ (d x).castAdd k) (Fin.natAdd m : Fin k → _)) := by
  intro i j he
  cases i <;> cases j <;> simp only [Sum.elim_inl,Sum.elim_inr] at he
  · exact congrArg _ (h (Fin.castAdd_inj.mp he))
  · have e := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at e
    omega
  · have e := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at e
    omega
  exact congrArg _ (Fin.natAdd_injective _ _ he)

theorem presentation (e : Fin m ≃ X ⊕ Y) (T : Matrix (Fin r) (X ⊕ Fin k) ℤ)
    (S : Matrix (Fin s) (Y ⊕ Fin k) ℤ) :
    space (merge (m := m) (k := k) (pad (west e k) T) (pad (east e k) S)) =
      copies (join (rowSpace T) (rowSpace S)) e := by
  let A := pad (west e k) T
  let B := pad (east e k) S
  let M := checks (RecoverRegular.combine (checks A) (checks B))
  have eq : space (merge (m := m) (k := k) A B) =
      copies (space M) (Fin.castAdd k : Fin m → _) := by
    rw [copies,space,space,Submodule.map_span,← Set.range_comp]
    rfl
  have same : space M = space A ⊓ space B := by
    unfold M
    rw [BinaryCode.dual,RecoverRegular.combine_ok,Binary.dual_sup,BinaryCode.dual,
      BinaryCode.dual,Binary.dual_dual,Binary.dual_dual]
  have hl : Function.Injective (west e k) :=
    shift (e.symm ∘ Sum.inl) (e.symm.injective.comp Sum.inl_injective)
  have hr : Function.Injective (east e k) :=
    shift (e.symm ∘ Sum.inr) (e.symm.injective.comp Sum.inr_injective)
  rw [eq,same]
  ext z
  constructor
  · rintro ⟨w,⟨ha,hb⟩,rfl⟩
    let x := fun i ↦ w ((e.symm i).castAdd k)
    refine ⟨x,mem_join.mpr ⟨w ∘ Fin.natAdd m,?_,?_⟩,?_⟩
    · convert (pad_iff _ hl T w).mp ha using 1
      funext j
      cases j <;> rfl
    · convert (pad_iff _ hr S w).mp hb using 1
      funext j
      cases j <;> rfl
    funext i
    change w ((e.symm (e i)).castAdd k) = _
    rw [e.symm_apply_apply]
    rfl
  rintro ⟨x,hx,rfl⟩
  obtain ⟨p,hu,hv⟩ := mem_join.mp hx
  let w := Fin.append (x ∘ e) p
  refine ⟨w,⟨(pad_iff _ hl T w).mpr ?_,(pad_iff _ hr S w).mpr ?_⟩,?_⟩
  · convert hu using 1
    funext j
    cases j <;> simp [w,west]
  · convert hv using 1
    funext j
    cases j <;> simp [w,east]
  exact funext fun i ↦ Fin.append_left _ _ i

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary
