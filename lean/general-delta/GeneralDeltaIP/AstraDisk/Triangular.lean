import GeneralDeltaChallenges.AstraDiskLayers
import GeneralDeltaIP.FlagLaws.Results

/-! # The diagonal projections give the layers of the reverse flag (D.47) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Binary Readout GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical
open Set

variable {E A : Type} [AddCommGroup A] [Module (ZMod 2) A]

lemma represented_mem {x : E → A} (v : Bits E) :
    v ∈ represented x ↔ ∃ f : A →ₗ[ZMod 2] ZMod 2, f ∘ x = v := Iff.rfl

private lemma diagonal_regular {D S T : Set E} {x : E → A}
    (P : Module.End (ZMod 2) A) (sub : D ⊆ T \ S)
    (kill : ∀ e ∈ S, P (x e) = 0)
    (span : ∀ e ∈ D, x e - P (x e) ∈ Submodule.span (ZMod 2) (x '' S))
    (reg : Regular (grade (represented x) S T)) :
    Regular (represented fun e : D ↦ P (x e)) := by
  let p : D → ↥(T \ S) := fun e ↦ ⟨e.val,sub e.property⟩
  have eq : Replication.copies (grade (represented x) S T) p =
      represented (fun e : D ↦ P (x e)) := by
    ext v
    rw [Replication.mem_copies,represented_mem]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,zero,read⟩ := mem_grade.mp hy
      obtain ⟨f,rfl⟩ := (represented_mem _).mp hz
      have vanish : Submodule.span (ZMod 2) (x '' S) ≤ LinearMap.ker f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨e,he,rfl⟩
        exact LinearMap.mem_ker.mpr (zero e he)
      refine ⟨f,funext fun i ↦ ?_⟩
      have m := LinearMap.mem_ker.mp (vanish (span i.val i.property))
      rw [map_sub,sub_eq_zero] at m
      exact m.symm.trans (read (p i))
    rintro ⟨f,rfl⟩
    let z := f ∘ P ∘ x
    have hz : z ∈ represented x := (represented_mem _).mpr ⟨f.comp P,rfl⟩
    have zer : ∀ e ∈ S, z e = 0 := fun e he ↦ by simp [z,kill e he]
    exact ⟨fun i ↦ z i,mem_grade.mpr ⟨z,hz,zer,fun _ ↦ rfl⟩,rfl⟩
  exact eq ▸ Replication.regular p reg

theorem triangularLayers : TriangularLayers := by
  intro E A _ _ _ n x D P dis kill span
  let F : ℕ → Set E := fun k ↦ {e | n < k ∨ ∃ i, n ≤ k + i.val ∧ e ∈ D i}
  let r : Fin n → ℕ := fun i ↦ n - (i.val + 1)
  have mono : Monotone F := by
    rintro u v le e (h|⟨i,hi,he⟩)
    · exact .inl (by omega)
    exact .inr ⟨i,by omega,he⟩
  have start : F 0 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro e (h|⟨i,hi,_⟩) <;> omega
  have finish : F (n+1) = Set.univ := Set.eq_univ_of_forall fun _ ↦ .inl (by omega)
  have old (i) : F (r i) = later D i := by
    ext e
    constructor
    · rintro (h|⟨j,hj,he⟩)
      · unfold r at h; omega
      exact ⟨j,by unfold r at hj; omega,he⟩
    rintro ⟨j,hj,he⟩
    exact .inr ⟨j,by unfold r; omega,he⟩
  refine le_trans ?_ (bad_le (represented x) (by omega : 1 ≤ n+1) mono start finish)
  refine Finset.card_le_card_of_injOn r ?_ ?_
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold r; omega),?_⟩
    rw [old i]
    intro reg
    apply (Finset.mem_filter.mp hi).2
    refine diagonal_regular (P i) ?_ (kill i) (span i) reg
    intro e he
    refine ⟨.inr ⟨i,by unfold r; omega,he⟩,?_⟩
    rintro ⟨j,lt,m⟩
    exact Set.disjoint_left.mp (dis lt.ne) he m
  intro i _ j _ eq
  unfold r at eq
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Disk
