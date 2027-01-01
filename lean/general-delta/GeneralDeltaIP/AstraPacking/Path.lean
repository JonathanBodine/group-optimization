import GeneralDeltaIP.AstraPacking.Strips
import GeneralDeltaIP.AstraPacking.Corner

/-! # Encoding a menu by a monotone path of membership patterns

The order relation needed here is simply inclusion of subsets of packed
indices. Each intermediate bit also has such a pattern. On a principal
test the unique rising edge is the one toggling the tested index.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
open Finset Packing Strips
open scoped Classical

variable {V G R I : Type} [AddCommGroup G] [Fintype R] [DecidableEq R] [DecidableEq V]
  [Fintype I] {A B : Finset R} {U : Finset (Finset R)} {a : R → G} {P : Page G}
  {t : Transfer}

def test (i : R) := univ.filter (fun A : Finset R ↦ i ∈ A)

@[simp] theorem test_mem {i : R} : A ∈ test i ↔ i ∈ A := by simp [test]

theorem test_up (i : R) : Up (test i) :=
  fun _ hx _ le ↦ test_mem.mpr (le (test_mem.mp hx))

def bit (U : Finset (Finset R)) (A : Finset R) : ℤ := if A ∈ U then 1 else 0

omit [Fintype R] in
theorem binary (U : Finset (Finset R)) (A : Finset R) :
    bit U A = 0 ∨ bit U A = 1 := by unfold bit; split <;> simp

omit [Fintype R] in
theorem single (A : Finset R) (g : G) (U : Finset (Finset R)) :
    value (Pi.single A g) U = if A ∈ U then g else 0 := by
  simp [value,Pi.single_apply]

structure Path (A B : Finset R) (a : R → G) (f : Finset R → G) : Prop where
  basis : ∀ i, value f (test i) = if i ∈ B ∧ i ∉ A then a i else 0
  still : ∀ U, Up U → (B ∈ U → A ∈ U) → value f U = 0
  rises : ∀ U, Up U → B ∈ U → A ∉ U → ∃ i, i ∈ B ∧ i ∉ A ∧ value f U = a i

variable {f : Finset R → G}

theorem path_step (p : Path A B a f) (le : A ⊆ B) {i : R} (fresh : i ∉ B) :
    ∃ g, Path A (insert i B) a g := by
  let g := f + (Pi.single (insert i B) (a i) - Pi.single B (a i))
  have evaluate (U) : value g U =
      value f U + ((if insert i B ∈ U then a i else 0) - if B ∈ U then a i else 0) := by
    rw [← single,← single]
    simp only [g,value,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
  refine ⟨g,⟨?_,?_,?_⟩⟩
  · intro j
    rw [evaluate,p.basis]
    by_cases same : j = i
    · subst j
      simp [fresh,mt (@le i) fresh]
    simp [same]
  · intro U up h
    rw [evaluate]
    have k : B ∈ U ↔ insert i B ∈ U := ⟨fun h ↦ up _ h _ (subset_insert _ _),
      fun h' ↦ up _ (h h') _ le⟩
    simp only [p.still U up (h ∘ k.mp), k,sub_self,add_zero]
  · intro U up inU out
    rw [evaluate,ite_eq_left inU]
    by_cases hit : B ∈ U
    · obtain ⟨j,hj,off,eq⟩ := p.rises U up hit out
      exact ⟨j,mem_insert_of_mem hj,off,by simp [hit,eq]⟩
    exact ⟨i,mem_insert_self _ _,mt (@le i) fresh,by
      rw [p.still U up (fun h ↦ (hit h).elim),ite_eq_right hit,sub_zero,zero_add]⟩

theorem path (le : A ⊆ B) (a : R → G) : ∃ f, Path A B a f := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases eq : A = B
    · subst B
      refine ⟨0,⟨fun i ↦ by simp [value],fun _ _ _ ↦ by simp [value],?_⟩⟩
      exact fun _ _ h e ↦ (e h).elim
    obtain ⟨i,hi,off⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨le,eq⟩)
    have sub : A ⊆ B.erase i := subset_erase.mpr ⟨le,off⟩
    obtain ⟨f,p⟩ := ih _ (erase_ssubset hi) sub
    simpa [insert_erase hi] using path_step p sub (notMem_erase i B)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
