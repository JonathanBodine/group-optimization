import GeneralDeltaChallenges.Triangle
import GeneralDeltaIP.Glue.Section

/-! # Matching on all the retained labels

The reconstruction works with any family of markers. Their number enters
only when bounding the size of the compressed space. The triangle equation
is checked on the residual itself, even when its marker projection is proper.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Two

open Binary Replication

variable {ι μ : Type} {r : ℕ}

def labels (X : Set ι) (a : μ → X) : Set ι :=
  Xᶜ ∪ Set.range (Subtype.val ∘ a)

def representative (X : Set ι) (a : μ → X) (j : μ) : labels X a :=
  ⟨(a j).val, Or.inr ⟨j, rfl⟩⟩

def residual (U : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (J : Fin r → X) (a : μ → X) :
    Submodule (ZMod 2) (↥(labels X a) → ZMod 2) :=
  project (U ⊓ LinearMap.ker (read (ZMod 2) (Subtype.val ∘ J))) (labels X a)

theorem reconstruct (U : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (J : Fin r → X)
    (a : μ → X) (B : Submodule (ZMod 2) (X ⊕ μ → ZMod 2))
    (hs : ∀ v : Fin r → ZMod 2, ∃ p ∈ sectionSpace U X, ∀ i, p (J i) = v i)
    (hp : copies B Sum.inl = project U X)
    (hz : ∀ x : X → ZMod 2, Sum.elim x (0 : μ → ZMod 2) ∈ B ↔ x ∈ sectionSpace U X)
    (hm : ∀ b ∈ B, (∀ i, b (.inl (J i)) = 0) → ∀ j, b (.inr j) = b (.inl (a j))) :
    ∃ f : ι → ((X ⊕ μ) ⊕ ↥(labels X a)),
      U = copies (matching B (residual U X J a) Sum.inr (representative X a)) f := by
  classical
  let Z := labels X a
  let f : ι → ((X ⊕ μ) ⊕ ↥Z) := fun i ↦
    if h : i ∈ X then .inl (.inl ⟨i, h⟩) else .inr ⟨i, Or.inl h⟩
  have lift (u : ι → ZMod 2) (hu : u ∈ U) :
      ∃ b ∈ B, ∀ i : X, b (.inl i) = u i := by
    have hv : restrictCoords (ZMod 2) X u ∈ project U X := mem_project.mpr ⟨u, hu, rfl⟩
    rw [← hp] at hv
    obtain ⟨b, hb, he⟩ := mem_copies.mp hv
    exact ⟨b, hb, congrFun he⟩
  refine ⟨f, le_antisymm ?_ ?_⟩
  · intro u hu
    obtain ⟨b, hb, he⟩ := lift u hu
    obtain ⟨p, hpS, hJ⟩ := hs (fun i ↦ u (J i))
    obtain ⟨s, hsU, hs0, rfl⟩ := mem_sectionSpace.mp hpS
    have hclear (i) : (u - s) (J i) = 0 := sub_eq_zero.mpr (hJ i).symm
    have hy : restrictCoords (ZMod 2) Z (u - s) ∈ residual U X J a :=
      mem_project.mpr ⟨u - s, ⟨U.sub_mem hu hsU, LinearMap.mem_ker.mpr (funext hclear)⟩, rfl⟩
    have hmark := hm _ (B.sub_mem hb ((hz _).mpr hpS))
      (fun i ↦ sub_eq_zero.mpr ((he (J i)).trans (hJ i).symm))
    have hmatch (j) : b (.inr j) = (u - s) (a j) := by
      simpa only [Pi.sub_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, sub_zero,
        restrictCoords_apply, he] using hmark j
    refine mem_copies.mpr ⟨Sum.elim b (restrictCoords (ZMod 2) Z (u - s)),
      mem_matching.mpr ⟨mem_directSum.mpr ⟨hb, hy⟩, hmatch⟩, ?_⟩
    funext i
    rw [read_apply]
    by_cases hi : i ∈ X
    · simpa only [f, dite_eq_left hi, Sum.elim_inl] using he ⟨i, hi⟩
    · have hsi : s i = 0 := congrFun hs0 ⟨i, hi⟩
      simp [f, hi, hsi]
  · rintro _ ⟨z, hzM, rfl⟩
    obtain ⟨hzD, hmatch⟩ := mem_matching.mp hzM
    obtain ⟨hb, hy⟩ := mem_directSum.mp hzD
    obtain ⟨u, ⟨hu, hJ⟩, he⟩ := mem_project.mp hy
    obtain ⟨b, hb', hbx⟩ := lift u hu
    have hjb := hm b hb' (fun i ↦
      (hbx (J i)).trans (congrFun (LinearMap.mem_ker.mp hJ) i))
    have hagree (j) : z (.inl (.inr j)) = b (.inr j) :=
      (hmatch j).trans ((congrFun he (representative X a j)).symm.trans
        ((hbx (a j)).symm.trans (hjb j).symm))
    let p : X → ZMod 2 := fun i ↦ z (.inl (.inl i)) - u i
    have hpS : p ∈ sectionSpace U X := by
      apply (hz p).mp
      have heq : Sum.elim p (0 : μ → ZMod 2) = z ∘ Sum.inl - b := by
        funext k
        rcases k with i | j
        · simp [p, hbx]
        · exact (sub_eq_zero.mpr (hagree j)).symm
      rw [heq]
      exact B.sub_mem hb hb'
    obtain ⟨s, hsU, hs0, hsp⟩ := mem_sectionSpace.mp hpS
    have hrec : read (ZMod 2) f z = s + u := by
      funext i
      rw [read_apply, Pi.add_apply]
      by_cases hi : i ∈ X
      · have hsi : s i = z (.inl (.inl ⟨i, hi⟩)) - u i := congrFun hsp ⟨i, hi⟩
        simp [f, hi, hsi]
      · have hsi : s i = 0 := congrFun hs0 ⟨i, hi⟩
        simp only [f, dite_eq_right hi, hsi, zero_add]
        exact (congrFun he ⟨i, Or.inl hi⟩).symm
    rw [hrec]
    exact U.add_mem hsU hu


theorem residual_triangle (U : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (J : Fin r → X)
    (a : Fin 3 → X) (B : Submodule (ZMod 2) (X ⊕ Fin 3 → ZMod 2))
    (ht : Triangle B Sum.inr) (hp : copies B Sum.inl = project U X)
    (hm : ∀ b ∈ B, (∀ i, b (.inl (J i)) = 0) → ∀ j, b (.inr j) = b (.inl (a j))) :
    ∀ y ∈ residual U X J a,
      y (representative X a 2) = y (representative X a 0) + y (representative X a 1) := by
  rintro _ ⟨u, ⟨hu, hJ⟩, rfl⟩
  have hx : restrictCoords (ZMod 2) X u ∈ project U X := mem_project.mpr ⟨u, hu, rfl⟩
  rw [← hp] at hx
  obtain ⟨b, hb, he⟩ := mem_copies.mp hx
  have hbx (i : X) : b (.inl i) = u i := congrFun he i
  have eq := hm b hb (fun i =>
    (hbx (J i)).trans (congrFun (LinearMap.mem_ker.mp hJ) i))
  apply (ht.2 _ _ _).mp
  exact ⟨b, hb, (eq 0).trans (hbx _), (eq 1).trans (hbx _), (eq 2).trans (hbx _)⟩

end GroupOptimization.GeneralDeltaIP.Two
