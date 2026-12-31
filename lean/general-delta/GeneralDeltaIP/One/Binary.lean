import GeneralDeltaIP.Glue.Section

/-! # Restoring a binary shore through one marker

After clearing a private basis, the projection has one dimension left.
One old label reads that dimension. Matching it with the augmented shore
recovers the original words, including every label on the private side.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.One

open Binary Replication Module

variable {ι : Type} {r : ℕ}

/-- Select a label detecting the one-dimensional space left after clearing. -/
theorem exists_marker {κ : Type} [Fintype κ] (P : Submodule (ZMod 2) (κ → ZMod 2))
    (J : Fin r → κ) (hd : finrank (ZMod 2) P = r + 1)
    (hs : ∀ v : Fin r → ZMod 2, ∃ p ∈ P, ∀ i, p (J i) = v i) :
    ∃ j : κ, ∀ p ∈ P, (∀ i, p (J i) = 0) → p j = 0 → p = 0 := by
  let f := read (ZMod 2) J
  let K := P ⊓ LinearMap.ker f
  have hf : P.map f = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨p, hp, hv⟩ := hs v
    exact ⟨p, hp, funext hv⟩
  have hk : finrank (ZMod 2) K = 1 := by
    have h := finrank_map_add_finrank_inf_ker P f
    rw [hf, finrank_top, finrank_pi, Fintype.card_fin, hd] at h
    exact Nat.add_left_cancel h
  have hne : K ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hk
    contradiction
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  refine ⟨j, fun p hp hpJ hpj ↦ ?_⟩
  by_contra hp0
  have hpk : p ∈ K := ⟨hp, LinearMap.mem_ker.mpr (funext hpJ)⟩
  have he : Submodule.span (ZMod 2) {p} = K := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpk))
    rw [hk, finrank_span_singleton hp0]
  rw [← he] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact hj (by simp [hpj])

/-- Restrict a cleared word to the outside and its single surviving marker. -/
def residual (U : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (J : Fin r → X) (j : X) :
    Submodule (ZMod 2) (↥(insert j.val Xᶜ) → ZMod 2) :=
  project (U ⊓ LinearMap.ker (read (ZMod 2) (Subtype.val ∘ J))) (insert j.val Xᶜ)

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {X : Set ι} {J : Fin r → X} {j : X}
  {B : Submodule (ZMod 2) (X ⊕ Unit → ZMod 2)}

/-- On words with cleared private coordinates the two marker readings coincide.
The field has only one nonzero scalar, so there is no choice of scale. -/
private theorem marker_eq
    (hs : ∀ v : Fin r → ZMod 2, ∃ p ∈ sectionSpace U X, ∀ i, p (J i) = v i)
    (hj : ∀ p ∈ project U X, (∀ i, p (J i) = 0) → p j = 0 → p = 0)
    (hne : Nonloop B (.inr ())) (hp : copies B Sum.inl = project U X)
    (hz : ∀ x : X → ZMod 2, Sum.elim x (0 : Unit → ZMod 2) ∈ B ↔ x ∈ sectionSpace U X)
    (hu : ∀ b : Unit → ZMod 2, Sum.elim (0 : X → ZMod 2) b ∈ B → b = 0) :
    ∀ b ∈ B, (∀ i, b (.inl (J i)) = 0) → b (.inr ()) = b (.inl j) := by
  have hzero (b) (hb : b ∈ B) (hJ : ∀ i, b (.inl (J i)) = 0)
      (h : b (.inl j) = 0) : b (.inr ()) = 0 := by
    have hm : read (ZMod 2) Sum.inl b ∈ project U X := hp ▸ mem_copies.mpr ⟨b, hb, rfl⟩
    have he := hj _ hm hJ h
    have he' : Sum.elim (0 : X → ZMod 2) (b ∘ Sum.inr) = b := by
      funext a
      cases a with
      | inl i => exact (congrFun he i).symm
      | inr => rfl
    exact congrFun (hu _ (he'.symm ▸ hb)) ()
  obtain ⟨a, ha, ha1⟩ := hne 1
  obtain ⟨p, hpS, hJ⟩ := hs (fun i ↦ a (.inl (J i)))
  let w := a - Sum.elim p (0 : Unit → ZMod 2)
  have hw : w ∈ B := B.sub_mem ha ((hz p).mpr hpS)
  have hwJ (i) : w (.inl (J i)) = 0 := sub_eq_zero.mpr (hJ i).symm
  have hw1 : w (.inr ()) = 1 := by simpa [w] using ha1
  have hwj : w (.inl j) = 1 := by
    apply (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1)
    intro h
    exact one_ne_zero (hw1.symm.trans (hzero _ hw hwJ h))
  intro b hb hbJ
  have h := hzero _ (B.sub_mem hb (B.smul_mem (b (.inl j)) hw))
    (fun i ↦ by simp [hbJ, hwJ]) (by simp [hwj])
  simpa [hw1, sub_eq_zero] using h

/-- Recover the original labels by reading the augmented shore on `X`
and the residual on its complement. -/
theorem reconstruct (U : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (J : Fin r → X)
    (j : X) (B : Submodule (ZMod 2) (X ⊕ Unit → ZMod 2))
    (hs : ∀ v : Fin r → ZMod 2, ∃ p ∈ sectionSpace U X, ∀ i, p (J i) = v i)
    (hj : ∀ p ∈ project U X, (∀ i, p (J i) = 0) → p j = 0 → p = 0)
    (hne : Nonloop B (.inr ())) (hp : copies B Sum.inl = project U X)
    (hz : ∀ x : X → ZMod 2, Sum.elim x (0 : Unit → ZMod 2) ∈ B ↔ x ∈ sectionSpace U X)
    (hu : ∀ b : Unit → ZMod 2, Sum.elim (0 : X → ZMod 2) b ∈ B → b = 0) :
    ∃ f : ι → ((X ⊕ Unit) ⊕ ↥(insert j.val Xᶜ)),
      U = copies (matching B (residual U X J j) (fun _ : Unit ↦ Sum.inr ())
        (fun _ ↦ ⟨j.val, Set.mem_insert _ _⟩)) f := by
  classical
  let Z := insert j.val Xᶜ
  let f : ι → ((X ⊕ Unit) ⊕ ↥Z) := fun i ↦
    if h : i ∈ X then .inl (.inl ⟨i, h⟩) else .inr ⟨i, Set.mem_insert_of_mem _ h⟩
  have hm := marker_eq hs hj hne hp hz hu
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
    have hy : restrictCoords (ZMod 2) Z (u - s) ∈ residual U X J j :=
      mem_project.mpr ⟨u - s, ⟨U.sub_mem hu hsU, LinearMap.mem_ker.mpr (funext hclear)⟩, rfl⟩
    have hmark := hm _ (B.sub_mem hb ((hz _).mpr hpS))
      (fun i ↦ sub_eq_zero.mpr ((he (J i)).trans (hJ i).symm))
    have hmatch : b (.inr ()) = (u - s) j := by
      simpa only [Pi.sub_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, sub_zero,
        restrictCoords_apply, he] using hmark
    refine mem_copies.mpr ⟨Sum.elim b (restrictCoords (ZMod 2) Z (u - s)),
      mem_matching.mpr ⟨mem_directSum.mpr ⟨hb, hy⟩, fun _ ↦ hmatch⟩, ?_⟩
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
    have hagree : z (.inl (.inr ())) = b (.inr ()) :=
      (hmatch ()).trans ((congrFun he ⟨j.val, Set.mem_insert _ _⟩).symm.trans
        ((hbx j).symm.trans hjb.symm))
    let p : X → ZMod 2 := fun i ↦ z (.inl (.inl i)) - u i
    have hpS : p ∈ sectionSpace U X := by
      apply (hz p).mp
      have heq : Sum.elim p (0 : Unit → ZMod 2) = z ∘ Sum.inl - b := by
        funext a
        rcases a with i | ⟨⟩
        · simp [p, hbx]
        · exact (sub_eq_zero.mpr hagree).symm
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
        exact (congrFun he ⟨i, Set.mem_insert_of_mem _ hi⟩).symm
    rw [hrec]
    exact U.add_mem hsU hu

end GroupOptimization.GeneralDeltaIP.One
