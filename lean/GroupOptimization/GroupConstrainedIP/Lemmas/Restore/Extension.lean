import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Triples

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore

open Polyhedra Matrix StarRefinement Assembly Signed Finset Bonds
open scoped Classical

variable {n p v : ℕ} {A : Mat ℤ p n} {K : Graph v n} {T : Finset (Fin n)}

theorem noLoops (H : CographicPiece A K) : K.Loopless := by
  obtain ⟨_,hc,_,_,_,ng,hk⟩ := H
  intro i hi
  have vanish (x : Vec Binary n) (h : red A *ᵥ x = 0) : x i = 0 := by
    obtain ⟨φ,hφ⟩ := (hk x).mp h
    rw [hφ,hi,sub_self]
  by_cases he : ∀ j, j = i
  · let D : Graph 2 n := ⟨fun _ ↦ 0,fun _ ↦ 1⟩
    refine ng ⟨2,D,fun x ↦ ?_⟩
    have all : (univ : Finset (Fin n)) = {i} := by ext j; simp [he j]
    constructor
    · intro h
      have hx : x = 0 := funext fun j ↦ (congrArg x (he j)).trans (vanish _ h)
      rw [hx]
      exact mulVec_zero _
    · intro h
      have hv := congrFun (show D.incidence.map (Int.castRingHom Binary) *ᵥ x = 0 from h) 1
      simp only [mulVec,dotProduct,all,sum_singleton] at hv
      have hz : x i = 0 := by simpa [D,Digraph.incidence] using hv
      rw [show x = 0 from funext fun j ↦ (congrArg x (he j)).trans hz,mulVec_zero]
  push Not at he
  obtain ⟨j,hj⟩ := he
  have bot : binarySpan A {i} ⊓ binarySpan A ({i} : Finset (Fin n))ᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro b hb
    obtain ⟨x,hx,hx'⟩ := (span_iff _ _).mp hb.1
    obtain ⟨y,hy,hy'⟩ := (span_iff _ _).mp hb.2
    have h0 := vanish (x-y) (by rw [mulVec_sub,hx',hy',sub_self])
    rw [Pi.sub_apply,hy i (by simp),sub_zero] at h0
    have hz : x = 0 := funext fun k ↦ if he : k = i then he.symm ▸ h0 else hx k (by simpa)
    rw [← hx',hz,mulVec_zero]
    exact Submodule.zero_mem _
  exact hc 0 (by decide) {i} ⟨⟨i,by simp⟩,⟨j,by simpa⟩,
    by rw [bot]; simp,fun h ↦ False.elim (h rfl)⟩

lemma bit1 {x : Binary} (h : x ≠ 0) : x = 1 := by
  revert x
  decide

theorem external (H : CographicPiece A K) (h : Triangle A T) (g : Fin 3 ↪ Fin n)
    (hg : ∀ j, j ∈ T ↔ j ∈ Set.range g) : ∃ j, j ∉ T := by
  by_contra! hall
  have sur : Function.Surjective g := fun j ↦ (hg j).mp (hall j)
  let f : Unit × Fin 3 ≃ Fin n := (Equiv.punitProd _).trans (Equiv.ofBijective g ⟨g.injective,sur⟩)
  obtain ⟨_,_,_,_,_,ng,hk⟩ := H
  refine ng ⟨3, Triples.graph f, fun x ↦ ?_⟩
  rw [Triples.criterion]
  simp only [Fintype.sum_unique]
  change red A *ᵥ x = 0 ↔ ∀ i j, x (g i) = x (g j)
  constructor
  · intro hx i j
    by_cases nz : ∃ i, x i ≠ 0
    · have all := full_support h hx (fun i hi ↦ (hi (hall i)).elim) nz
      exact (bit1 ((all _).mp (hall _))).trans (bit1 ((all _).mp (hall _))).symm
    push Not at nz
    simp [nz]
  intro same
  obtain ⟨φ,hφ⟩ := potential h hk
  refine (hk x).mpr ⟨fun u ↦ x (g 0) * φ u,fun i ↦ ?_⟩
  obtain ⟨j,rfl⟩ := sur i
  rw [← mul_sub,bit1 (sub_ne_zero.mpr ((hφ _).mp (hall _))),mul_one,same j 0]

theorem extend (H : CographicPiece A K) (h : Triangle A T) (g : Fin 3 ↪ Fin n)
    (hg : ∀ j, j ∈ T ↔ j ∈ Set.range g) (w : Vec Binary 3) :
    ∃ x, Kernel (.cographic v K) x ∧ x ∘ g = w := by
  obtain ⟨j,hj⟩ := external H h g hg
  obtain ⟨_,comp,hinj,hnz,_,_,ker⟩ := H
  let S := binarySpan A T ⊓ binarySpan A Tᶜ
  have eq : S = binarySpan A T := by
    have lo : Module.finrank Binary S < Module.finrank Binary (binarySpan A Tᶜ) := by
      apply lt_of_not_ge
      intro le
      have ht : S = binarySpan A Tᶜ := Submodule.eq_of_le_of_finrank_le inf_le_right le
      exact outside h hinj hnz hj (show (red A).col j ∈ S from
        by rw [ht]; exact col_mem (mem_compl.mpr hj)).1
    by_contra ne
    have st := lt_of_not_ge fun he ↦ ne (Submodule.eq_of_le_of_finrank_le inf_le_left he)
    exact comp _ (st.trans (rank_lt h)) T ⟨⟨g 0,(hg _).mpr ⟨0,rfl⟩⟩,
      ⟨j,mem_compl.mpr hj⟩,rfl,fun _ ↦ ⟨st,lo⟩⟩
  let y := Function.extend g w (fun _ ↦ 0)
  have hy : red A *ᵥ y ∈ binarySpan A T := by
    refine (span_iff _ _).mpr ⟨y,fun i hi ↦ ?_,rfl⟩
    exact Function.extend_apply' _ _ _ (mt (hg i).mpr hi)
  have hy' : red A *ᵥ y ∈ S := by rwa [eq]
  obtain ⟨z,hz,hz'⟩ := (span_iff _ _).mp hy'.2
  refine ⟨y-z,(ker _).mp (by rw [mulVec_sub,hz',sub_self]),funext fun i ↦ ?_⟩
  have hm := (hg (g i)).mpr ⟨i,rfl⟩
  simp [hz _ (notMem_compl.mpr hm),y,g.injective.extend_apply]

end GroupOptimization.GroupConstrainedIP.Restore
