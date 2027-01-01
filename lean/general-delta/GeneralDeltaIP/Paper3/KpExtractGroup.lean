import GeneralDeltaIP.Paper3.KpExtract

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k n : ℕ} {U V R A : Space E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {T : E → Set M} {good : E → (M → Word k) → Prop} {Γ : Space (Fin k)}
  {h : E → M → Word k} {p : M ⊕ E → Word k} {r : E → M}
  {J : E → Set E} {slot : E → M → E}


variable [Fintype E]

/-- If R can be restricted separately to the displayed groups, the loss from
V to U can affect at most k groups. -/
theorem one_group (join : U ⊔ R = V) (near : distance U V ≤ k)
    (S : Fin (k+1) → Set E)
    (free : ∀ i, ∀ x ∈ R, ∃ y ∈ R, Set.EqOn y x (S i) ∧
      ∀ j, i ≠ j → ∀ e ∈ S j, y e = 0) :
    ∃ i, ∀ x ∈ V, ∃ y ∈ U, Set.EqOn y x (S i) := by
  have rv : R ≤ V := join ▸ le_sup_right
  have uv : U ≤ V := join ▸ le_sup_left
  suffices ex : ∃ i, ∀ x ∈ R, ∃ y ∈ U, Set.EqOn y x (S i) by
    obtain ⟨i,good⟩ := ex
    refine ⟨i,?_⟩
    intro x hx
    rw [← join] at hx
    obtain ⟨u,hu,r,hr,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v,hv,eq⟩ := good _ hr
    exact ⟨u+v,U.add_mem hu hv,fun _ h ↦ congrArg (_ + ·) (eq h)⟩
  by_contra! bad
  choose x mem no using bad
  choose y hy eq off using fun i ↦ free i _ (mem i)
  have indep : LinearIndependent (ZMod 2) (fun i ↦ U.mkQ (y i)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c zero i
    let w := ∑ j, c j • y j
    have hw : w ∈ U := by
      rw [← Submodule.ker_mkQ U,LinearMap.mem_ker]
      simpa only [w,map_sum,map_smul] using zero
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (c i) with h|h
    · exact h
    exfalso
    apply no i w hw
    intro e he
    simp only [w,Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),h,one_smul]
    · exact eq _ he
    intro j _ ne
    rw [off j i ne e he,smul_zero]
  have sub : Submodule.span (ZMod 2) (Set.range (fun i ↦ U.mkQ (y i))) ≤ V.map U.mkQ :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,rv (hy i),rfl⟩)
  have many := Submodule.finrank_mono sub
  rw [finrank_span_eq_card indep,Fintype.card_fin] at many
  have dim := finrank_map_add_finrank_inf_ker V U.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr uv] at dim
  rw [distance,inf_eq_left.mpr uv] at near
  omega

theorem arbitrary {P : Set E} (indep : ∀ x ∈ A, support x ⊆ P → x = 0)
    (x : Bits E) : ∃ y ∈ dual A, Set.EqOn y x P := by
  have full : restrictCoords (ZMod 2) P x ∈ project (dual A) P := by
    rw [← dual_dual (project (dual A) P),dual_project,dual_dual]
    apply mem_dual.mpr
    intro z hz
    obtain ⟨y,hy,eq,rfl⟩ := mem_sectionSpace.mp hz
    have sub : support y ⊆ P := by
      intro e he
      by_contra out
      exact he (congrFun eq ⟨e,out⟩)
    rw [indep _ hy sub,map_zero,zero_dotProduct]
  obtain ⟨y,hy,eq⟩ := mem_project.mp full
  exact ⟨y,hy,fun e he ↦ congrFun eq ⟨e,he⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract
