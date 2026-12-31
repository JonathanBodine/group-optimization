import GeneralDeltaChallenges.SwitchLists

/-! # Choosing one vector from each pair and toggling a diagonal -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Finset Matrix Function
open scoped Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V]

private theorem replace_one (a b : I → V) (i : I)
    (same : ∀ j, j ≠ i → a j = b j)
    (ind : LinearIndependent (ZMod 2) (fun j ↦ if j = i then a j - b j else a j)) :
    LinearIndependent (ZMod 2) a ∨ LinearIndependent (ZMod 2) b := by
  let d := fun j ↦ if j = i then a j - b j else a j
  have relation (v : I → V) (off : ∀ j, j ≠ i → v j = a j)
      (dep : ¬ LinearIndependent (ZMod 2) v) :
      ∃ c : I → ZMod 2, c i = 1 ∧ ∑ j, c j • v j = 0 := by
    obtain ⟨c,zero,j,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
    refine ⟨c,?_,zero⟩
    by_contra bad
    have ci := (by decide : ∀ t : ZMod 2, t ≠ 1 → t = 0) _ bad
    have van : ∑ k, c k • d k = 0 := by
      refine Eq.trans (sum_congr rfl ?_) zero
      intro k _
      by_cases h : k = i
      · simp [h,ci]
      simp [d,h,off k h]
    exact nz (Fintype.linearIndependent_iff.mp ind c van j)
  by_contra! fail
  obtain ⟨c,ci,ca⟩ := relation a (fun _ _ ↦ rfl) fail.1
  obtain ⟨e,ei,eb⟩ := relation b (fun j h ↦ (same j h).symm) fail.2
  let r := fun j ↦ if j = i then (1 : ZMod 2) else c j - e j
  have van : ∑ j, r j • d j = 0 := by
    calc
      _ = ∑ j, (c j • a j - e j • b j) := by
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases h : j = i
        · simp [r,d,h,ci,ei]
        simp [r,d,h,sub_smul,same j h]
      _ = 0 := by rw [sum_sub_distrib,ca,eb,sub_zero]
  have := Fintype.linearIndependent_iff.mp ind r van i
  simp [r] at this

theorem alternatives : Alternatives := by
  intro I V _ _ _ u v ind
  let mixed (S : Finset I) (b : I → Bool) :=
    fun i ↦ if i ∈ S then (if b i then u i else v i) else u i - v i
  have choose (S : Finset I) : ∃ b, LinearIndependent (ZMod 2) (mixed S b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ false,by simpa [mixed] using ind⟩
    | @insert i S fresh ih =>
      obtain ⟨b,hb⟩ := ih
      let a := update b i true
      let c := update b i false
      have same (j) (ne : j ≠ i) : mixed (insert i S) a j = mixed (insert i S) c j := by
        simp [mixed,a,c,ne]
      have eq : (fun j ↦ if j = i then mixed (insert i S) a j - mixed (insert i S) c j
          else mixed (insert i S) a j) = mixed S b := by
        funext j
        by_cases ne : j = i
        · simp [ne,mixed,a,c,fresh]
        simp [ne,mixed,a]
      rcases replace_one _ _ i same (eq.symm ▸ hb) with ha|hc
      · exact ⟨a,ha⟩
      exact ⟨c,hc⟩
  obtain ⟨b,hb⟩ := choose univ
  exact ⟨b,by simpa [mixed] using hb⟩

theorem diagonal : Diagonal := by
  intro I _ A
  have units : LinearIndependent (ZMod 2)
      (fun i ↦ (A i + Pi.single i 1) - A i) := by
    simp only [add_sub_cancel_left]
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    simpa [Finset.sum_apply,Pi.single_apply] using congrFun zero i
  obtain ⟨b,ind⟩ := alternatives (fun i ↦ A i + Pi.single i 1) A units
  let M : Matrix I I (ZMod 2) := Matrix.of fun i ↦ if b i then A i + Pi.single i 1 else A i
  have onto : Surjective (fun x ↦ x ᵥ* M) :=
    Finite.injective_iff_surjective.mp (vecMul_injective_iff.mpr ind)
  have surj : Surjective (fun x ↦ M *ᵥ x) := by
    apply Finite.injective_iff_surjective.mp
    intro x y eq
    funext i
    obtain ⟨v,hv⟩ := onto (Pi.single i 1)
    have h := congrArg (fun z ↦ v ⬝ᵥ z) eq
    change v ⬝ᵥ M *ᵥ x = v ⬝ᵥ M *ᵥ y at h
    change v ᵥ* M = _ at hv
    rwa [dotProduct_mulVec,dotProduct_mulVec,hv,single_dotProduct,single_dotProduct,
      one_mul,one_mul] at h
  refine ⟨fun i ↦ if b i then 1 else 0,?_⟩
  convert surj using 1
  funext x i
  change _ = (if b i then A i + Pi.single i 1 else A i) ⬝ᵥ x
  cases h : b i <;> simp [h,add_dotProduct,single_dotProduct]

end GroupOptimization.GeneralDeltaIP.Switch
