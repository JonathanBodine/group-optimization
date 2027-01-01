import GeneralDeltaIP.AstraWalks.Extend

/-! # A balancing extension using one common auxiliary vertex -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable [Fintype I] [Fintype V]

abbrev Ends (f : I → Dart V) := Σ v, Fin (imbalance f v).natAbs

private theorem parity (f : I → Dart V) : 2 ∣ Fintype.card (Ends f) := by
  have even : (2 : ℤ) ∣ ∑ v, imbalance f v := by
    unfold imbalance
    rw [sum_comm]
    refine dvd_sum fun i _ ↦ ?_
    simp only [Dart.val,Pi.sub_apply,sum_sub_distrib,atom,sum_ite_eq',mem_univ,ite_true]
    cases (f i).tail.2 <;> cases (f i).head.2 <;> decide
  have eq : (Fintype.card (Ends f) : ℤ) = ∑ v, ((imbalance f v).natAbs : ℤ) := by
    simp [Ends,Fintype.card_sigma]
  have aux : (2 : ℤ) ∣ (Fintype.card (Ends f) : ℤ) - ∑ v, imbalance f v := by
    rw [eq,← sum_sub_distrib]
    exact dvd_sum fun v _ ↦ by omega
  have := (dvd_sub_left even).mp aux
  exact_mod_cast this

private theorem signs (f : I → Dart V) :
    ∃ y : Ends f → Bool, ∑ e, sgn (y e) = 0 := by
  obtain ⟨m,hm⟩ := parity f
  let d : Ends f ≃ Bool × Fin m := Fintype.equivOfCardEq (by simp [hm])
  refine ⟨fun e ↦ (d e).1,?_⟩
  rw [d.sum_comp (fun z ↦ sgn z.1),Fintype.sum_prod_type]
  simp [sgn]

private def augment (f : I → Dart V) (y : Ends f → Bool) : I ⊕ Ends f → Dart (Option V)
  | .inl i => ⟨Prod.map some id (f i).tail, Prod.map some id (f i).head,
    fun eq ↦ (f i).diff (Option.some.inj eq)⟩
  | .inr z => ⟨(some z.1,decide (imbalance f z.1 < 0)), (none,y z), by simp⟩

private theorem zero (y : Ends f → Bool) (hy : ∑ e, sgn (y e) = 0) :
    Balanced (augment f y) := by
  intro v
  change (∑ i, (augment f y i).val v) = 0
  rw [Fintype.sum_sum_type]
  cases v with
  | none => simp [augment,Dart.val,atom,hy]
  | some v =>
    have h : (∑ i, (augment f y (.inl i)).val (some v)) = imbalance f v := by
      simp [augment,Dart.val,atom,imbalance]
    rw [h,Fintype.sum_sigma]
    simp [augment,Dart.val,atom,sgn]
    split <;> rw [abs_eq_max_neg] <;> omega

theorem extension : Extension := by
  intro V I _ _ f a q b w c h
  by_cases z : b = 0
  · subst b
    refine ⟨V,I,inferInstance,inferInstance,.refl _,.refl _,f,le_rfl,le_rfl,fun _ ↦ ⟨rfl,rfl⟩,
      ?_,?_,c,fun _ _ ↦ le_rfl⟩
    · intro v
      have := (single_le_sum (f := fun v ↦ (imbalance f v).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ v)).trans h
      omega
    exact fun X u d ↦ le_max_of_le_right (w X u d)
  obtain ⟨y,hy⟩ := signs f
  let v : V ↪ Option V := ⟨some,Option.some_injective _⟩
  let e : I ↪ I ⊕ Ends f := ⟨Sum.inl,Sum.inl_injective⟩
  have inc : Includes f (augment f y) v e := ⟨fun _ ↦ ⟨rfl,rfl⟩⟩
  have size : Fintype.card (I ⊕ Ends f) ≤ Fintype.card I + b := by
    simpa [Ends,Fintype.card_sigma] using h
  exact ⟨Option V,I ⊕ Ends f,inferInstance,inferInstance,v,e,_,by rw [Fintype.card_option]; omega,
    size,inc.ends,zero y hy,inc.words size w,inc.cycles size c,inc.width⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
