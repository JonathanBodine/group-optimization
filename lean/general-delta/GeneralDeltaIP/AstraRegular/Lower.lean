import GeneralDeltaChallenges.AstraRegularPacking
import GeneralDeltaIP.AstraRegular.Fano
import GeneralDeltaIP.DeviceRead.Basic
import GeneralDeltaIP.Packing.Results

/-! # Concatenation on direct sums and the two packing lower bounds -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Function Replication GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E I : Type} [Fintype E] [Fintype I] {t : ℕ}

theorem flag_sum (U : Space E) (V : Space I) :
    nonregularity U + nonregularity V ≤ nonregularity (directSum U V) := by
  let S : Set (E ⊕ I) := Set.range Sum.inl
  let a : E → S := fun i ↦ ⟨.inl i,i,rfl⟩
  let b : I → ↥Sᶜ := fun j ↦ ⟨.inr j,by simp [S]⟩
  have ai : Injective a := fun i j eq ↦ Sum.inl_injective (congrArg Subtype.val eq)
  have bi : Injective b := fun i j eq ↦ Sum.inr_injective (congrArg Subtype.val eq)
  have left : copies (project (directSum U V) S) a = U := by
    rw [copies,project,← Submodule.map_comp]
    exact copies_inl U V
  have right : copies (sectionSpace (directSum U V) Sᶜ) b = V := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,_,rfl⟩ := mem_sectionSpace.mp hx
      exact (mem_directSum.mp hy).2
    intro hz
    refine ⟨_,mem_sectionSpace.mpr ⟨Sum.elim 0 z,mem_directSum.mpr ⟨U.zero_mem,hz⟩,?_,rfl⟩,rfl⟩
    funext i
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,rfl⟩ := not_not.mp hi
    rfl
  apply le_trans _ (concat _ S)
  exact Nat.add_le_add ((congrArg nonregularity left.symm).trans_le (Device.Reading.injective _ ai) : nonregularity U ≤ _)
    ((congrArg nonregularity right.symm).trans_le (Device.Reading.injective _ bi) : nonregularity V ≤ _)

theorem flag_minor {U : Space E} {V : Space I} (m : HasMinor U V) :
    nonregularity V ≤ nonregularity U := by
  obtain ⟨J,W,h,e,rfl⟩ := m
  let := Fintype.ofEquiv I e
  exact (Device.Reading.relabel W e).trans (monotonicity U W h)

theorem flag_pos {U : Space E} (bad : ¬ Regular U) : 1 ≤ nonregularity U :=
  Nat.pos_of_ne_zero fun z ↦ bad ((vanishing _).mp z)

theorem flag_summands {U : Space E} (h : NonregularSum U t) : t ≤ nonregularity U := by
  rename_i g
  revert g
  induction h with
  | zero => intro; exact Nat.zero_le _
  | one hn => intro; exact flag_pos hn
  | @cons E I U V t hn _ ih =>
    intro g
    let := Fintype.ofInjective (Sum.inl : E → E ⊕ I) Sum.inl_injective
    let := Fintype.ofInjective (Sum.inr : I → E ⊕ I) Sum.inr_injective
    rw [add_comm]
    exact (Nat.add_le_add (flag_pos hn) ih).trans (flag_sum U V)

theorem packingBelow : PackingBelow := fun _ _ _ m h ↦ (flag_summands h).trans (flag_minor m)

omit [Fintype E] in
theorem mem_power {U : Space E} {z : Bits (Fin t × E)} :
    z ∈ power U t ↔ ∀ j, (fun i ↦ z (j,i)) ∈ U := by
  rw [power,Submodule.mem_iInf]
  rfl

theorem flag_power (U : Space E) (t : ℕ) :
    t * nonregularity U ≤ nonregularity (power U t) := by
  induction t with
  | zero => simp
  | succ n ih =>
    let f : E ⊕ (Fin n × E) → Fin (n+1) × E :=
      Sum.elim (Prod.mk 0) (fun ij ↦ (ij.1.succ,ij.2))
    have inj : Injective f := by
      rintro (i|⟨a,i⟩) (j|⟨b,j⟩) <;> simp [f,Fin.ext_iff]
    have eq : copies (power U (n+1)) f = directSum U (power U n) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact mem_directSum.mpr ⟨mem_power.mp hx 0,mem_power.mpr fun i ↦ mem_power.mp hx i.succ⟩
      intro hz
      obtain ⟨l,r⟩ := mem_directSum.mp hz
      let x : Bits (Fin (n+1) × E) := fun p ↦
        Fin.cases (z (.inl p.2)) (fun i ↦ z (.inr (i,p.2))) p.1
      refine ⟨x,mem_power.mpr ?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact l
        | succ i => simpa [x] using mem_power.mp r i
      funext i
      change x (f i) = z i
      rcases i with i|⟨j,i⟩ <;> simp [x,f]
    rw [Nat.succ_mul,add_comm]
    apply le_trans ((Nat.add_le_add_left ih _).trans (flag_sum U (power U n)))
    rw [← eq]
    exact Device.Reading.injective _ inj

theorem lipschitz : Lipschitz := by
  refine ⟨Paper.S2.flagStability,lowerBound,fano_bad,?_⟩
  intro I _ W t bad
  have h := (flag_power W t).trans (lowerBound _)
  have := (Nat.mul_le_mul_left t (flag_pos bad)).trans h
  omega

theorem exclusion : Exclusion :=
  ⟨packingBound,fanoObstruction,fun _ _ h ↦ Triangular.tau_modTwo_le_log (Cap.rho_le_iff.mp h)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
