import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.ForbiddenSystems

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared

variable {R C S T : Type} [Fintype R] [Fintype C] [Fintype T] {m : ℕ}

omit [Fintype C] in
/-- Choose independent equations before applying D.30. For equalities on
a grid this amounts to keeping a spanning forest of the components. -/
private theorem forbiddenSystems_aux_select (P : Data R C S T) (D : Finset (Equation m R C))
    (kernel : ∀ ξ, Solves P D 0 ξ → ξ = 0) :
    ∃ E ⊆ D, E.card = Fintype.card R * m ∧
      ∀ z ξ η, Solves P E z ξ → Solves P E z η → ξ = η := by
  let coeff (a : R × Fin m) (e : Equation m R C) : ZMod 2 :=
    Sum.elim (fun b ↦ if a = b then 1 else 0)
      (fun b ↦ if a.2.val < b.2.val then P.A₁ a.1 b.1 else P.A₀ a.1 b.1) e
  let rhs (z : T → ZMod 2) (e : Equation m R C) :=
    Sum.elim (fun _ ↦ 0) (fun b ↦ (z ᵥ* P.YOut) b.1) e
  let flat (ξ : Increments m R) := fun a : R × Fin m ↦ ξ a.2 a.1
  have eval (ξ : Increments m R) z (e : Equation m R C) :
      Sum.elim (fun a ↦ ξ a.2 a.1) (fun b ↦ ρ P ξ z b.1 b.2) e =
        rhs z e + ∑ a, flat ξ a * coeff a e := by
    rcases e with b|⟨c,l⟩
    · simp [coeff,flat,rhs]
    change ρ P ξ z c l = (z ᵥ* P.YOut) c + _
    unfold ρ
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : u.val < l.val
    · simp [flat,coeff,h,h.not_ge,mul_comm]
    · simp [flat,coeff,h,not_lt.mp h,mul_comm]
  let A := fun a (e : D) ↦ coeff a e
  have det : Border.detects A := by
    intro w hw
    let ξ : Increments m R := fun u i ↦ w (i,u)
    have sol : Solves P D 0 ξ := by
      intro e he
      rw [eval,show rhs 0 e = 0 by cases e <;> simp [rhs],zero_add]
      exact congrFun hw ⟨e,he⟩
    exact funext fun a ↦ congrFun (congrFun (kernel _ sol) a.2) a.1
  obtain ⟨q,inj,detect⟩ := Signal.extractSquare A det
  let emb : R × Fin m ↪ Equation m R C :=
    ⟨Subtype.val ∘ q,Subtype.val_injective.comp inj⟩
  refine ⟨Finset.univ.map emb, ?_, by simp, ?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
    exact (q a).property
  intro z ξ η hξ hη
  have zero : flat ξ - flat η = 0 := by
    apply detect
    funext a
    have mem : emb a ∈ Finset.univ.map emb := Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    have h := (hξ _ mem).trans (hη _ mem).symm
    rw [eval,eval] at h
    simp only [Border.evaluate,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (add_left_cancel h)
  exact funext fun u ↦ funext fun i ↦ congrFun (sub_eq_zero.mp zero) (i,u)

/-- Invoke the square system lemma on arbitrary finite index types by taking
the full row and column sets. -/
theorem forbiddenSystems_aux_finite [Fintype S] (P : Data R C S T) (good : Admissible P)
    (D : Finset (Equation m R C)) (free : ∃ a, Sum.inl a ∉ D)
    (kernel : ∀ ξ, Solves P D 0 ξ → ξ = 0)
    (silent : ∀ z, ∃ ξ, Solves P D z ξ ∧ totals ξ ᵥ* P.YIn = 0) : False := by
  obtain ⟨E,sub,size,det⟩ := forbiddenSystems_aux_select P D kernel
  obtain ⟨⟨i,u⟩,miss⟩ := free
  have reads : ∃ b, Sum.inr b ∈ E := by
    by_contra! none
    let rows : R × Fin m ↪ Equation m R C := ⟨Sum.inl,Sum.inl_injective⟩
    have incl : E ⊆ Finset.univ.map rows := by
      rintro (a|b) ha
      · exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
      exact (none b ha).elim
    have eq := Finset.eq_of_subset_of_card_le incl (by simp [size])
    apply miss
    apply sub
    rw [eq]
    exact Finset.mem_map.mpr ⟨(i,u),Finset.mem_univ _,rfl⟩
  let U : Finset R := Finset.univ
  let W : Finset C := Finset.univ
  let e : R ≃ ↥U := ⟨fun i ↦ ⟨i,Finset.mem_univ i⟩,Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let f : C ≃ ↥W := ⟨fun c ↦ ⟨c,Finset.mem_univ c⟩,Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let g : Equation m R C ↪ Equation m U W :=
    (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _))
      (Equiv.prodCongr f (Equiv.refl _))).toEmbedding
  let Q := P.restrict U W
  let pull := fun (ξ : Increments m U) (k : Fin m) (i : R) ↦ ξ k (e i)
  have iff z ξ : Solves Q (E.map g) z ξ ↔ Solves P E z (pull ξ) := by
    have value (a : Equation m R C) :
        Sum.elim (fun b ↦ ξ b.2 b.1) (fun b ↦ ρ Q ξ z b.1 b.2) (g a) =
        Sum.elim (fun b ↦ pull ξ b.2 b.1) (fun b ↦ ρ P (pull ξ) z b.1 b.2) a := by
      rcases a with a | ⟨c,l⟩
      · rfl
      change ρ Q ξ z (f c) l = ρ P (pull ξ) z c l
      unfold ρ
      congr 1
      exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    constructor
    · intro sol a ha
      rw [← value]
      exact sol _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
    intro sol b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    rw [value]
    exact sol _ ha
  have existsSol z : ∃ ξ, Solves Q (E.map g) z ξ ∧ totals ξ ᵥ* Q.YIn = 0 := by
    obtain ⟨η,sol,out⟩ := silent z
    let ξ : Increments m U := fun k a ↦ η k a.val
    refine ⟨ξ,(iff _ _).mpr fun a ha ↦ sol a (sub ha),?_⟩
    funext s
    rw [← congrFun out s]
    unfold vecMul dotProduct
    refine (Fintype.sum_equiv e _ _ ?_).symm
    intro i
    simp only [totals,Finset.sum_apply]
    rfl
  have only z ξ η (hξ : Solves Q (E.map g) z ξ) (hη : Solves Q (E.map g) z η) : ξ = η := by
    have eq := det z _ _ ((iff _ _).mp hξ) ((iff _ _).mp hη)
    exact funext fun k ↦ funext fun a ↦ congrFun (congrFun eq k) a.val
  obtain ⟨⟨c,l⟩,read⟩ := reads
  obtain ⟨z,ξ,hξ,nonzero⟩ := forbiddenSystems P good U W m (Nat.zero_lt_of_lt u.isLt) (E.map g)
    (by simp [U,size]) ⟨f c,l,Finset.mem_map.mpr ⟨.inr (c,l),read,rfl⟩⟩ (by
      intro z
      obtain ⟨η,hη,_⟩ := existsSol z
      exact ⟨η,hη,fun ξ hξ ↦ only _ _ _ hξ hη⟩)
  obtain ⟨η,hη,out⟩ := existsSol z
  exact nonzero ((only _ _ _ hξ hη).symm ▸ out)

end

theorem forbiddenSystems_aux_read {R C S T : Type} [Fintype R] [Fintype T]
    (Q : Data R C S T) {m : ℕ} (p : BottomEnds R T) (ξ : Increments m R)
    (z : T → ZMod 2) (c : C) (l : Fin (m+1)) :
    ρ Q ξ z c l = ϑ Q p (totals ξ) z c + ∑ i, Q.jump i c * φ p ξ z l i := by
  let M : Shared.Signal.Schedule R C (R × Fin m) Unit :=
    ⟨Prod.fst, fun _ ↦ c, fun a ↦ if a.2.val < l.val then 1 else 0, fun _ ↦ 1⟩
  let w := fun a : R × Fin m ↦ ξ a.2 a.1
  have test := Shared.Signal.readTest (asTimed Q) M w ()
  rw [Shared.Signal.collectEval, Shared.Signal.collectEval] at test
  have expansion : ρ Q ξ z c l = (z ᵥ* Q.YOut) c +
      Shared.Border.evaluate
        (Shared.Timed.table (asTimed Q) M.row M.col M.time M.test).entry w () := by
    unfold ρ Shared.Border.evaluate
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u.val < l.val
    · simp [M, w, asTimed, Shared.Timed.table, Shared.Timed.reading,
        Data.A₁, hu, hu.not_ge, mul_comm]
    · simp [M, w, asTimed, Shared.Timed.table, Shared.Timed.reading,
        hu, not_lt.mp hu, mul_comm]
  rw [expansion, test]
  simp only [ϑ, φ, totals, Pi.add_apply, vecMul, dotProduct, Finset.sum_apply,
    Shared.Border.evaluate, Fintype.sum_prod_type, asTimed,
    Shared.Signal.atTest, M, w, Finset.sum_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, ite_apply, Pi.zero_apply]
  have time (i : Fin m) : ((1 : ℤ) ≤ if i.val < l.val then 1 else 0) ↔ i.val < l.val := by
    split <;> omega
  have cancel : ∀ a b u v : ZMod 2, a + b + u + (u + v) = a + (b + v) := by decide
  simp only [time, mul_comm, cancel]
  rfl

end GroupOptimization.DeltaModularIP
end
