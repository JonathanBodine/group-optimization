import GeneralDeltaChallenges.LaminarColors

/-! # Bounding the rank of corrections by column colors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations PairRepair Module Function
open scoped Classical

namespace ColorsProof

variable {I J : Type} {f : J → Bits I} {P : Set (Set I)} {K : Set I} {U R : Set J}

abbrev Label (P : Set (Set I)) (U : Set J) (K : Set I) :=
  ↥P × Set ↥P × Bits ↥U × Set (↥P × ↥K)

/-- Include all test results, even for test points outside the chosen part. -/
def label (f : J → Bits I) (R U : Set J) (P : Set (Set I)) (K : Set I)
    (A : P) (x : I) : Label P U K :=
  (A,{B | B.val ∈ tag f R P K A.val x},fun j ↦ f j.val x,
    {p | distinguish f (group f R A.val p.1.val) x p.2.val})

theorem read {A B : P} {x y : I}
    (h : label f R U P K A x = label f R U P K B y) :
    A = B ∧ sameCode f R U P K A.val x y := by
  unfold label at h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  obtain ⟨tags,h⟩ := Prod.mk.inj h
  obtain ⟨values,tests⟩ := Prod.mk.inj h
  refine ⟨rfl,?_,fun j hj ↦ congrFun values ⟨j,hj⟩,fun C hc z hz ↦
    Set.ext_iff.mp tests (⟨C,hc⟩,⟨z,hz.1⟩)⟩
  ext C
  by_cases hc : C ∈ P
  · exact Set.ext_iff.mp tags ⟨C,hc⟩
  have ne : C ≠ A.val := fun eq ↦ hc (eq.symm ▸ A.property)
  simp [tag,ne,hc]

theorem count [Fintype I] [Fintype J] (small : U.ncard ≤ 2 * P.ncard^2)
    (few : K.ncard ≤ 2 * P.ncard^3) :
    Fintype.card (Option (Label P U K)) ≤ colorBound P.ncard := by
  have size (α : Type) [Fintype α] (S : Set α) : Fintype.card ↥S = S.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  simp only [Label,Bits,Fintype.card_option,Fintype.card_prod,Fintype.card_set,
    Fintype.card_fun,ZMod.card,size,colorBound]
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ few))))) _

/-- Every error row is the pullback of a function on the color set. -/
theorem cost [Fintype I] {C : Type} [Fintype C] (q : I → C)
    (z : J → Bits I) (R : Set J)
    (same : ∀ i ∈ R, ∀ x y, q x = q y → z i x = z i y) :
    finrank (ZMod 2) (rows z R) ≤ Fintype.card C := by
  let L := Replication.read (ZMod 2) q
  have sub : rows z R ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let v : Bits C := fun c ↦ if h : c ∈ Set.range q then z i h.choose else 0
    refine ⟨v,funext fun x ↦ ?_⟩
    change v (q x) = z i x
    have hx := Set.mem_range_self (f := q) x
    rw [show v (q x) = _ from dite_eq_left hx]
    exact same i hi _ _ hx.choose_spec
  exact ((Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le L)).trans_eq
    (finrank_pi (R := ZMod 2))

end ColorsProof

open ColorsProof

theorem byColors : ByColors := by
  intro I J _ _ f g R U P K small few inside agree
  have part (x : I) (hx : x ∈ ⋃₀ P) : ∃ A : P, x ∈ A.val := by
    obtain ⟨A,ha,mem⟩ := hx
    exact ⟨⟨A,ha⟩,mem⟩
  let q (x : I) : Option (Label P U K) :=
    if hx : x ∈ ⋃₀ P then some (label f R U P K (part x hx).choose x) else none
  unfold edit
  apply le_trans _ (count small few)
  apply cost q
  intro i hi x y eq
  have off (z) (hz : z ∉ ⋃₀ P) : g i z = 0 :=
    by_contra fun ne ↦ hz (inside i hi ne)
  by_cases hx : x ∈ ⋃₀ P <;> by_cases hy : y ∈ ⋃₀ P
  · simp only [q,dite_eq_left hx,dite_eq_left hy,Option.some.injEq] at eq
    obtain ⟨same,code⟩ := ColorsProof.read eq
    have mem := (part y hy).choose_spec
    rw [← same] at mem
    simp only [Pi.sub_apply,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    exact agree i hi _ (part x hx).choose.property x (part x hx).choose_spec y mem code
  · simp only [q,dite_eq_left hx,dite_eq_right hy,reduceCtorEq] at eq
  · simp only [q,dite_eq_right hx,dite_eq_left hy,reduceCtorEq] at eq
  simp [hx,hy,off x hx,off y hy]

end GroupOptimization.GeneralDeltaIP.Laminar
