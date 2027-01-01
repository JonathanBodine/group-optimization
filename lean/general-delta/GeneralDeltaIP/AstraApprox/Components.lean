import GeneralDeltaChallenges.AstraComponents

/-! # Claim 10.B. Cuts on the parallel copies and the two spaces of each component. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Center

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Boundary

variable {I J C Z : Type} {P : J → Type} {X Q : I → Type}

namespace Charts

variable (S : Charts C Z X Q P)

theorem compose (c : Bits C) (x : ∀ i, Bits (X i)) :
    S.original c x ↔ ∃ z, cutAt S.edge z = c ∧ S.compatible z x := by
  constructor
  · rintro ⟨z,e,h⟩
    refine ⟨z,e,fun i ↦ ?_⟩
    obtain ⟨b,p⟩ := h i
    exact ⟨b,S.coeff i z,p,S.copies i z⟩
  rintro ⟨z,e,h⟩
  refine ⟨z,e,fun i ↦ ?_⟩
  obtain ⟨b,u,p,q⟩ := h i
  rw [S.portBasis i (q.trans (S.copies i z).symm)] at p
  exact ⟨b,p⟩

theorem extendsCut (z : Bits Z) : ∃ x, S.compatible z x := by
  refine ⟨fun i ↦ S.coeff i z ᵥ* S.A i,fun i ↦ ⟨0,_,?_,S.copies i z⟩⟩
  simp

theorem determined (i : I) (v : Bits (X i)) (p q : Bits (Q i)) :
    S.localWord i v p → S.localWord i v q → p = q := by
  rintro ⟨b,u,e,rfl⟩ ⟨c,v,g,rfl⟩
  rw [S.independent i b c u v (e.symm.trans g)]

theorem coeff_zero (i : I) (z : Bits Z) (h : cutAt (S.port (S.parent i)) z = 0) :
    S.coeff i z = 0 := by
  apply S.portBasis i
  dsimp only
  rw [S.copies,zero_vecMul]
  exact funext fun k ↦ congrFun h (S.f i k)

theorem componentSection (i : I) (v : Bits (X i)) :
    (∃ x, S.original 0 x ∧ x i = v ∧ ∀ l, l ≠ i → x l = 0) ↔ ∃ b, v = b ᵥ* S.T i := by
  constructor
  · rintro ⟨x,⟨z,hz,h⟩,rfl,zero⟩
    obtain ⟨b,w⟩ := h i
    have eq : cutAt (S.port (S.parent i)) z = 0 := by
      refine S.reduced _ _ hz ?_
      intro j ne
      refine S.detect _ z ?_
      intro l pl
      obtain ⟨c,e⟩ := h l
      apply S.independent l c 0 _ 0
      rw [← e,zero l (by rintro rfl; exact ne pl.symm)]
      simp
    rw [S.coeff_zero _ _ eq,zero_vecMul,add_zero] at w
    exact ⟨b,w⟩
  rintro ⟨b,rfl⟩
  refine ⟨Function.update 0 i (b ᵥ* S.T i),
    ⟨0,by funext k; simp [cutAt],?_⟩,Function.update_self ..,
      fun l ne ↦ Function.update_of_ne ne ..⟩
  intro l
  simp only [S.coeff_zero l 0 (by funext k; simp [cutAt]),zero_vecMul,add_zero]
  by_cases ne : l = i
  · subst l
    exact ⟨b,Function.update_self ..⟩
  exact ⟨0,by rw [Function.update_of_ne ne,zero_vecMul]; rfl⟩

theorem componentProjection (i : I) (v : Bits (X i)) :
    (∃ c x, S.original c x ∧ x i = v) ↔ ∃ b u, v = b ᵥ* S.T i + u ᵥ* S.A i := by
  constructor
  · rintro ⟨c,x,⟨z,_,h⟩,rfl⟩
    obtain ⟨b,w⟩ := h i
    exact ⟨b,_,w⟩
  rintro ⟨b,u,rfl⟩
  obtain ⟨z,rfl⟩ := S.onto i u
  let t : ∀ j, Bits (Fin (S.t j)) := Function.update 0 i b
  refine ⟨_,fun j ↦ t j ᵥ* S.T j + S.coeff j z ᵥ* S.A j,
    ⟨z,rfl,fun j ↦ ⟨_,rfl⟩⟩,?_⟩
  simp [t]

end Charts

theorem components : Components := by
  intro I J C Z P X Q S
  exact ⟨S.compose,S.extendsCut,fun i v ↦ ⟨S.componentSection i v,S.componentProjection i v⟩,
    S.determined⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Center
