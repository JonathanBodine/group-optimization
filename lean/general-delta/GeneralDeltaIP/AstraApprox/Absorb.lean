import GeneralDeltaChallenges.AstraAbsorb

/-! # Claim 10.A. Correct the discrepancies by a sum of center vectors with disjoint supports. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Center

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Boundary

variable {J C Z : Type} [AddCommGroup Z] [Module (ZMod 2) Z]
  {P X Q : J → Type}

namespace Star

variable (S : Star Z C X P) (f : ∀ j, Q j → P j)

theorem lifts (j : J) (p : Bits (P j)) :
    (∃ z ∈ S.H, S.trace j z = p) ↔ ∃ x, Sum.elim x p ∈ S.U j := by
  change p ∈ S.H.map (S.trace j) ↔ _
  rw [← (S.side j).1]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨u ∘ Sum.inl,?_⟩
    change u ∈ S.U j at hu
    convert hu using 1
    funext i
    cases i <;> rfl
  rintro ⟨x,hx⟩
  exact ⟨_,hx,rfl⟩

theorem uniqueTrace (j : J) {x : Bits (X j)} {p q : Bits (P j)}
    (a : Sum.elim x p ∈ S.U j) (b : Sum.elim x q ∈ S.U j) : p = q := by
  apply sub_eq_zero.mp
  apply (S.side j).2
  convert (S.U j).sub_mem a b using 1
  funext i
  cases i <;> simp

theorem uniqueWing (j : J) (x : Bits (X j)) (p q : Bits (Q j)) :
    S.wing f j x p → S.wing f j x q → p = q := by
  rintro ⟨a,u,rfl⟩ ⟨b,v,rfl⟩
  rw [S.uniqueTrace j u v]

theorem extend (z : Z) (h : z ∈ S.H) :
    ∃ x : ∀ i, Bits (X i), ∀ j, S.wing f j (x j) (takePort f j (S.trace j z)) := by
  choose x hx using fun j ↦ (S.lifts j _).mp ⟨z,h,rfl⟩
  exact ⟨x,fun j ↦ ⟨_,hx j,rfl⟩⟩

theorem correct (h : S.absorbs f) (z : Z) (hz : z ∈ S.H) (j : J)
    {x : Bits (X j)} (a : S.wing f j x (takePort f j (S.trace j z))) :
    ∃ w ∈ S.H, S.edge w = 0 ∧ (∀ i, i ≠ j → S.trace i w = 0) ∧
      Sum.elim x (S.trace j (z-w)) ∈ S.U j := by
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨u,hu,rfl⟩ := (S.lifts j _).mpr ⟨x,hp⟩
  obtain ⟨w,hw,g,b,c⟩ := (h j (z-u) (S.H.sub_mem hz hu)).mp
    (by rw [map_sub,map_sub,e,sub_self])
  refine ⟨w,hw,g,c,?_⟩
  rw [map_sub,b,map_sub,sub_sub_cancel]
  exact hp

theorem preserved [Fintype J] (h : S.absorbs f) (c : Bits C) (x : ∀ j, Bits (X j)) :
    S.joint c x ↔ S.projected f c x := by
  constructor
  · rintro ⟨z,hz,e,p⟩
    exact ⟨z,hz,e,fun j ↦ ⟨_,p j,rfl⟩⟩
  rintro ⟨z,hz,rfl,p⟩
  choose w hw a b u using fun j ↦ S.correct f h z hz j (p j)
  refine ⟨z - ∑ i, w i,S.H.sub_mem hz (S.H.sum_mem fun i _ ↦ hw i),?_,?_⟩
  · simp [map_sum,a]
  intro j
  rw [map_sub,map_sum,Finset.sum_eq_single j]
  · rw [← map_sub]
    exact u j
  · exact fun i _ ne ↦ b i j ne.symm
  simp

end Star

namespace Star

variable (S : Star Z C X P) (f : ∀ j, Q j → P j)

theorem images (j : J) (q : Bits (Q j)) :
    (q ∈ S.allowed f j ↔ ∃ z ∈ S.H, takePort f j (S.trace j z) = q) ∧
    (q ∈ S.allowed f j ↔ ∃ x, S.wing f j x q) := by
  have h : q ∈ S.allowed f j ↔ ∃ z ∈ S.H, takePort f j (S.trace j z) = q := by
    rw [allowed,← Submodule.map_comp]
    rfl
  refine ⟨h,h.trans ?_⟩
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx⟩ := (S.lifts j _).mp ⟨z,hz,rfl⟩
    exact ⟨x,_,hx,rfl⟩
  rintro ⟨x,p,hp,rfl⟩
  obtain ⟨z,hz,rfl⟩ := (S.lifts j _).mpr ⟨x,hp⟩
  exact ⟨z,hz,rfl⟩

theorem projection (j : J) (u : Bits (X j)) :
    (∃ c x, S.joint c x ∧ x j = u) ↔ ∃ p, S.wing f j u p := by
  constructor
  · rintro ⟨c,x,⟨z,_,_,a⟩,rfl⟩
    exact ⟨_,_,a j,rfl⟩
  rintro ⟨_,p,hp,rfl⟩
  obtain ⟨z,hz,rfl⟩ := (S.lifts j _).mpr ⟨u,hp⟩
  choose x hx using fun i ↦ (S.lifts i _).mp ⟨z,hz,rfl⟩
  refine ⟨S.edge z,Function.update x j u,⟨z,hz,rfl,?_⟩,Function.update_self ..⟩
  intro i
  by_cases e : i = j
  · subst i
    rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact hx i

theorem fiber (h : S.absorbs f) (j : J) (u : Bits (X j)) :
    (∃ x, S.joint 0 x ∧ x j = u ∧ ∀ i, i ≠ j → x i = 0) ↔ S.wing f j u 0 := by
  constructor
  · rintro ⟨x,⟨z,hz,e,a⟩,rfl,v⟩
    refine ⟨_,a j,(h j z hz).mpr ⟨z,hz,e,rfl,?_⟩⟩
    intro i ne
    apply (S.side i).2
    simpa only [v i ne] using a i
  rintro ⟨p,hp,q⟩
  obtain ⟨z,hz,rfl⟩ := (S.lifts j _).mpr ⟨u,hp⟩
  obtain ⟨w,hw,g,e,b⟩ := (h j z hz).mp q
  refine ⟨Function.update 0 j u,⟨w,hw,g,?_⟩,Function.update_self ..,
    fun i ne ↦ Function.update_of_ne ne ..⟩
  intro i
  by_cases ne : i = j
  · subst i
    rwa [Function.update_self,e]
  rw [Function.update_of_ne ne,b i ne]
  convert (S.U i).zero_mem using 1
  funext k
  cases k <;> rfl

end Star

theorem absorb : Absorb := by
  intro J C Z _ _ _ P X Q S f h
  exact ⟨S.preserved f h,S.images f,S.uniqueWing f,
    fun j u ↦ ⟨S.projection f j u,S.fiber f h j u⟩,S.extend f⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Center
