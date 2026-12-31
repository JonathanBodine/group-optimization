import GeneralDeltaChallenges.PortReader
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

/-! # Integral readers by a unimodular column basis -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix PortMinor PortSign GroupConstrainedIP.MinorBounds

theorem tuRightInverse {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]
    {T : Matrix R L ℤ} (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (T.map (Int.castRingHom ℚ)).row) :
    ∃ U : Matrix L R ℤ, T * U = 1 := by
  classical
  obtain ⟨I,hi⟩ := (independent_iff_square (T.map (Int.castRingHom ℚ))ᵀ).mp full
  rw [← transpose_submatrix,det_transpose] at hi
  change ((T.submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0 at hi
  rw [← Int.cast_det,Int.cast_ne_zero] at hi
  have unit : IsUnit (T.submatrix id I).det := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    refine le_antisymm ?_ (Int.natAbs_pos.mpr hi)
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu R id I
    rw [← hs]
    cases s <;> decide
  let N : Matrix L R ℤ := Matrix.of fun i j ↦ if i = I j then 1 else 0
  have eq : T * N = T.submatrix id I := by
    ext i j
    simp [N,Matrix.mul_apply]
  exact ⟨N * (T.submatrix id I)⁻¹,by rw [← Matrix.mul_assoc,eq,mul_nonsing_inv _ unit]⟩

theorem tuSurjective {L R : Type} [Fintype L] [Fintype R]
    {T : Matrix R L ℤ} (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (T.map (Int.castRingHom ℚ)).row) :
    Function.Surjective T.mulVec := by
  classical
  obtain ⟨U,eq⟩ := tuRightInverse tu full
  intro y
  exact ⟨U *ᵥ y,by rw [mulVec_mulVec,eq,one_mulVec]⟩

theorem reader : Reader := by
  intro L _ r t T a b u v h lk
  cases h with
  | none tu full =>
    refine ⟨0,0,lk,?_,mulVec_zero _,mulVec_zero _,⟨zero_dotProduct _,zero_dotProduct _⟩,
      .inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    intro t s w hs hw
    rw [hs rfl,hw rfl]
    exact .none tu full
  | edge a u tu full =>
    obtain ⟨x,hx⟩ := tuSurjective tu full (Fin.cons 1 (0 : Fin r → ℤ))
    refine ⟨x,0,lk,?_,funext fun i ↦ congrFun hx i.succ,mulVec_zero _,
      ⟨zero_dotProduct _,dotProduct_zero _⟩,.inr (congrFun hx 0),.inl ⟨rfl,rfl⟩⟩
    intro t s w _ hw
    rw [hw rfl]
    exact .edge a s tu full
  | pair a b u v tu full =>
    have twins : (twin T a b).IsTotallyUnimodular := tu.submatrix id Sum.inl
    obtain ⟨x,hx⟩ := tuSurjective twins full (Fin.cons 1 (Fin.cons 0 (0 : Fin r → ℤ)))
    obtain ⟨y,hy⟩ := tuSurjective twins full (Fin.cons 0 (Fin.cons 1 (0 : Fin r → ℤ)))
    exact ⟨x,y,lk,fun s w _ _ ↦ .pair a b s w tu full,
      funext fun i ↦ congrFun hx i.succ.succ,funext fun i ↦ congrFun hy i.succ.succ,
      ⟨congrFun hx (Fin.succ 0),congrFun hy 0⟩,.inr (congrFun hx 0),.inr (congrFun hy (Fin.succ 0))⟩

end GroupOptimization.GeneralDeltaIP.PortMap
