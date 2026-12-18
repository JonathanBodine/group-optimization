import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignChart

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}

theorem Basis.idCols (h : Basis A K) (a : TotallyUnimodular A) (i : Fin s) :
    h.table i (K i) = 1 := by
  have eq := nonsing_inv_mul _ (h.invert a)
  exact (congrFun (congrFun eq i) i).trans (Matrix.one_apply_eq _)

def equations (K : Fin s → Fin n) (X Y : Mat ℤ s n) : Mat ℚ (s*n) n :=
  Matrix.of fun l ↦
    let i := (finProdFinEquiv.symm l).1
    let j := (finProdFinEquiv.symm l).2
    Pi.single (K i) (Y i j : ℚ) - Pi.single j (X i j : ℚ)

theorem equations_iff {X Y : Mat ℤ s n} {t : Vec ℚ n} :
    equations K X Y *ᵥ t = 0 ↔ ∀ i j, (Y i j : ℚ) * t (K i) = (X i j : ℚ) * t j := by
  rw [funext_iff, finProdFinEquiv.surjective.forall]
  rw [Prod.forall]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  change equations K X Y (finProdFinEquiv (i,j)) ⬝ᵥ t = 0 ↔ _
  have he : equations K X Y (finProdFinEquiv (i,j)) =
      Pi.single (K i) (Y i j : ℚ) - Pi.single j (X i j : ℚ) := by
    ext u
    simp only [equations,Matrix.of_apply,Equiv.symm_apply_apply]
  rw [he,sub_dotProduct,single_dotProduct,single_dotProduct,sub_eq_zero]

theorem compatible (a : TotallyUnimodular A) (b : TotallyUnimodular B) (hab : Agrees A B)
    (ha : Basis A K) (hb : Basis B K) (hr : (overQ A).rank = s) (hr' : (overQ B).rank = s) :
    ∃ t, equations K ha.table hb.table *ᵥ t = 0 ∧ ∀ j, t j ≠ 0 := by
  obtain ⟨u,v,h⟩ := uniqueSigning s n _ _ (ha.tu a) (hb.tu b) (samePattern a b hab ha hb hr hr')
  refine ⟨fun j ↦ ((v j : ℤ) : ℚ),equations_iff.mpr ?_,fun j ↦ Int.cast_ne_zero.mpr (v j).ne_zero⟩
  intro i j
  have hv := h i (K i)
  rw [ha.idCols a,hb.idCols b,mul_one] at hv
  rw [h]
  have he : (u i : ℤ) * ha.table i j * v j * v (K i) = ha.table i j * v j := by
    rw [show (u i : ℤ) * ha.table i j * v j * v (K i) =
      ((u i : ℤ) * v (K i)) * (ha.table i j * v j) by ring,← hv,one_mul]
  exact_mod_cast he

theorem Basis.zero_iff {F : Type} [CommRing F] (φ : ℤ →+* F) (h : Basis A K)
    (ht : TotallyUnimodular A) (hr : (overQ A).rank = s) (x : Vec F n) :
    A.map φ *ᵥ x = 0 ↔ h.table.map φ *ᵥ x = 0 := by
  constructor
  · intro hx
    have hs : h.rows.map φ *ᵥ x = 0 := funext fun j ↦ congrFun hx (h.row j)
    rw [Basis.table,Matrix.map_mul,← mulVec_mulVec,hs,mulVec_zero]
  intro hx
  rw [← h.reconstruct ht hr,Matrix.map_mul,← mulVec_mulVec,hx,mulVec_zero]

def sign (u : Bool) : ℤ := if u then -1 else 1

theorem sign_sq (u : Bool) : sign u * sign u = 1 := by cases u <;> decide

theorem signed_iff {F : Type} [CommRing F] (φ : ℤ →+* F)
    (a : TotallyUnimodular A) (b : TotallyUnimodular B)
    (ha : Basis A K) (hb : Basis B K) (hr : (overQ A).rank = s) (hr' : (overQ B).rank = s)
    (t : Fin n → Bool) (ht : equations K ha.table hb.table *ᵥ (fun j ↦ (sign (t j) : ℚ)) = 0)
    (x : Vec F n) :
    (A * diagonal (sign ∘ t)).map φ *ᵥ x = 0 ↔ B.map φ *ᵥ x = 0 := by
  let S := diagonal (sign ∘ t)
  let U := diagonal (sign ∘ t ∘ K)
  have eq : ha.table * S = U * hb.table := by
    ext i j
    simp only [S,U,mul_diagonal,diagonal_mul,Function.comp_apply]
    have he : hb.table i j * sign (t (K i)) = ha.table i j * sign (t j) := by
      exact_mod_cast (equations_iff.mp ht i j)
    rw [← he,mul_comm]
  have sq : U * U = 1 := by
    ext i j
    by_cases h : i = j <;> simp [U,diagonal_mul,diagonal_apply,Matrix.one_apply,sign_sq,h]
  rw [Matrix.map_mul,← mulVec_mulVec,ha.zero_iff φ a hr,hb.zero_iff φ b hr',mulVec_mulVec,
    ← Matrix.map_mul,eq,Matrix.map_mul,← mulVec_mulVec]
  constructor
  · intro h
    have he := congrArg (U.map φ *ᵥ ·) h
    rw [mulVec_mulVec,← Matrix.map_mul,sq,Matrix.map_one,one_mulVec,mulVec_zero] at he
    · exact he
    · exact map_zero _
    · exact map_one _
  intro h
  rw [h,mulVec_zero]

end GroupOptimization.GroupConstrainedIP.Resign
