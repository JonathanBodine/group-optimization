import GeneralDeltaIP.AstraRegular.Localized
import GeneralDeltaIP.Binary.Duality

/-! # Changing parameters and expanding rectangles of the linking pairing -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link.Local

open Matrix Binary Function
open scoped Classical

variable {p r : ℕ} [Fact p.Prime] {E : Type} {A : Matrix (Fin r) E (O p)}
  {V : Submodule (ZMod p) (E → ZMod p)}

theorem change : Change := by
  intro p r _ E _ A V l Q unit
  let B := Q.map (red p)
  have b : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have d : (red p) Q.det = B.det := RingHom.map_det _ _
    rw [← d]
    exact unit.map (red p)
  have inj := Matrix.vecMul_injective_of_isUnit b
  have eq (t) : word (Q*A) t = word A (t ᵥ* B) := by
    rw [word,word,Matrix.map_mul,vecMul_vecMul]
  refine ⟨⟨fun _ _ h ↦ inj (l.1 (by rwa [← eq,← eq])),?_⟩,?_,?_⟩
  · intro y
    rw [l.2]
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨s,rfl⟩ := Finite.surjective_of_injective inj t
      exact ⟨s,eq s⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,(eq t).symm⟩
  · intro I
    rw [submatrix_mul Q A id id I Function.bijective_id,submatrix_id_id,det_mul]
  intro t
  refine ⟨eq t,?_⟩
  intro x hx hd
  rw [eq] at hd
  have support (e) (he : word A (t ᵥ* B) e ≠ 0) : digit x e = 0 := by
    have h : x e = 0 := not_ne_iff.mp fun h ↦ he (hd e h)
    simp [digit,h]
  have rd : red p ∘ (digit t ᵥ* Q) = t ᵥ* B := by
    funext i
    rw [Function.comp_apply,RingHom.map_vecMul,reduce_digit]
  obtain ⟨z,hz,hval⟩ := representatives A V l x hx _ _ _ (reduce_digit x) rd support
  rw [← dotProduct_mulVec,mulVec_mulVec] at hz
  rw [hval,link,hz]
  exact congrArg _ (mul_left_cancel₀ (pn p)
    (divide_spec (by rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul])).symm)

variable {I J : Type} [Fintype I] [Fintype J]

def combine (a : I → ZMod p) (x : I → E → ZMod p) :=
  ∑ i, digit a i • digit (x i)

theorem reduce_combine (a : I → ZMod p) (x : I → E → ZMod p) :
    red p ∘ combine a x = ∑ i, a i • x i := by
  funext e
  simp [combine,digit,Finset.sum_apply]

theorem rectangle : Rectangle := by
  intro p r _ E I J _ _ _ A V l x t hx hd a b X T
  have mem : X ∈ dual V := (dual V).sum_mem fun i _ ↦ (dual V).smul_mem _ (hx i)
  have eq : word A T = ∑ j, b j • word A (t j) := by
    unfold T word
    rw [← mulVec_transpose,mulVec_sum]
    simp only [mulVec_smul,mulVec_transpose]
  have zero (i e) (hne : word A T e ≠ 0) : x i e = 0 := by
    by_contra ne
    apply hne
    rw [eq,Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Pi.smul_apply,hd i j e ne,smul_zero]
  refine ⟨mem,eq,?_,?_⟩
  · intro e he
    by_contra h
    exact he (by simp [X,Finset.sum_apply,fun i ↦ zero i e h])
  have hs (e) (he : word A T e ≠ 0) : combine a x e = 0 := by
    simp [combine,Finset.sum_apply,digit,fun i ↦ zero i e he]
  obtain ⟨z,hz,val⟩ := representatives A V l X mem T _ _ (reduce_combine a x)
    (reduce_combine b t) hs
  have entries (i j) := representatives A V l (x i) (hx i) (t j) _ _
    (reduce_digit _) (reduce_digit _) (by
      intro e ne
      have h : x i e = 0 := not_ne_iff.mp fun h ↦ ne (hd i j e h)
      simp [digit,h])
  choose w num values using entries
  have aux : z = ∑ i, ∑ j, digit a i * digit b j * w i j := by
    apply mul_left_cancel₀ (pn p)
    rw [← hz,combine,combine,mulVec_sum,dotProduct_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,num]
    ring
  simp [val,aux,values,digit]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link.Local
