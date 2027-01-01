import GeneralDeltaIP.Paper5.TensorTwo
import GeneralDeltaIP.CubeReturn.Results

/-! # Simultaneous escape from the remaining prime fields by the earlier coprime test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {p d : ℕ}

theorem multiDegree {I : Type} {G : I → Type} [∀ i, AddCommGroup (G i)]
    {f : (i : I) → Finset V → G i} (deg : ∀ i, Degree d (f i)) :
    Degree d (fun X i ↦ f i X) := by
  unfold Degree at deg
  choose w bound eq using deg
  refine ⟨fun S i ↦ w i S,fun S h ↦ funext fun i ↦ bound i S h,?_⟩
  intro S
  funext i
  simp [eq,evaluate,Finset.sum_apply]

theorem sameBits (d : ℕ) : UnaryMap (fun X : Finset V ↦ (univ : Finset (Fin d)) ×ˢ X) := by
  rintro ⟨i,v⟩
  exact ⟨{v},by simp,fun X Y h ↦ by simp [h v (by simp)]⟩

theorem tensorDegree (A : (Fin d → V) → ZMod p) :
    Degree d (fun X ↦ tensor A (univ ×ˢ X)) := by
  let t (u : Fin d → V) (X : Finset V) :=
    if ∀ i, (i,u i) ∈ ((univ : Finset (Fin d)) ×ˢ X) then A u else 0
  refine Degree.sum (s := univ) (f := t) ?_
  intro u _
  apply localDegree (univ.image u)
  · exact card_image_le.trans (by simp)
  intro X Y h
  have eq : (∀ i, u i ∈ X) ↔ (∀ i, u i ∈ Y) :=
    forall_congr' fun i ↦ h _ (mem_image_of_mem u (mem_univ i))
  simp [t,eq]

theorem tensorChange (hd : 1 ≤ d) (A : (Fin d → V) → ZMod p)
    (diag : ∀ v, A (fun _ ↦ v) ≠ 0) (i : V) :
    tensor A (univ ×ˢ ({i} : Finset V)) ≠ tensor A (univ ×ˢ (∅ : Finset V)) := by
  have z : tensor A (univ ×ˢ (∅ : Finset V)) = 0 := by
    apply sum_eq_zero
    intro u _
    exact ite_eq_right fun h ↦ notMem_empty _ (mem_product.mp (h ⟨0,hd⟩)).2
  rw [z,tensor,Fintype.sum_eq_single (fun _ ↦ i)]
  · simpa using diag i
  exact fun u ne ↦ ite_eq_right fun h ↦
    ne (funext fun j ↦ mem_singleton.mp (mem_product.mp (h j)).2)

theorem avoidPrime (hp : p.Prime) (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q)
    (out : p ∉ S) : p.Coprime (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    refine Nat.Coprime.mul_right ?_ (ih (fun q h ↦ pr q (mem_insert_of_mem h))
      (fun h ↦ out (mem_insert_of_mem h)))
    exact hp.coprime_iff_not_dvd.mpr fun h ↦ out (mem_insert.mpr
      (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (pr i (mem_insert_self _ _))).mp h)))

theorem killedPrime (p : ℕ) (x : ZMod p) : p • x = 0 := by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

end GroupOptimization.GeneralDeltaIP.Paper.S5
