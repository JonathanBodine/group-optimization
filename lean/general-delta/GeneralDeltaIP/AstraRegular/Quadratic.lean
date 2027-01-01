import GeneralDeltaChallenges.AstraRegularPins
import GeneralDeltaIP.RepairRank.Results
import Mathlib.Data.Sym.Card

/-! # Majority on the uncharged side and its symmetric-square bound -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins

open Binary Relations PairRepair Block Module Function
open scoped Classical

variable {I : Type} [Fintype I] {U Y W : Space I} {H D O K : Set I}
  {B : Fin 3 → Set I} {k : ℕ}

theorem pairs_mono : Monotone pairs := by
  intro a b h
  unfold pairs
  gcongr

theorem quadratic (Y : Space I) :
    ∃ P : Space I, Y ≤ P ∧ finrank (ZMod 2) P ≤ pairs (finrank (ZMod 2) Y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x * y ∈ P := by
  let b := finBasis (ZMod 2) Y
  let f := fun i ↦ (b i).val
  let g := Sym2.lift ⟨fun i j ↦ f i * f j,fun i j ↦ mul_comm _ _⟩
  let P := Submodule.span (ZMod 2) (Set.range g)
  have both (x y : Y) : x.val * y.val ∈ P := by
    have exp (x : Y) : x.val = ∑ i, b.repr x i • f i := by
      have h := congrArg Y.subtype (b.sum_repr x)
      rw [map_sum] at h
      simpa [f] using h.symm
    rw [exp x,exp y,Finset.sum_mul]
    apply P.sum_mem
    intro i _
    rw [Finset.mul_sum]
    apply P.sum_mem
    intro j _
    rw [smul_mul_assoc,mul_smul_comm]
    exact P.smul_mem _ (P.smul_mem _ (Submodule.subset_span ⟨Sym2.mk i j,rfl⟩))
  refine ⟨P,?_,?_,fun x hx y hy ↦ both ⟨x,hx⟩ ⟨y,hy⟩⟩
  · intro x hx
    have eq : x*x = x := funext fun i ↦ (by decide : ∀ a : ZMod 2, a*a=a) _
    exact eq ▸ (show x*x ∈ P from both ⟨x,hx⟩ ⟨x,hx⟩)
  apply (finrank_range_le_card g).trans
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel,mul_comm]
  exact le_rfl

theorem vote (few : FewPins U O K k H D)
    (listsB : lists (center (center U H) D) O B)
    (charts : ∀ i, chart (center (center U H) D) (B i))
    {d : I} (hd : d ∈ D) {x} (rel : release (center U H) D d x)
    (bad : Exceptional (center (center U H) D) O B x) (y : Fin 3 → Bits I)
    (correct : ∀ i, y i ∈ center (center U H) D ∧ ∀ j ∈ B i, x j = y i j)
    (e : I) (he : e ∈ K) :
    x e = y 0 e * y 1 e + y 1 e * y 2 e + y 2 e * y 0 e := by
  obtain ⟨i,j,ne,first,second⟩ := votes _ _ _ _ _ _ few B listsB charts d hd x rel bad e he
  have bit (a) (ha : agrees (center (center U H) D) (insert e (B a)) x) : x e = y a e := by
    obtain ⟨z,hz,vals⟩ := ha
    have eq : z = y a := sub_eq_zero.mp ((charts a).1 _
      (Submodule.sub_mem _ hz (correct a).1) fun b hb ↦
        sub_eq_zero.mpr ((vals b (Set.mem_insert_of_mem _ hb)).symm.trans ((correct a).2 b hb)))
    exact (vals e (Set.mem_insert _ _)).trans (congrFun eq e)
  exact (by decide : ∀ (u : Fin 3 → ZMod 2) (v : ZMod 2) (a b : Fin 3),
    a ≠ b → v = u a → v = u b → v = u 0 * u 1 + u 1 * u 2 + u 2 * u 0)
    (fun i ↦ y i e) (x e) i j ne (bit i first) (bit j second)

theorem exchange : Exchange := by
  refine ⟨freePins,?_⟩
  intro I _ U O K k H D few W Y
  constructor
  · intro v rel Z
    have sub : Z ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (rel i).1)
    have full : onto Z D := by
      apply (onUnits _ _).mpr
      intro d hd
      exact ⟨_,Submodule.subset_span ⟨⟨d,hd⟩,rfl⟩,(rel ⟨d,hd⟩).2⟩
    have eq : Y ⊔ Z = W := by
      apply le_antisymm (sup_le inf_le_left sub)
      intro x hx
      obtain ⟨z,hz,e⟩ := full x
      exact Submodule.mem_sup.mpr ⟨_,mem_cut.mpr ⟨W.sub_mem hx (sub hz),
        fun i hi ↦ sub_eq_zero.mpr (e i hi).symm⟩,_,hz,sub_add_cancel _ _⟩
    have dim : finrank (ZMod 2) W = k + D.ncard := by
      rw [← (rankRules W D).2.2,(rankRules W D).2.1.mp (freePins _ _ _ _ _ _ few),
        few.valid.2.2.2,add_comm]
    refine ⟨eq,?_,dim⟩
    have le : finrank (ZMod 2) Z ≤ D.ncard := by
      exact (finrank_range_le_card v).trans_eq
        ((Nat.card_eq_fintype_card.symm).trans (Nat.card_coe_set_eq _))
    have rank := Submodule.finrank_sup_add_finrank_inf_eq Y Z
    rw [eq,dim,show finrank (ZMod 2) Y = k from few.valid.2.2.2] at rank
    rw [add_assoc] at rank
    have h := (Nat.add_left_cancel rank).trans_le le
    exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (h.trans_eq (Nat.add_zero _).symm))))
  intro B listsB charts
  obtain ⟨P,inc,bound,both⟩ := quadratic Y
  rw [show finrank (ZMod 2) Y = k from few.valid.2.2.2] at bound
  refine ⟨project P K,Submodule.map_mono inc,(Submodule.finrank_map_le _ _).trans bound,?_⟩
  intro d hd x rel bad
  have val := vote few listsB charts hd rel bad
  refine ⟨?_,val⟩
  choose y mem read using fun i ↦ (charts i).2 x
  have pair (i j) := both _ (mem i) _ (mem j)
  refine ⟨_,P.add_mem (P.add_mem (pair 0 1) (pair 1 2)) (pair 2 0),?_⟩
  exact funext fun e ↦ (val y (fun i ↦ ⟨mem i,fun j hj ↦ (read i j hj).symm⟩)
    e.val e.property).symm

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins
