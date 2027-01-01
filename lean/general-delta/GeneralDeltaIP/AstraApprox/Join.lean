import GeneralDeltaChallenges.AstraBoundary
import GeneralDeltaIP.TransportPlug.Results
import GeneralDeltaIP.Glue.Section
import GeneralDeltaIP.Trace.Basic

/-! # Claim E.A. The row space of a binary sum, including its exact cut order. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Replication Module

variable {X Y P : Type} {U : Space (X ⊕ P)} {V : Space (Y ⊕ P)}
  {W : Space (X ⊕ Y)} {B : Space P}

theorem mem_join {z : Bits (X ⊕ Y)} :
    z ∈ join U V ↔ ∃ p, Sum.elim (z ∘ Sum.inl) p ∈ U ∧ Sum.elim (z ∘ Sum.inr) p ∈ V := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x ∈ matching U V Sum.inr Sum.inr at hx
    rw [mem_matching,mem_directSum] at hx
    refine ⟨fun i ↦ x (.inl (.inr i)),?_,?_⟩
    · convert hx.1.1 using 1
      funext i
      cases i <;> rfl
    · convert hx.1.2 using 1
      funext i
      cases i with
      | inl => rfl
      | inr i => exact hx.2 i
  rintro ⟨p,hx,hy⟩
  refine ⟨Sum.elim (Sum.elim (z ∘ Sum.inl) p) (Sum.elim (z ∘ Sum.inr) p),
    mem_matching.mpr ⟨mem_directSum.mpr ⟨hx,hy⟩,fun _ ↦ rfl⟩,?_⟩
  funext i
  cases i <;> rfl

def delta (X Y P : Type) : Bits ((X ⊕ P) ⊕ (Y ⊕ P)) →ₗ[ZMod 2] Bits P :=
  read (ZMod 2) (Sum.inl ∘ Sum.inr) - read (ZMod 2) (Sum.inr ∘ Sum.inr)

variable [Fintype X] [Fintype Y] [Fintype P]

private theorem dots (x : Bits (X ⊕ P)) (u : Bits X) (v : Bits P) :
    x ⬝ᵥ Sum.elim u v = (x ∘ Sum.inl) ⬝ᵥ u + (x ∘ Sum.inr) ⬝ᵥ v := by
  rw [dotProduct,Fintype.sum_sum_type]
  rfl

private theorem twice (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem dual_join : dual (join U V) = join (dual U) (dual V) := by
  ext z
  rw [mem_dual,mem_join]
  constructor
  · intro ann
    let d := delta X Y P
    let b : Bits ((X ⊕ P) ⊕ (Y ⊕ P)) →ₗ[ZMod 2] Bits (X ⊕ Y) :=
      read (ZMod 2) (Sum.map Sum.inl Sum.inl)
    let f := (dotProductBilin (ZMod 2) (ZMod 2) z).comp b
    have step (u : Bits (X ⊕ P)) (v : Bits (Y ⊕ P)) :
        f (Sum.elim u v) = z ⬝ᵥ Sum.elim (u ∘ Sum.inl) (v ∘ Sum.inl) := by
      change z ⬝ᵥ b _ = _
      congr 1
      funext i
      cases i <;> rfl
    have kill : ∀ x ∈ directSum U V, d x = 0 → f x = 0 := by
      intro x hx eq
      change z ⬝ᵥ b x = 0
      rw [dotProduct_comm]
      exact ann _ ⟨x,⟨hx,eq⟩,rfl⟩
    obtain ⟨p,hp⟩ := Transport.descendDot (directSum U V) d f kill
    refine ⟨p,mem_dual.mpr ?_,mem_dual.mpr ?_⟩
    · intro u hu
      have eq := hp (Sum.elim u 0) (mem_directSum.mpr ⟨hu,V.zero_mem⟩)
      rw [step] at eq
      change z ⬝ᵥ Sum.elim (u ∘ Sum.inl) 0 = (u ∘ Sum.inr - (0 : Bits P)) ⬝ᵥ p at eq
      rw [dots,dotProduct_zero,add_zero,sub_zero,dotProduct_comm] at eq
      rw [dots,eq,twice]
    intro v hv
    have eq := hp (Sum.elim 0 v) (mem_directSum.mpr ⟨U.zero_mem,hv⟩)
    rw [step] at eq
    change z ⬝ᵥ Sum.elim 0 (v ∘ Sum.inl) = ((0 : Bits P) - v ∘ Sum.inr) ⬝ᵥ p at eq
    rw [dots,dotProduct_zero,zero_add,zero_sub,neg_dotProduct,dotProduct_comm] at eq
    rw [dots,eq,neg_add_cancel]
  rintro ⟨p,hu,hv⟩ x hx
  obtain ⟨q,hx,hy⟩ := mem_join.mp hx
  have hl := mem_dual.mp hu _ hx
  have hr := mem_dual.mp hv _ hy
  rw [dots] at hl hr
  rw [dotProduct,Fintype.sum_sum_type]
  change (x ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) = 0
  change (x ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) + q ⬝ᵥ p = 0 at hl
  change (x ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) + q ⬝ᵥ p = 0 at hr
  rw [eq_neg_of_add_eq_zero_left hl,eq_neg_of_add_eq_zero_left hr,← neg_add,twice,neg_zero]

omit [Fintype X] [Fintype P] in
private theorem privateZero (h : side U B) (u : Bits (X ⊕ P)) (hu : u ∈ U)
    (z : u ∘ Sum.inl = (0 : Bits X)) : u = 0 := by
  have eq : Sum.elim (0 : Bits X) (u ∘ Sum.inr) = u := by
    funext i
    cases i with
    | inl i => exact congrFun z.symm i
    | inr => rfl
  have zero := h.2 (u ∘ Sum.inr) (eq.symm ▸ hu)
  rw [← eq,zero]
  funext i
  cases i <;> rfl

private theorem same_rank {I J : Type} [Fintype I] [Fintype J]
    (A : Space I) (j : J → I) (inj : ∀ u ∈ A, u ∘ j = (0 : Bits J) → u = 0) :
    finrank (ZMod 2) (copies A j) = finrank (ZMod 2) A := by
  have eq : A ⊓ LinearMap.ker (read (ZMod 2) j) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro u h
    exact inj u h.1 h.2
  have d := finrank_map_add_finrank_inf_ker A (read (ZMod 2) j)
  rw [eq,finrank_bot,add_zero] at d
  exact d

omit [Fintype X] [Fintype Y] [Fintype P] in
private theorem shared (hu : side U B) (hv : side V B) :
    copies (matching U V Sum.inr Sum.inr) Sum.inl = U ∧
    copies (matching U V Sum.inr Sum.inr) Sum.inr = V := by
  constructor
  · ext u
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (mem_directSum.mp (mem_matching.mp hz).1).1
    intro h
    have e : (u ∘ Sum.inr : Bits P) ∈ copies V Sum.inr :=
      (hv.1.trans hu.1.symm).symm ▸ (show u ∘ Sum.inr ∈ copies U Sum.inr from ⟨u,h,rfl⟩)
    obtain ⟨v,k,hv⟩ := e
    exact ⟨Sum.elim u v,mem_matching.mpr ⟨mem_directSum.mpr ⟨h,k⟩,congrFun hv.symm⟩,rfl⟩
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (mem_directSum.mp (mem_matching.mp hz).1).2
  intro h
  have e : (v ∘ Sum.inr : Bits P) ∈ copies U Sum.inr :=
    (hu.1.trans hv.1.symm).symm ▸ (show v ∘ Sum.inr ∈ copies V Sum.inr from ⟨v,h,rfl⟩)
  obtain ⟨u,k,hu⟩ := e
  exact ⟨Sum.elim u v,mem_matching.mpr ⟨mem_directSum.mpr ⟨k,h⟩,congrFun hu⟩,rfl⟩

private theorem dimension (hu : side U B) (hv : side V B) :
    finrank (ZMod 2) (join U V) + finrank (ZMod 2) B =
    finrank (ZMod 2) U + finrank (ZMod 2) V := by
  have im : (directSum U V).map (delta X Y P) = B := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨a,b⟩ := mem_directSum.mp hz
      exact B.sub_mem (hu.1 ▸ (show z ∘ Sum.inl ∘ Sum.inr ∈ copies U Sum.inr from ⟨_,a,rfl⟩))
        (hv.1 ▸ (show z ∘ Sum.inr ∘ Sum.inr ∈ copies V Sum.inr from ⟨_,b,rfl⟩))
    intro hp
    rw [← hu.1] at hp
    obtain ⟨u,h,e⟩ := hp
    refine ⟨Sum.elim u 0,mem_directSum.mpr ⟨h,V.zero_mem⟩,?_⟩
    exact (sub_zero (u ∘ Sum.inr)).trans e
  have d := finrank_map_add_finrank_inf_ker (directSum U V) (delta X Y P)
  rw [im,Binary.finrank_directSum,add_comm] at d
  rw [join,same_rank _ _ ?inj]
  · exact d
  case inj =>
    intro z hz he
    obtain ⟨a,b⟩ := mem_directSum.mp (mem_matching.mp hz).1
    have u := privateZero hu _ a (funext fun i ↦ congrFun he (.inl i))
    have v := privateZero hv _ b (funext fun i ↦ congrFun he (.inr i))
    funext i
    cases i with
    | inl i => exact congrFun u i
    | inr i => exact congrFun v i

theorem cut (hu : side U B) (hv : side V B) :
    cutOrder (join U V) (Set.range Sum.inl) = finrank (ZMod 2) B := by
  have he : (Set.range (Sum.inl : X → X ⊕ Y))ᶜ = Set.range Sum.inr := by
    ext i
    cases i <;> simp
  obtain ⟨s,t⟩ := shared hu hv
  have l : copies (join U V) Sum.inl = copies U Sum.inl := by
    nth_rw 2 [← s]
    unfold join copies
    rw [← Submodule.map_comp,← Submodule.map_comp]
    rfl
  have r : copies (join U V) Sum.inr = copies V Sum.inl := by
    nth_rw 2 [← t]
    unfold join copies
    rw [← Submodule.map_comp,← Submodule.map_comp]
    rfl
  rw [cutOrder,he,Trace.finrank_project_range,Trace.finrank_project_range,l,r,
    same_rank _ _ (privateZero hu),same_rank _ _ (privateZero hv),← dimension hu hv]
  omega

theorem rowJoin : RowJoin := by
  intro X Y P _ _ _ U V W B hu hv hb h
  have eq := congrArg dual h
  rw [dual_dual,dual_join,dual_dual,dual_dual] at eq
  rw [eq,cut hu hv]
  exact ⟨rfl,rfl,hb⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary
