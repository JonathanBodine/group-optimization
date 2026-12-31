import GeneralDeltaIP.BlockChain.Levels

/-! # The reference column makes each new exterior reading a boundary bit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block.Chain

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}
variable {E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)}
  {n : ℕ} {a : Fin n → ↥T} {b : Fin n → outside p T I} {r : outside p T I}

variable (ht : Table U p T f I E) (hs : Stair E a b r)
    (hb : ∀ c : ↥T, Bit U (fiber p c.val) (f c))

include ht hs hb

theorem forward (j : Fin n)
    {x : ι → ZMod 2} (hx : x ∈ U ⊔ Submodule.span (ZMod 2) {extra p T I})
    (hz : ∀ i ∈ level a b r j.val, x i = 0) :
    ∃ y ∈ U, (∀ i ∈ fiber p (a j).val, x i = y i) ∧ x (b j) = f (a j) y := by
  obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  have he (i : ι) (hi : i ∈ region p T) : (y + s • extra p T I) i = y i := by
    rw [Pi.add_apply,Pi.smul_apply,extra_in hi,smul_zero,add_zero]
  have hp : y ∈ center U I := by
    refine ⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
    have h := hz i (Or.inl i.property)
    rwa [Pi.add_apply,Pi.smul_apply,extra_pin i.property,smul_zero,add_zero] at h
  have hm (c : ↥T) {i : ι} (hi : i ∈ fiber p c.val) : i ∈ region p T := by
    change p i ∈ T
    rw [show p i = c.val from hi]
    exact c.property
  have st := hs.step j (readBits f y) (by
    intro c hc
    by_contra hn
    apply hc
    apply (hb c).of_local_zero hy
    intro i hi
    rw [← he i (hm c hi)]
    refine hz i (Or.inr (.inr (.inl ⟨hm c hi,?_⟩)))
    exact fun l hl h ↦ hn ⟨l,hl,Subtype.ext (h.symm.trans hi)⟩)
  rw [ht.read y hp,ht.read y hp] at st
  refine ⟨y,hy,fun i hi ↦ he i (hm (a j) hi),?_⟩
  have h := hz r (Or.inr (.inl rfl))
  rw [Pi.add_apply,Pi.smul_apply,extra_out,smul_eq_mul,mul_one] at h ⊢
  rw [show s = - y r by exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)]
  rw [← sub_eq_add_neg]
  exact st

theorem backward (j : Fin n) {x : ι → ZMod 2} (hx : x ∈ U) :
    ∃ y ∈ U ⊔ Submodule.span (ZMod 2) {extra p T I},
    (∀ i ∈ level a b r j.val, y i = 0) ∧
    (∀ i ∈ fiber p (a j).val, y i = x i) ∧ y (b j) = f (a j) x := by
  obtain ⟨z,hz,he⟩ := ht.lift (a j) x hx
  have hm (c : ↥T) {i : ι} (hi : i ∈ fiber p c.val) : i ∈ region p T := by
    change p i ∈ T
    rw [show p i = c.val from hi]
    exact c.property
  have same (i : ι) (hi : i ∈ fiber p (a j).val) : z i = x i :=
    (he i (hm _ hi)).trans (ite_eq_left hi)
  have bit : f (a j) z = f (a j) x := by
    have hz' := (hb (a j)).of_local_zero (U.sub_mem hz.1 hx) (fun i hi ↦
      sub_eq_zero.mpr (same i hi))
    rwa [map_sub,sub_eq_zero] at hz'
  have only (c : ↥T) (hc : readBits f z c ≠ 0) : a j = c := by
    by_contra hn
    apply hc
    apply (hb c).of_local_zero hz.1
    intro i hi
    rw [he i (hm _ hi),ite_eq_right]
    exact fun hi' ↦ hn (Subtype.ext (hi'.symm.trans hi))
  let y := z - z r • extra p T I
  have at_col (l : Fin n) (hl : l ≤ j) : y (b l) = f (a l) z := by
    have hs' := hs.step l (readBits f z) fun c hc ↦ ⟨j,hl,only c hc⟩
    rw [ht.read z hz,ht.read z hz] at hs'
    simp only [y,Pi.sub_apply,Pi.smul_apply,extra_out,smul_eq_mul,mul_one]
    exact hs'
  have at_in (i : ι) (hi : i ∈ region p T) : y i = z i := by
    simp [y,extra_in hi]
  refine ⟨y,sub_mem (Submodule.mem_sup_left hz.1)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))),
    ?_,fun i hi ↦ (at_in i (hm _ hi)).trans (same i hi),(at_col j le_rfl).trans bit⟩
  rintro i (hi | rfl | ⟨hi,h⟩ | ⟨l,hl,rfl⟩)
  · simpa [y,extra_pin hi] using
      (show z i = 0 from congrFun (LinearMap.mem_ker.mp hz.2) ⟨i,hi⟩)
  · simp [y,extra_out]
  · rw [at_in _ hi,he _ hi,ite_eq_right (h j le_rfl)]
  rw [at_col _ (Nat.le_of_lt hl)]
  exact by_contra fun h ↦ (ne_of_lt hl) (congrArg Fin.val (hs.rows (only (a l) h)).symm)

end GroupOptimization.GeneralDeltaIP.Block.Chain
