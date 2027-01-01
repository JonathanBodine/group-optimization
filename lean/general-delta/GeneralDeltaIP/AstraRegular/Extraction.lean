import GeneralDeltaIP.AstraRegular.Star

/-! # Extracting a minor in the fixed private basis -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget

open Binary Relations Device Function Block
open scoped Classical

variable {E I : Type} {R : Relations.Rel E I}

variable {D : Normal R} {a b : Form I}

theorem direct (all : ∀ m ∈ marked R, ∃ e, part D e = m) : Direct D := by
  choose l read using fun m : marked R ↦ all m.val m.property
  refine ⟨l,fun m n eq ↦ Subtype.ext ((read m).symm.trans
    ((congrArg (part D) eq).trans (read n))),?_,?_⟩
  · intro m hm
    exact m.property.1 ((read m).symm.trans (private_sub D hm))
  intro z
  refine ⟨⟨_,quiet D z,D.zero z⟩,?_⟩
  intro x hx m
  rw [forced D Set.Subset.rfl hx]
  exact DFunLike.congr_fun (read m) _

private theorem fresh [Fintype E] {x : Bits E} (nz : signal D x ≠ 0)
    (miss : ∀ e, part D e ≠ signal D x) (a : Form I) :
    ∃ i ∈ support x, part D i ≠ 0 ∧ part D i ≠ a := by
  by_contra! only
  let w : E → ZMod 2 := fun i ↦ if part D i = 0 then 0 else x i
  have eq : signal D x = (∑ i, w i) • a := by
    apply LinearMap.ext
    intro z
    change (∑ i, x i * part D i z) = (∑ i, w i) * a z
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases zero : part D i = 0
    · simp [zero,w]
    by_cases live : x i ≠ 0
    · simp only [w,ite_eq_right zero,only i live zero]
    simp [w,not_ne_iff.mp live]
  have hit : ∃ i, w i ≠ 0 := by
    by_contra! no
    exact nz (by rw [eq]; simp [no])
  obtain ⟨i,hi⟩ := hit
  have nonzero : part D i ≠ 0 := fun h ↦ hi (by simp [w,h])
  have live : x i ≠ 0 := fun h ↦ hi (by simp [w,h])
  have sum : (∑ i, w i) ≠ 0 := fun h ↦ nz (by rw [eq,h,zero_smul])
  rw [(by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ sum,one_smul] at eq
  exact miss i ((only i live nonzero).trans eq.symm)

private theorem binary [Fintype I] (few : Fintype.card I ≤ 2)
    (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) (m : Form I) (nm : m ≠ 0) :
    m = a ∨ m = b ∨ m = a+b := by
  let _ := Fintype.ofInjective (fun a : Form I ↦ (a : Bits I → ZMod 2)) DFunLike.coe_injective
  have size : Nat.card (Form I) ≤ 4 := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),
      Module.finrank_linearMap,Module.finrank_self,mul_one,Module.finrank_pi,ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) few
  have nz : a+b ≠ 0 := fun h ↦ ne (LinearMap.ext fun z ↦
    (by decide : ∀ u v : ZMod 2, u+v=0 → u=v) _ _ (DFunLike.congr_fun h z))
  have eq : ({0,a,b,a+b} : Set (Form I)) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    have p : a ≠ a+b := fun e ↦ nb (add_left_cancel (e.symm.trans (add_zero _).symm))
    have q : b ≠ a+b := fun e ↦ na (add_right_cancel (e.symm.trans (zero_add _).symm))
    simpa [ne,na.symm,nb.symm,nz.symm,p,q] using size
  have h : m ∈ ({0,a,b,a+b} : Set (Form I)) := eq.symm ▸ Set.mem_univ _
  exact h.resolve_left nm

private theorem bridge [Fintype E] {x : Bits E}
    (el : Pair.Elementary (dual (fiberZero R)) x)
    {i j} (si : i ∈ support x) (sj : j ∈ support x)
    (hi : part D i = a) (hj : part D j = b)
    (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b)
    (values : ∀ e, part D e = 0 ∨ part D e = a ∨ part D e = b) : Mixed D a b := by
  by_contra notMixed
  obtain ⟨S,left,right,proj⟩ := split D na nb ne values notMixed
  have inside : i ∈ S := by
    by_contra h
    exact ne (hi.symm.trans ((right i h).resolve_left (hi.symm ▸ na)))
  have outside : j ∉ S := by
    intro h
    exact ne ((left j h).resolve_left (hj.symm ▸ nb) |>.symm.trans hj)
  have closed : Clique.ClosedOn (dual (fiberZero R)) S := by
    intro u hu
    apply mem_dual.mpr
    intro v hv
    rw [Words.dot]
    apply mem_dual.mp hu
    rw [private_eq D] at hv ⊢
    obtain ⟨t,rfl⟩ := hv
    exact ⟨_,proj t⟩
  exact outside (((Rows.intact closed el).resolve_right fun h ↦
    Set.disjoint_left.mp h si inside) sj)

theorem extraction : Extraction := by
  intro E I _ _ R full few
  refine ⟨normal full,fun D ↦ ⟨?_,?_⟩⟩
  · by_cases all : ∀ m ∈ marked R, ∃ e, part D e = m
    · exact .inl (direct all)
    right
    push Not at all
    obtain ⟨m,hm,absent⟩ := all
    obtain ⟨x,el,_,read⟩ := (detection R full _ _ hm.1).mp hm
    have eq : signal D x = m := LinearMap.ext fun z ↦ read _ (quiet D z)
    have choose := fresh (D := D) (x := x) (eq.symm ▸ hm.1) (fun e ↦ (absent e).trans_eq eq.symm)
    obtain ⟨i,si,na,_⟩ := choose 0
    let a := part D i
    obtain ⟨j,sj,nb,ne⟩ := choose a
    let b := part D j
    have classify := binary few na nb ne.symm
    have sum : m = a+b := ((classify m hm.1).resolve_left (absent i).symm).resolve_left
      (absent j).symm
    have vals (e) : part D e = 0 ∨ part D e = a ∨ part D e = b := by
      by_cases z : part D e = 0
      · exact .inl z
      exact .inr ((classify _ z).imp_right fun h ↦ h.resolve_right
        (fun e' ↦ absent e (e'.trans sum.symm)))
    have mix := bridge el si sj rfl rfl na nb ne.symm vals
    obtain ⟨Q,u,v,w,spec⟩ := minor na nb ne.symm mix
    refine ⟨a,b,Q,u,v,w,ne.symm,?_,spec⟩
    · exact Set.Subset.antisymm (fun _ h ↦ classify _ h.1)
        (Set.insert_subset (part_mark D i na) (Set.insert_subset (part_mark D j nb)
          (Set.singleton_subset_iff.mpr (sum ▸ hm))))
  intro a b ne eq
  have ma : a ∈ marked R := by rw [eq]; simp
  have mb : b ∈ marked R := by rw [eq]; simp
  apply split D ma.1 mb.1 ne
  · intro e
    by_cases z : part D e = 0
    · exact .inl z
    exact .inr (eq.subset (part_mark D _ z))
  intro mix
  have h := eq.subset (sum_mark ma.1 mb.1 ne mix)
  rcases h with e|e
  · exact mb.1 (add_left_cancel ((show a+b = a from e).trans (add_zero _).symm))
  exact ma.1 (add_right_cancel ((show a+b = b from e).trans (zero_add _).symm))

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget
