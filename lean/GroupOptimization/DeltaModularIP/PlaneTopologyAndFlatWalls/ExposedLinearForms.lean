import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ExposedLinearFormsHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.SplitsAndComponents
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {Y : Type} [Fintype Y] (V : BinarySpace Y)

private theorem exposedLinearForms_aux_dual (hV : PlaneWall.ConnectedSpace V) :
    PlaneWall.ConnectedSpace (dual V) := by
  refine ⟨hV.1,fun x hx ↦ by simpa using hx,fun S hs hn hc ↦ hV.2.2 S hs hn ?_⟩
  have h := ((splitsAndComponents (dual V)).1 S
    ((exposedLinearForms_aux_split _ _).mpr hc)).1
  rw [dual_eq,dual_eq,Shared.Binary.dual_dual] at h
  exact (exposedLinearForms_aux_split _ _).mp h

open Shared.Relations in
private theorem exposedLinearForms_aux_both (hc : PlaneWall.ConnectedSpace V)
    (f g : V →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ t : V, Elementary V t.val ∧ f t = 1 ∧ g t = 1 := by
  -- Append the first reading. Elementary words carrying it span the
  -- component on which it is read.
  let L : V →ₗ[ZMod 2] (Option Y → ZMod 2) :=
    { toFun := fun x i ↦ i.elim (f x) x.val
      map_add' := fun x y ↦ by funext i; cases i <;> simp
      map_smul' := fun c x ↦ by funext i; cases i <;> simp }
  let U := LinearMap.range L
  let D := region U {none}
  let S := some ⁻¹' D
  let W := Submodule.span (ZMod 2) (carrying U {none})
  have incl : W ≤ U := Submodule.span_le.mpr fun _ h ↦ h.1.1
  have mem (x : V) : D.indicator (L x) ∈ W :=
    Splitting.project U {none} (show L x ∈ U from ⟨x,rfl⟩)
  have hit : none ∈ D := by
    obtain ⟨x,hx⟩ := LinearMap.surjective hf 1
    exact Splitting.covered (show L x ∈ U from ⟨x,rfl⟩)
      ⟨show f x ≠ 0 by rw [hx]; decide, rfl⟩
  have nonempty : S.Nonempty := by
    obtain ⟨x,hx⟩ := LinearMap.surjective hf 1
    obtain ⟨t,ht⟩ := incl (mem x)
    have hn : t.val ≠ 0 := by
      intro h
      have eq := (congrFun ht none).trans (Set.indicator_of_mem hit _)
      change f t = f x at eq
      rw [show t = 0 from Subtype.ext h,map_zero,hx] at eq
      exact zero_ne_one eq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    refine ⟨i,?_⟩
    by_contra hn
    exact hi ((congrFun ht (some i)).trans (Set.indicator_of_notMem hn _))
  have full : S = Set.univ := by
    refine hc.2.2 _ (Set.subset_univ _) nonempty ?_
    intro x hx
    obtain ⟨t,ht⟩ := incl (mem ⟨x,hx⟩)
    have eq : t.val = S.indicator x := by
      funext i
      have e := congrFun ht (some i)
      by_cases hi : some i ∈ D
      · rw [Set.indicator_of_mem hi] at e
        rw [Set.indicator_of_mem (show i ∈ S from hi)]
        exact e
      rw [Set.indicator_of_notMem hi] at e
      rw [Set.indicator_of_notMem (show i ∉ S from hi)]
      exact e
    exact eq ▸ t.property
  have all (x : V) : L x ∈ W := by
    have eq : D.indicator (L x) = L x := by
      funext i
      cases i with
      | none => exact Set.indicator_of_mem hit _
      | some i => exact Set.indicator_of_mem (show i ∈ S by rw [full]; trivial) _
    exact eq ▸ mem x
  by_contra miss
  have sub : W ≤ (LinearMap.ker g).map L := by
    apply Submodule.span_le.mpr
    rintro w ⟨hw,i,hi,rfl⟩
    obtain ⟨t,rfl⟩ := hw.1
    have hft : f t ≠ 0 := hi
    have elem : Elementary V t.val := by
      refine ⟨t.property,fun h ↦ hft (by rw [show t = 0 from Subtype.ext h,map_zero]),?_⟩
      intro y hy hn hs j hj
      let u : V := ⟨y,hy⟩
      have le : support (L u) ⊆ support (L t) := by
        rintro (_ | i) hm
        · exact hft
        exact hs hm
      have nz : L u ≠ 0 := fun h ↦ hn (funext fun i ↦ congrFun h (some i))
      exact hw.2.2 (L u) ⟨u,rfl⟩ nz le (show some j ∈ support (L t) from hj)
    refine ⟨t,LinearMap.mem_ker.mpr ?_,rfl⟩
    by_contra hgt
    exact miss ⟨t,elem,Splitting.equal hft one_ne_zero,Splitting.equal hgt one_ne_zero⟩
  apply hg
  apply LinearMap.ext
  intro x
  obtain ⟨u,hu,he⟩ := sub (all x)
  have eq : u = x := Subtype.ext (funext fun i ↦ congrFun he (some i))
  exact eq ▸ (LinearMap.mem_ker.mp hu)

end

private theorem exposedLinearForms_aux_represent {Y : Type} [Fintype Y] (V V₀ : BinarySpace Y)
    (hc : PlaneWall.ConnectedSpace V₀) (small : finrank (ZMod 2) (Classes V V₀) ≤ 2)
    (f : Classes V V₀ →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    ∃ t, Elementary (dual V₀) t ∧ ∀ x : V, t ⬝ᵥ x.val = f (coset V V₀ x) := by
  let q := coset V V₀
  have hq : Surjective q := (V₀.comap V.subtype).mkQ_surjective
  have hk (x : V) : q x = 0 ↔ x.val ∈ V₀ := Submodule.Quotient.mk_eq_zero _
  have dim : finrank (ZMod 2) (LinearMap.ker f) ≤ 1 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp dim
  obtain ⟨c,hc'⟩ := LinearMap.surjective hf 1
  obtain ⟨a,ha⟩ := hq c
  obtain ⟨b,hb⟩ := hq (c + v.val)
  have onea : f (q a) = 1 := ha ▸ hc'
  have oneb : f (q b) = 1 := by rw [hb,map_add,LinearMap.mem_ker.mp v.property,add_zero,hc']
  let ψ (x : V) := (dotProductBilin (ZMod 2) (ZMod 2) x.val).comp (dual V₀).subtype
  have nz (x : V) (hx : f (q x) = 1) : ψ x ≠ 0 := by
    intro h
    have hm : x.val ∈ V₀ := by
      rw [← Shared.Binary.dual_dual V₀, Shared.Binary.mem_dual]
      intro t ht
      rw [dotProduct_comm]
      exact DFunLike.congr_fun h ⟨t,ht⟩
    rw [(hk x).mpr hm,map_zero] at hx
    exact zero_ne_one hx
  obtain ⟨t,ht,ta,tb⟩ := exposedLinearForms_aux_both _ (exposedLinearForms_aux_dual _ hc)
    (ψ a) (ψ b) (nz a onea) (nz b oneb)
  have same (x y : V) (he : q x = q y) : ψ x t = ψ y t := by
    have hxy := (hk (x-y)).mp (by rw [map_sub,he,sub_self])
    have hz : (x.val - y.val) ⬝ᵥ t.val = 0 := Shared.Binary.mem_dual.mp t.property _ hxy
    rw [sub_dotProduct] at hz
    exact sub_eq_zero.mp hz
  have one (x : V) (hx : f (q x) = 1) : ψ x t = 1 := by
    have he : q x - c ∈ LinearMap.ker f := by rw [LinearMap.mem_ker,map_sub,hx,hc',sub_self]
    obtain ⟨r,hr⟩ := hv ⟨_,he⟩
    have h : r • v.val = q x - c := congrArg Subtype.val hr
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · rw [zero_smul] at h
      exact (same x a ((sub_eq_zero.mp h.symm).trans ha.symm)).trans ta
    rw [one_smul] at h
    exact (same x b (by rw [hb,h,add_sub_cancel])).trans tb
  refine ⟨_,ht,fun x ↦ ?_⟩
  rw [dotProduct_comm]
  change ψ x t = f (q x)
  by_cases h : f (q x) = 0
  · have h' := one (x+a) (by rw [map_add,map_add,h,zero_add,onea])
    change (x.val + a.val) ⬝ᵥ t.val = 1 at h'
    rw [add_dotProduct] at h'
    change ψ x t + ψ a t = 1 at h'
    rw [ta] at h'
    rw [h]
    exact add_right_cancel (h'.trans (zero_add _).symm)
  have h' := Shared.Relations.Splitting.equal h one_ne_zero
  exact (one x h').trans h'.symm

open Shared.Clique.Pasting in
private theorem exposedLinearForms_aux_pin {Y : Type} [Fintype Y] (V V₀ : BinarySpace Y)
    (hle : V₀ ≤ V) (f : Classes V V₀ →ₗ[ZMod 2] ZMod 2)
    (t : Y → ZMod 2) (ht : Elementary (dual V₀) t)
    (htf : ∀ x : V, t ⬝ᵥ x.val = f (coset V V₀ x)) :
    coset V V₀ '' {x : V | ∀ e ∈ support t, x.val e = 0} = (LinearMap.ker f : Set _) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    apply LinearMap.mem_ker.mpr
    have he : Set.EqOn x.val 0 (support t) := fun i hi ↦ hx i hi
    rw [← htf,dot_eq Set.Subset.rfl he,dotProduct_zero]
  intro c hc
  obtain ⟨x,rfl⟩ := (V₀.comap V.subtype).mkQ_surjective c
  have hz : t ⬝ᵥ x.val = 0 := (htf x).trans (LinearMap.mem_ker.mp hc)
  let S := support t
  let keep := Shared.Relations.Splitting.restrict S
  have mem : keep x.val ∈ V₀.map keep := by
    rw [← Shared.Binary.dual_dual (V₀.map keep),Shared.Binary.mem_dual]
    intro u hu
    change u ⬝ᵥ S.indicator x.val = 0
    rw [← dot_cut]
    have d : S.indicator u ∈ dual V₀ := by
      refine Shared.Binary.mem_dual.mpr fun w hw ↦ ?_
      rw [← dot_cut]
      exact Shared.Binary.mem_dual.mp hu _ ⟨w,hw,rfl⟩
    by_cases hn : S.indicator u = 0
    · rw [hn,zero_dotProduct]
    have hs : support (S.indicator u) ⊆ S := Set.support_indicator_subset
    rw [Shared.Relations.bits_equal (Set.Subset.antisymm hs (ht.2.2 _ d hn hs))]
    exact hz
  obtain ⟨y,hy,he⟩ := mem
  let v : V := ⟨y,hle hy⟩
  refine ⟨x-v,?_,?_⟩
  · intro i hi
    change x.val i - y i = 0
    have eq : S.indicator y i = S.indicator x.val i := congrFun he i
    rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi] at eq
    exact sub_eq_zero.mpr eq.symm
  · have hv : coset V V₀ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [map_sub,hv,sub_zero]
    rfl

/-- Lemma D.16 (Exposed linear forms). Two nonzero readings are simultaneously
one on an elementary vector. For a quotient of dimension at most two by a
connected space, every nonzero form has an elementary representative, and
pinning the support of any such representative leaves exactly the kernel. -/
theorem exposedLinearForms {Y : Type} [Fintype Y] (V : BinarySpace Y) :
    (PlaneWall.ConnectedSpace V → ∀ ψ₁ ψ₂ : V →ₗ[ZMod 2] ZMod 2, ψ₁ ≠ 0 → ψ₂ ≠ 0 →
      ∃ t : V, Elementary V t.val ∧ ψ₁ t = 1 ∧ ψ₂ t = 1) ∧
    ∀ V₀ ≤ V, PlaneWall.ConnectedSpace V₀ → finrank (ZMod 2) (Classes V V₀) ≤ 2 →
      ∀ f : Classes V V₀ →ₗ[ZMod 2] ZMod 2, f ≠ 0 →
        let represents := fun t ↦ Elementary (dual V₀) t ∧
          ∀ x : V, t ⬝ᵥ x.val = f (coset V V₀ x)
        (∃ t, represents t) ∧ ∀ t, represents t →
          coset V V₀ '' {x : V | ∀ e ∈ support t, x.val e = 0} = (LinearMap.ker f : Set _) := by
  refine ⟨exposedLinearForms_aux_both V,?_⟩
  intro V₀ hle hc small f hf
  exact ⟨exposedLinearForms_aux_represent V V₀ hc small f hf,
    fun t h ↦ exposedLinearForms_aux_pin V V₀ hle f t h.1 h.2⟩

end GroupOptimization.DeltaModularIP
end
