import GroupOptimization.DeltaModularIP.Shared.Clique.Visible
import GroupOptimization.DeltaModularIP.Shared.Terminal.Block

/-! # A large clique via the existing cells and the binary flag test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Finset Matrix Module Binary Function
open scoped Classical

open Cap Saturation

/-- The kernel is a nearby space, not necessarily a subspace or superspace. -/
theorem cellComparison :
    Flag.InternalBound →
    ∀ k b d : ℕ, ∃ a : ℕ, ∀ {ι : Type} [Fintype ι]
      (U J : Submodule (ZMod 2) (ι → ZMod 2)),
      Flag.nonregularity U ≤ k → distance U J ≤ b → SmallCells J d → regularDistance U ≤ a := by
  intro test k b d
  obtain ⟨a,ha⟩ := test (k + 2 * b) (d + 3)
  refine ⟨b + a,?_⟩
  intro ι _ U J hk hd hj
  have hf : Flag.nonregularity J ≤ k + 2 * b := by
    apply (Flag.lipschitz J U).trans
    refine Nat.add_le_add hk ((codimSum_le_twice_distance J U).trans ?_)
    rw [distance_comm]
    exact Nat.mul_le_mul_left 2 hd
  exact (regularDistance_triangle U J).trans
    (Nat.add_le_add hd (ha J hf hj.internalTest))

/-- An alternative to the general join estimate in the large-clique case. -/
theorem cellCase :
    Clique.Covers → Flag.InternalBound → Clique.Present := by
  intro covers test D g hD hg _
  obtain ⟨b,l,N,hcover⟩ := covers D hD
  let d := g (2 + 2 * b)
  let n := N + l + d + 4
  obtain ⟨a,ha⟩ := cellComparison test (2 * D - 2) b d
  refine ⟨n+1,a,by unfold n; omega,?_⟩
  intro ι _ L hL hc hm
  have hmodel := hcover n (by unfold n; omega) L hL hm
  obtain ⟨C,V,i,j,tag,A,W,f,_,hd,he,hc',hs⟩ :=
    hmodel.bounded_cells hc hg (by unfold n d; omega)
  have hf := cappedFlags D L (rho_le_iff.mp hL)
  have h : Flag.nonregularity (dual (modTwo L)) ≤ 2 * D - 2 :=
    (Flag.dual_eq _).trans_le (hf.1.trans hf.2)
  have hδ := ha (dual (modTwo L)) (dual W) h (by rwa [distance_dual])
    ⟨C,V,i,j,tag,A,f,he,hc',hs⟩
  rwa [regularDistance_dual] at hδ

theorem cellReduction :
    Clique.Covers → Flag.InternalBound → Clique.Excluded → BoundedDistance :=
  fun h t e ↦ Clique.cases_iff.mpr ⟨cellCase h t,e⟩

end GroupOptimization.DeltaModularIP.Shared.Pair

end

/-! # Presenting a join by a single pair map

Each shore contributes its own reading. Their sum vanishes exactly when
the two readings agree. Four unused coordinates ensure the terminal set
is large enough even for joins with no marked coordinates.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Function Relations Terminal

namespace Presentation

variable {E M : Type} {S : Set E} {A B : Space E}
    {f g : Bits E →ₗ[ZMod 2] Bits M}

def combine (S : Set E) (f g : Bits E →ₗ[ZMod 2] Bits M) :
    Bits E →ₗ[ZMod 2] Bits (M ⊕ Fin 4) :=
  (terminal M (Fin 4)).comp (f.comp (mask S) + g.comp (mask Sᶜ))

theorem read {x y : Bits E} (sx : support x ⊆ S) (sy : support y ⊆ Sᶜ) :
    combine S f g (x+y) = terminal M (Fin 4) (f x + g y) := by
  obtain ⟨left,right⟩ := split sx sy
  change terminal M (Fin 4) (f (mask S (x+y)) + g (mask Sᶜ (x+y))) = _
  rw [left,right]

theorem agree {x y : Bits E} (sx : support x ⊆ S) (sy : support y ⊆ Sᶜ) :
    x+y ∈ LinearMap.ker (combine S f g) ↔ f x = g y := by
  rw [LinearMap.mem_ker,read sx sy,← map_zero (terminal M (Fin 4)),(terminal_inj _ _).eq_iff]
  simp only [funext_iff,Pi.add_apply,Pi.zero_apply,sum_zero]

theorem light {z : Bits M} (small : Nat.card (support z) ≤ 2) :
    Nat.card (support (terminal M (Fin 4) z)) ≤ 2 := by
  have eq : support (terminal M (Fin 4) z) = Sum.inl '' support z := by
    ext i
    cases i <;> simp [mem_support,terminal]
  rwa [Nat.card_coe_set_eq,eq,Set.ncard_image_of_injective _ Sum.inl_injective,
    ← Nat.card_coe_set_eq]

theorem mapping [Fintype M] (sa : Supported A S) (sb : Supported B Sᶜ)
    (mf : Mapping A f) (mg : Mapping B g) : Mapping (A ⊔ B) (combine S f g) := by
  constructor
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [read (sa x hx) (sb y hy)]
    simp [Fintype.sum_sum_type,terminal,Finset.sum_add_distrib,mf.1 _ hx,mg.1 _ hy]
  intro z hz
  rcases elementary sa sb hz with ha|hb
  · have eq := read (f := f) (g := g) (sa z ha.1) (sb 0 B.zero_mem)
    rw [add_zero,map_zero,add_zero] at eq
    rw [eq]
    exact light (mf.2 _ ha)
  have eq := read (f := f) (g := g) (sa 0 A.zero_mem) (sb z hb.1)
  rw [zero_add,map_zero,zero_add] at eq
  rw [eq]
  exact light (mg.2 _ hb)

end Presentation

theorem presentJoin :
    open Finset Matrix Module Binary Clique in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (J : Space E) (S : Set E), Join J S →
      ∃ (M : Type) (_ : Fintype M) (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
        4 ≤ Fintype.card M ∧ Clique.Independent A (shore S) ∧
        Mapping A f ∧ J = A ⊓ LinearMap.ker f := by
  rintro E _ J S ⟨M,inst,A,B,f,g,sa,sb,mf,mg,join⟩
  refine ⟨M ⊕ Fin 4,inferInstance,A ⊔ B,Presentation.combine S f g,
    by simp,Presentation.independent sa sb,Presentation.mapping sa sb mf mg,?_⟩
  ext z
  rw [join,Submodule.mem_inf]
  constructor
  · rintro ⟨x,hx,y,hy,rfl,same⟩
    exact ⟨Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩,
      (Presentation.agree (sa x hx) (sb y hy)).mpr same⟩
  rintro ⟨hz,zero⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  exact ⟨_,hx,_,hy,rfl,(Presentation.agree (sa x hx) (sb y hy)).mp zero⟩

end GroupOptimization.DeltaModularIP.Shared.Pair

end
