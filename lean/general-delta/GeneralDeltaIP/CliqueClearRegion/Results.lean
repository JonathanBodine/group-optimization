import GeneralDeltaIP.CliqueClearRegion.Basic

/-! # Clearing the gains of a balanced region -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Signed Finset Function

namespace ClearRegion

variable {E M : Type} [Fintype M] {k l : ℕ} {tag : E → E} {U W A : Space E}
    {Q : Set E} {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {B : Set (M ⊕ E)} {Y : Set M}
    {σ : E → Bits M} {F : E → Set M} {p : Bits (M ⊕ E)}

/-- The constant at the center cancels against the even public sum.
This works on the entire private space, including the kernel of the public map. -/
theorem full (sub : B ⊆ retained Y)
    (closed : Closed (stars (boundary A tag f)) (retained Y) B)
    (sys : ScalarSystem A tag f g β σ F)
    (bal : Balanced (arms (boundary A tag f) (offer σ F)) B p)
    (i : E) (hit : (boundary A tag f i).Nonempty)
    (inside : boundary A tag f i ⊆ publicPart B)
    (even : ∀ x ∈ privateSpace A tag i, ∑ j, f x j = 0)
    (x : Bits E) (hx : x ∈ privateSpace A tag i) :
    g x β = f x ⬝ᵥ (p ∘ Sum.inl) := by
  have hi : Sum.inr i ∈ B := by
    obtain ⟨u,_,⟨z,hz,rfl⟩,nz⟩ := hit
    have tu : u ∈ boundary A tag f i := ⟨_,⟨z,hz,rfl⟩,nz⟩
    have other : ∃ v, u ≠ v ∧ f z v ≠ 0 := by
      by_contra! all
      apply nz
      exact (sum_eq_single_of_mem u (mem_univ _) (fun j _ ne ↦ all j ne.symm)).symm.trans
        (even z hz)
    obtain ⟨v,ne,nv⟩ := other
    have tv : v ∈ boundary A tag f i := ⟨_,⟨z,hz,rfl⟩,nv⟩
    exact center_mem sub closed (inside tu) (inside tv) tu tv ne
  have forcedAt (j) (hj : j ∈ boundary A tag f i) := forced bal hi (inside hj) hj
  have empty : F i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦
    (forcedAt j (sys.inside i hj)).2 hj
  rw [sys.fixed i hit empty x hx]
  calc
    _ = ∑ j, (f x j * p (.inl j) + f x j * p (.inr i)) := by
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases nj : f x j = 0
      · simp [nj]
      have hj : j ∈ boundary A tag f i := ⟨_,⟨x,hx,rfl⟩,nj⟩
      rw [(forcedAt j hj).1,mul_add]
    _ = _ := by rw [sum_add_distrib,← sum_mul,even x hx,zero_mul,add_zero]; rfl

/-- Adding any public reading leaves the equations on the private kernel unchanged. -/
theorem adjust [Fintype E] (disp : SplitDisplay U Q l tag A W f g) (d : Reading M k) :
    SplitDisplay U Q l tag A W f (g + d.comp f) := by
  refine ⟨disp.le,disp.dist,disp.visible,?_,disp.cells,disp.indecomposable,disp.marked⟩
  rw [disp.extra,disp.visible]
  ext x
  simp only [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.comp_apply]
  exact and_congr_right fun hx ↦ by rw [hx.2,map_zero,add_zero]

end ClearRegion

theorem clearRegion : ClearRegion := by
  intro E M _ _ k l U A W Q tag f g Y B σ F disp sub closed sys balanced
  choose p bal using balanced
  let d : Reading M k :=
    LinearMap.pi fun β ↦ dotProductBilin (ZMod 2) (ZMod 2) (p β ∘ Sum.inl)
  have cancel (x : Bits E) (eq : ∀ β, g x β = f x ⬝ᵥ (p β ∘ Sum.inl)) :
      (g + d.comp f) x = 0 := by
    funext β
    change g x β + (p β ∘ Sum.inl) ⬝ᵥ f x = 0
    rw [eq β,dotProduct_comm,CharTwo.add_self_eq_zero]
  refine ⟨d,ClearRegion.adjust disp d,?_,?_⟩
  · intro i u hu v hv ne x elem read
    exact cancel x fun β ↦ ClearRegion.reading sub closed (sys β) (bal β) hu hv ne elem read
  intro i hit inside x hx
  exact cancel x fun β ↦ ClearRegion.full sub closed (sys β) (bal β) i hit inside
    (fun z hz ↦ disp.cells.2.1 z hz.1) x hx

end GroupOptimization.GeneralDeltaIP.Clique
