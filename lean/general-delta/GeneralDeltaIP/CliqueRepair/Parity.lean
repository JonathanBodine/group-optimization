import GeneralDeltaChallenges.CliqueClean

/-! # Restoring even parity on marked coordinates

Fix an odd light generator if one exists. It has weight one. Adding it
to each odd generator maps the span onto its even part, and all the
resulting generators still have weight at most two.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Parity

open Function Finset
open scoped Classical

variable {E M : Type} [Fintype M]

def total (M : Type) [Fintype M] : Bits M →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

private theorem small {x : Bits M} (bound : wt x ≤ 2) (odd : total M x ≠ 0) :
    wt x ≤ 1 := by
  by_contra! h
  have two : wt x = 2 := by omega
  obtain ⟨i,j,ne,pair⟩ := Set.ncard_eq_two.mp two
  have one (k : M) (hk : k ∈ support x) : x k = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hk
  apply odd
  change ∑ i, x i = 0
  rw [← sum_subset (subset_univ ({i,j} : Finset M)) ?_,sum_pair ne,
    one i (by simp [pair]),one j (by simp [pair]),CharTwo.add_self_eq_zero]
  intro l _ hl
  by_contra hne
  have hh : l ∈ support x := hne
  exact hl (by simpa [pair] using hh)

theorem generated {U : Space M} (g : Generated U) :
    Generated (U ⊓ LinearMap.ker (total M)) := by
  let V := U ⊓ LinearMap.ker (total M)
  by_cases odd : ∃ y ∈ light U, total M y ≠ 0
  · obtain ⟨y,⟨hy,wy⟩,ny⟩ := odd
    let f : Bits M →ₗ[ZMod 2] Bits M := LinearMap.id + (total M).smulRight y
    have val (x) : f x = x + total M x • y := rfl
    have bit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have send (x) (hx : x ∈ light U) : f x ∈ light V := by
      rw [val]
      by_cases nx : total M x = 0
      · rw [nx,zero_smul,add_zero]
        exact ⟨⟨hx.1,LinearMap.mem_ker.mpr nx⟩,hx.2⟩
      rw [bit _ nx,one_smul]
      refine ⟨⟨U.add_mem hx.1 hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · rw [map_add,bit _ nx,bit _ ny,CharTwo.add_self_eq_zero]
      exact (Set.ncard_le_ncard (support_add x y)).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add (small hx.2 nx) (small wy ny)))
    have map : U ≤ (Submodule.span (ZMod 2) (light V)).comap f :=
      g.trans (Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span (send x hx))
    intro x hx
    have h : f x ∈ Submodule.span (ZMod 2) (light V) := map hx.1
    rwa [val,LinearMap.mem_ker.mp hx.2,zero_smul,add_zero] at h
  push Not at odd
  exact inf_le_left.trans (g.trans (Submodule.span_mono fun x hx ↦
    ⟨⟨hx.1,LinearMap.mem_ker.mpr (odd x hx)⟩,hx.2⟩))

def evenPart (W : Rel E M) : Rel E M := W ⊓ LinearMap.ker ((total M).comp (marks E M))

theorem pairGen {W : Rel E M} (g : PairGen W) : PairGen (evenPart W) := by
  intro D
  have eq : attainable (evenPart W) D = attainable W D ⊓ LinearMap.ker (total M) := by
    ext y
    constructor
    · rintro ⟨x,⟨⟨hx,he⟩,pin⟩,rfl⟩
      exact ⟨⟨x,⟨hx,pin⟩,rfl⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩
    rintro ⟨⟨x,⟨hx,pin⟩,rfl⟩,he⟩
    exact ⟨x,⟨⟨hx,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩,pin⟩,rfl⟩
  rw [eq]
  exact generated (g D)

end GroupOptimization.GeneralDeltaIP.Relations.Parity
