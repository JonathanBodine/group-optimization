import GeneralDeltaIP.AstraDisk.Paths

/-! # Crossing paths and path-width (D.57)

A mixed path contributes a potential supported in its interior. Modulo
the sum of the red and blue kernels it records a jump between the two
ends. A red crossing fixes the reference jump to zero.
-/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations WallGraph Traversal Linkage Set
open scoped Classical

variable {E V : Type} {a b : E → V} {X : Set E} {A B S D : Set V}
  {P L : Set (Set V)} {w : ℕ}


variable {J : Type} [Fintype J]

private lemma compareLocal {x y f g : Bits V} (hs : whole a b S)
    (hx : x ∈ resting a b X) (hy : y ∈ resting a b Xᶜ)
    (hf : Still a b X S f) (hg : Still a b Xᶜ S g)
    (hz : ∀ u ∈ S, x u + y u = f u + g u) :
    ∀ u ∈ S, ∀ v ∈ S, x u + f u = x v + f v := by
  have hh (u) (hu : u ∈ S) : x u + f u = y u + g u :=
    (by decide : ∀ x y f g : ZMod 2, x+y = f+g → x+f = y+g) _ _ _ _ (hz u hu)
  apply hs (fun u ↦ x u + f u)
  rintro u hu v hv ⟨e,_,he⟩
  by_cases h : e ∈ X
  · rw [hf u hu v hv ⟨e,h,he⟩]
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [hx e h]
  rw [hh u hu,hh v hv,hg u hu v hv ⟨e,h,he⟩]
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [hy e h]

private lemma fixedEndpoints {x y : Bits V} (ha : whole a b A)
    (hx : x ∈ resting a b X) (hy : y ∈ resting a b Xᶜ)
    (hz : ∀ u ∈ A, x u + y u = 0) : ∀ u ∈ A, ∀ v ∈ A, x u = x v := by
  simpa only [Pi.zero_apply,add_zero] using compareLocal (f := 0) (g := 0) ha hx hy
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun u h ↦ by simp [hz u h])

open Finset in
private lemma mixed (ha : whole a b A) (hb : whole a b B) (hs : SingleColor a b X A B S)
    (T : J → Set V) (apart : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (cross : ∀ i, crosses a b A B (T i))
    (red : ∀ i, ¬ SingleColor a b X A B (T i)) (blue : ∀ i, ¬ SingleColor a b Xᶜ A B (T i)) :
    ∃ F : Bits J →ₗ[ZMod 2] Bits V, ∀ t, F t ∈ sumSpace a b X Xᶜ → t = 0 := by
  choose f hf fa fb using fun i ↦ colorObstruction (red i)
  choose g hg ga gb using fun i ↦ colorObstruction (blue i)
  let signal := fun i ↦ (T i).indicator (f i + g i)
  let F : Bits J →ₗ[ZMod 2] Bits V :=
    { toFun := fun t ↦ ∑ i, t i • signal i
      map_add' := fun _ _ ↦ by simp [add_smul,Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum,mul_smul] }
  refine ⟨F,fun t ht ↦ ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp ht
  rw [fixed_mem] at hx hy
  have expr (u) : x u + y u = ∑ i, t i * signal i u := by
    change (x+y) u = _
    rw [he]
    simp [F]
  have off (u) (hu : u ∈ A ∪ B) : x u + y u = 0 := by
    rw [expr]
    apply sum_eq_zero
    intro i _
    by_cases hi : u ∈ T i
    · unfold signal
      rw [Set.indicator_of_mem hi,Pi.add_apply]
      rcases hu with h|h
      · rw [fa i u ⟨h,hi⟩,ga i u ⟨h,hi⟩,add_zero,mul_zero]
      · rw [fb i u ⟨h,hi⟩,gb i u ⟨h,hi⟩,show (1:ZMod 2)+1=0 by decide,mul_zero]
    · simp [signal,hi]
  have first := fixedEndpoints ha hx hy (fun u hu ↦ off u (Or.inl hu))
  have last := fixedEndpoints hb hx hy (fun u hu ↦ off u (Or.inr hu))
  obtain ⟨Q,_,tied,⟨u,hu,uq⟩,⟨v,hv,vq⟩⟩ := hs
  have join : x u = x v := by
    apply tied x _ u uq v vq
    rintro _ _ _ _ ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hx _ he
    · exact (hx _ he).symm
  funext i
  obtain ⟨ht,⟨l,hl,htl⟩,⟨r,hr,htr⟩⟩ := cross i
  have same := compareLocal (f := t i • f i) (g := t i • g i) ht hx hy
    (fun a ha b hb e ↦ congrArg (fun z ↦ t i * z) (hf i a ha b hb e))
    (fun a ha b hb e ↦ congrArg (fun z ↦ t i * z) (hg i a ha b hb e))
    (by
      intro a ha
      rw [expr,sum_eq_single_of_mem i (mem_univ _)]
      · simp [signal,ha,mul_add]
      · intro j _ ne
        simp [signal,Set.disjoint_right.mp (apart ne) ha])
    l htl r htr
  have jump := (first l hl u hu).trans (join.trans (last v hv r hr))
  simp [fa i l ⟨hl,htl⟩,fb i r ⟨hr,htr⟩,jump] at same
  exact same

open Module in
private lemma mixedBound [Fintype E] [Fintype V]
    (ha : whole a b A) (hb : whole a b B) (hs : SingleColor a b X A B S)
    (T : J → Set V) (apart : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (cross : ∀ i, crosses a b A B (T i))
    (red : ∀ i, ¬ SingleColor a b X A B (T i)) (blue : ∀ i, ¬ SingleColor a b Xᶜ A B (T i)) :
    Fintype.card J ≤ orderCut a b X := by
  obtain ⟨F,hF⟩ := mixed ha hb hs T apart cross red blue
  let U := sumSpace a b X Xᶜ
  have hinj : Function.Injective (U.mkQ.comp F) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro t ht
    exact hF t ((Submodule.Quotient.mk_eq_zero U).mp ht)
  have low := LinearMap.finrank_le_finrank_of_injective hinj
  have rank := U.finrank_quotient_add_finrank
  have cut : finrank (ZMod 2) U + orderCut a b X = Fintype.card V := resolveRank _ _ _
  simp only [Bits,Module.finrank_pi] at rank low cut
  omega


theorem crossingPaths : CrossingPaths := by
  intro E V _ _ a b A B L P w h ha hb hd apart tied many hit hp
  by_contra! large
  obtain ⟨X,S,hX,hs,red,other⟩ := firstColor hd hp
    (by by_contra hn; rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty] at large; omega) h
  obtain ⟨D,few,solve⟩ := oneCut a b X w hX
  have noblue (T) : ¬ SingleColor a b Xᶜ A B T := fun blue ↦
    opposite a b L X Xᶜ D apart tied (union_compl_self _) solve (by omega)
      (carrierOfColor hit red) (carrierOfColor hit blue)
  have low := mixedBound ha hb red (Subtype.val : ↥(P \ {S}) → Set V)
    (fun i j ne ↦ hp.1 i.property.1 j.property.1 (fun h ↦ ne (Subtype.ext h)))
    (fun i ↦ hp.2 _ i.property.1) (fun i ↦ other _ i.property.1 i.property.2)
    (fun i ↦ noblue i.val)
  rw [Set.fintypeCard_eq_ncard,Set.ncard_sdiff_singleton_of_mem hs] at low
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Disk
