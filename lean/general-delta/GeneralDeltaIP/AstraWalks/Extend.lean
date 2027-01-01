import GeneralDeltaChallenges.AstraWalksEnds

/-! # Passing packing bounds and widths through a graph inclusion -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


theorem incident {X : Finset I} {i : I} (hi : i ∈ X) :
    (f i).tail.1 ∈ vertices f X ∧ (f i).head.1 ∈ vertices f X :=
  ⟨mem_biUnion.mpr ⟨i,hi,by simp⟩,mem_biUnion.mpr ⟨i,hi,by simp⟩⟩

theorem edge_disjoint {X Y : Finset I} (h : Disjoint (vertices f X) (vertices f Y)) :
    Disjoint X Y := disjoint_left.mpr fun _ h₁ h₂ ↦
  disjoint_left.mp h (incident h₁).1 (incident h₂).1

variable {v : V ↪ U} {e : I ↪ E}

structure Includes (f : I → Dart V) (g : E → Dart U) (v : V ↪ U) (e : I ↪ E) : Prop where
  ends : ∀ i, (g (e i)).tail = Prod.map v id (f i).tail ∧ (g (e i)).head = Prod.map v id (f i).head

namespace Includes

theorem val (h : Includes f g v e) (i : I) (x : V) : (g (e i)).val (v x) = (f i).val x := by
  simp [Dart.val,atom,(h.ends i).1,(h.ends i).2]

theorem verts (h : Includes f g v e) {Y : Finset E} {x : V}
    (hx : x ∈ vertices f (Y.preimage e e.injective.injOn)) : v x ∈ vertices g Y := by
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨e i,mem_preimage.mp hi,?_⟩
  simpa [(h.ends i).1,(h.ends i).2] using a

variable [Fintype I] [Fintype E]

theorem width (h : Includes f g v e) (r : U → ℕ) (t : ℕ) :
    (cut f (r ∘ v) t).card ≤ (cut g r t).card := by
  refine card_le_card_of_injOn e ?_ e.injective.injOn
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa [crosses,(h.ends i).1,(h.ends i).2] using (mem_filter.mp hi).2

private theorem partition {J : Type} [Fintype J] (e : I ↪ E) (hs : Fintype.card E ≤ Fintype.card I + b)
    (Y : J → Finset E) (d : Pairwise fun j k ↦ Disjoint (Y j) (Y k))
    (n : ℕ) (small : ∀ {K : Type} [Fintype K] (l : K ↪ J),
      (∀ k, (Y (l k) |>.preimage e e.injective.injOn).map e = Y (l k)) → Fintype.card K ≤ n) :
    Fintype.card J ≤ n+b := by
  let A := (univ : Finset I).map e
  let P (j : J) := Y j ⊆ A
  have old : Fintype.card {j // P j} ≤ n := by
    refine small (Function.Embedding.subtype P) fun j ↦ ?_
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_preimage.mp hi
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp (j.2 hx)
    exact mem_map.mpr ⟨i,mem_preimage.mpr hx,rfl⟩
  choose z hz hz' using fun j : {j // ¬ P j} ↦ not_subset.mp j.2
  have new : Fintype.card {j // ¬ P j} ≤ b := by
    have inj : Function.Injective z := by
      intro j k eq
      by_contra ne
      exact disjoint_left.mp (d (mt Subtype.ext ne)) (hz j) (eq.symm ▸ hz k)
    have u : (univ : Finset {j // ¬ P j}).card ≤ (univ \ A).card :=
      card_le_card_of_injOn z (fun j _ ↦ mem_sdiff.mpr ⟨mem_univ _,hz' j⟩) inj.injOn
    rw [card_sdiff_of_subset (subset_univ _)] at u
    simp only [A,card_map,card_univ] at u
    omega
  rw [← Fintype.card_congr (Equiv.sumCompl P),Fintype.card_sum]
  omega

theorem words (h : Includes f g v e) (size : Fintype.card E ≤ Fintype.card I + b)
    (w : FewWords f a) : FewWords g (max 1 (a+b)) := by
  intro J _ Y hy d
  refine le_max_of_le_right (partition e size Y d a ?_)
  intro K _ l full
  apply w (fun k ↦ (Y (l k)).preimage e e.injective.injOn)
  · intro k
    obtain ⟨ne,zero⟩ := hy (l k)
    rw [← full k] at ne zero
    rw [sum_map] at zero
    refine ⟨?_,?_⟩
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨i,hi,_⟩ := mem_map.mp hx
      exact ⟨i,hi⟩
    ext x
    have u := congrFun zero (v x)
    simpa [sum_apply,h.val] using u
  exact fun j k ne ↦ disjoint_left.mpr fun _ x y ↦
    disjoint_left.mp (d (l.injective.ne ne)) (mem_preimage.mp x) (mem_preimage.mp y)

theorem cycles (h : Includes f g v e) (size : Fintype.card E ≤ Fintype.card I + b)
    (w : FewCycles f q) : FewCycles g (q+b) := by
  intro J _ Y hy d
  refine partition e size Y (fun _ _ ne ↦ edge_disjoint (d ne)) q ?_
  intro K _ l full
  apply w (fun k ↦ (Y (l k)).preimage e e.injective.injOn)
  · rintro k ⟨σ,ok⟩
    apply hy (l k)
    refine ⟨Function.extend v σ (fun _ ↦ false),?_⟩
    intro x hx
    rw [← full k] at hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    simpa [recolor,(h.ends i).1,(h.ends i).2,v.injective.extend_apply] using ok i hi
  exact fun j k ne ↦ disjoint_left.mpr fun _ x y ↦
    disjoint_left.mp (d (l.injective.ne ne)) (h.verts x) (h.verts y)

end Includes
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
