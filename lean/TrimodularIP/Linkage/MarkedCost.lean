import TrimodularIP.Linkage.Slope

/-! # The marked triple cannot optimize by a sum of lift minima -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}


variable {k l m : κ}

def Certified (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (P : Form n) (i j : ι) :=
  Free D I P ∧ ∀ x ∈ Lifts D I i, ∀ y ∈ Lifts D I j, PairCost F x y P

theorem certified_single (hf : Free D I (centered F k))
    (hi : Universal D I (centered F k) i) (hj : Universal D I (centered F k) j) :
    Certified D F I (centered F k) i j := by
  refine ⟨hf,?_⟩
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  exact .single _ (hi _ hr) (hj _ hs)

theorem certified_diff (h : LocalData D F γ I)
    (hf : Free D I (centered F k - centered F l))
    (hi : Lower D I (centered F k - centered F l) i 1)
    (hj : Lower D I (centered F k - centered F l) j 1) :
    Certified D F I (centered F k - centered F l) i j := by
  refine ⟨hf,?_⟩
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  exact .diff _ _ (hi _ (lift_mem h hr)) (hj _ (lift_mem h hs))

theorem certified_sum (h : LocalData D F γ I)
    (hf : Free D I (triple F k l m)) (hi : Lower D I (triple F k l m) i 1)
    (hj : Lower D I (triple F k l m) j 1) :
    Certified D F I (triple F k l m) i j := by
  refine ⟨hf,?_⟩
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  exact .sum _ _ _ (hi _ (lift_mem h hr)) (hj _ (lift_mem h hs))

variable [Fintype τ]

theorem markedCost (h : LocalData D F γ I) (hn : NoTwo D I)
    (hm : Projection.Marked D I (univ.image p)) (hp : ∀ t, p t ∈ I) (hi : Injective p)
    (hne : s ≠ t) (hc : Certified D F I P (p s) (p t)) : Under D I p P := by
  obtain ⟨hcard,r,hr,he⟩ := hm
  have ht : Fintype.card τ = 3 := by
    rwa [card_image_of_injective _ hi,card_univ] at hcard
  obtain ⟨c,hg,hf,hx,hl⟩ := expose h hr (by rw [he,hcard];decide)
  have hs : univ.image p ⊆ I := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact hp a
  have hu : Under D I p c := by
    refine ⟨_,(ray_fiber h hr hs).mpr he,fun u hu ↦ ?_⟩
    rw [map_sum]
    have hh := sum_le_sum (s := univ) fun t _ ↦ hl _ _ (hu t)
    rw [sum_const,card_univ,ht] at hh
    norm_num at hh
    linarith
  apply continuation h hp hi hc.1 hg hf hu
  intro f hfg hu' u hsel
  have hc' := hc.2 _ (hsel.1.lifts s) _ (hsel.1.lifts t)
  obtain ⟨d,hd⟩ := hsel.witness h hn hfg ht hu' hne hc'
  obtain ⟨i,_,hi⟩ := hd.hits s (mem_univ _)
  exact ⟨d,(hsel.tests h hn hfg ht).feasible h hd.improves (hd.edge.pivot hi),
    hd.improves.1,hd.improves.2.1,hd.slope h hsel.1 hne hc'⟩

open Filter Topology

omit [Fintype τ] in
theorem Selected.refined (hu : Selected D I p u c) (hv : Selected D I p u P)
    {a : ℝ} (ha : 0 ≤ a) : Selected D I p u (P + a • c) := by
  refine ⟨hu.1,fun x hx ↦ ?_,fun t x hx ↦ ?_⟩
  · exact add_nonneg (hv.2.1 x hx) (mul_nonneg ha (hu.2.1 x hx))
  · exact add_le_add (hv.2.2 t x hx) (mul_le_mul_of_nonneg_left (hu.2.2 t x hx) ha)

theorem selection_witness (h : LocalData D F γ I) (hn : NoTwo D I)
    (ht : Fintype.card τ = 3) (hu : Under D I p P)
    (hg : Generic D c) (hs : Selected D I p u c) (hp : Selected D I p u P)
    (hh : SharedHit F u univ) :
    ∃ f d, Witness D I f p u univ d := by
  obtain ⟨a,⟨hg',hu'⟩,ha⟩ := (((hg.change P).and (hu.change h c)).and self_mem_nhdsWithin).exists
  have hsel := hs.refined hp (show 0 < a from ha).le
  exact ⟨_,(hsel.tests h hn hg' ht).witness h (by simp [ht])
    (hu'.improves h hs.1) (.inr (.inl hh))⟩

structure NoSplit (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (u : τ → Fin n → ℝ) : Prop where
  hit : ∀ k s t, s ≠ t → centered F k (u s) = 2/3 → centered F k (u t) = 2/3 →
    ∀ l, centered F k (u l) = 2/3
  position : ∀ i, ¬∀ t, Projection.position D i (u t) = 1

theorem gap_selection (h : LocalData D F γ I) (hn : NoTwo D I)
    (hm : Projection.Marked D I (univ.image p)) (hne : s ≠ t)
    (hc : Certified D F I P (p s) (p t)) (hg : Generic D c)
    (hs : Selected D I p u c) (hp : Selected D I p u P) : NoSplit D F u := by
  have ht : Fintype.card τ = 3 := by
    have hcard := hm.1
    rwa [card_image_of_injective _ hs.1.distinct,card_univ] at hcard
  have hu := markedCost h hn hm hs.1.inside hs.1.distinct hne hc
  obtain ⟨k,he,he'⟩ := (hc.2 _ (hs.1.lifts s) _ (hs.1.lifts t)).shared h
    (hs.1.lifts s) (hs.1.lifts t)
  obtain ⟨f,d,hd⟩ := selection_witness h hn ht hu hg hs hp
    ⟨k,s,mem_univ _,t,mem_univ _,hne,he,he'⟩
  refine ⟨fun k s t hne ea eb l ↦ hd.hits_all h hs.1 (mem_univ _) (mem_univ _)
    hne ea eb l (mem_univ _),fun i hi ↦ ?_⟩
  obtain ⟨l,hl,hls,hlt⟩ := third (K := univ) (by simp [ht]) hne
  exact hd.edge.no_three h.rows (hd.hits _ hl) (hd.hits s (mem_univ _)) (hd.hits t (mem_univ _))
    hls hlt hne (hi _) (hi _) (hi _)

end GroupOptimization.TrimodularIP.Linkage
