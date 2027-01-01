import GeneralDeltaChallenges.Paper6Planar
import GeneralDeltaIP.Paper6.TableScalar
import GeneralDeltaIP.FlowScalar.Results

/-! # Tightening the three displayed intervals to the actual coordinate ranges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


variable {G : Type} [AddCommGroup G] {T : Menu G}
  {R : ℕ} {lo hi : Triple} {C : Triple → ℤ} {L : Layout}

theorem domain (h : Given T R lo hi C) :
    Ports.Filled (univ.image T.q) := by
  have mem (q) : q ∈ univ.image T.q ↔ Tables.Box lo hi q := by
    constructor
    · intro e
      obtain ⟨j,_,rfl⟩ := mem_image.mp e
      exact h.costs.inBox j
    intro a
    obtain ⟨j,e,_⟩ := h.costs.attains _ a
    exact mem_image.mpr ⟨j,mem_univ _,e⟩
  exact ⟨fun _ a ↦ ((mem _).mp a).1,fun _ _ _ a b c d ↦
    (mem _).mpr (Tables.box_mid ((mem _).mp a) ((mem _).mp b) c d)⟩

theorem fits (h : Given T R lo hi C) :
    ∃ L : Layout, L.Fits T ∧ L.C = C ∧ (∀ q, L.inside q → Tables.Box lo hi q) ∧
      ∀ i, L.d i ≤ 2 * R := by
  have pos := h.nonempty
  let j : Fin T.size := ⟨0,pos⟩
  have ne : (univ : Finset (Fin T.size)).Nonempty := ⟨j,mem_univ _⟩
  choose a _ low using fun i ↦ univ.exists_min_image (fun k ↦ T.q k i) ne
  choose b _ high using fun i ↦ univ.exists_max_image (fun k ↦ T.q k i) ne
  let l := fun i ↦ T.q (a i) i
  let d := fun i ↦ (T.q (b i) i - l i).toNat
  have de (i) : l i + d i = T.q (b i) i := by
    have := low i (b i) (mem_univ _)
    unfold d l
    omega
  have low_j (i) : l i ≤ T.q j i := low i j (mem_univ _)
  have high_j (i) : T.q j i ≤ l i + d i := by rw [de]; exact high i j (mem_univ _)
  let p := (-(l 0 + l 1 + l 2)).toNat
  let m := d 0 + d 1 + d 2 - p
  have sum : T.q j 0 + T.q j 1 + T.q j 2 = 0 := T.valid j
  have balance : l 0 + l 1 + l 2 + p = 0 := by
    have := low_j 0
    have := low_j 1
    have := low_j 2
    unfold p
    omega
  have size : p + m = d 0 + d 1 + d 2 := by
    have := high_j 0
    have := high_j 1
    have := high_j 2
    unfold m
    omega
  let L : Layout := ⟨l,d,p,m,C⟩
  have inside (q) (x : L.inside q) : Tables.Box lo hi q := by
    refine ⟨x.1,fun i ↦ ((h.costs.inBox (a i)).2.1 i).trans (x.2 i).1,?_⟩
    intro i
    exact (x.2 i).2.trans ((de i).trans_le ((h.costs.inBox (b i)).2.2 i))
  have mem (i) : T.q i ∈ univ.image T.q := mem_image_of_mem _ (mem_univ _)
  refine ⟨L,⟨balance,size,?_,fun i ↦ ⟨a i,rfl⟩,fun i ↦ ⟨b i,(de i).symm⟩,?_,
    fun q x ↦ h.costs.attains q (inside q x),h.costs.lower⟩,rfl,inside,?_⟩
  · intro i
    have card : (univ.image T.q).card ≤ T.size :=
      card_image_le.trans (by rw [card_univ,Fintype.card_fin])
    have w := (domain h).width (mem (a i)) (mem (b i)) i
    change (T.q (b i) i - T.q (a i) i).toNat ≤ T.size
    omega
  · intro u
    refine ⟨T.valid u,fun i ↦ ⟨low i u (mem_univ _),?_⟩⟩
    change _ ≤ l i + d i
    rw [de]
    exact high i u (mem_univ _)
  intro i
  have h₁ : lo i ≤ T.q (a i) i := (h.costs.inBox (a i)).2.1 i
  have h₂ : T.q (b i) i ≤ hi i := (h.costs.inBox (b i)).2.2 i
  have h₃ := h.width i
  change (T.q (b i) i - T.q (a i) i).toNat ≤ 2*R
  omega

def data (L : Layout) : Data :=
  ⟨L.p,L.m,L.d,L.gadget.tail,L.gadget.head,L.gadget.cost,L.gadget.base,L.gadget.offset⟩

theorem size (f : L.Fits T) (d : ∀ i, L.d i ≤ 2*R) :
    (data L).flow.small R ∧ (data L).tension.small R := by
  have sum : L.p + L.m ≤ 6*R := by
    rw [f.size]
    have := d 0
    have := d 1
    have := d 2
    omega
  have sm : L.p*L.m ≤ 9*R^2 := by
    nlinarith [Nat.mul_le_mul sum sum,sq_nonneg ((L.p : ℤ) - L.m)]
  unfold Graph.small
  change (Fintype.card (Option (Fin (3 + L.p * (L.m*2)))) ≤ _ ∧
    Fintype.card (Fin (L.p * (L.m*3)) ⊕ Fin 3) ≤ _) ∧
    (Fintype.card (Option (Fin L.p × Fin L.m) ⊕ Fin 3) ≤ _ ∧
      Fintype.card (Fin (L.p*(L.m*3)) ⊕ Fin 3) ≤ _)
  simp only [Fintype.card_option,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
  constructor <;> constructor <;> nlinarith

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
