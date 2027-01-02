import TrimodularIP.Positive.SixCover
import TrimodularIP.Linkage.Gap

/-!
# Three centered rows with possible repetitions
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Finset Sites Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {j : κ} {S : Set ι} {I : Finset ι} {P : Matrix (Fin n) (Fin s) ℤ}
  {u : Fin s → S} {i k : ι} {m : κ → ℤ}


/-- Remove a single occurrence from a multiset encoded by nonnegative
integer multiplicities. Repeated summands are allowed. -/
theorem remove_one {k : ℤ} (h : 0 ≤ m) (he : ∑ i, m i = k+1) (hk : 0 ≤ k) :
    ∃ (a : κ) (v : κ → ℤ), 0 ≤ v ∧ (∑ i, v i) = k ∧ m = Pi.single a 1 + v := by
  obtain ⟨a,ha⟩ : ∃ a, 0 < m a := by
    by_contra! ho
    have hh := sum_nonpos (s := univ) fun i _ ↦ ho i
    omega
  refine ⟨a,m - Pi.single a 1,?_,?_,by abel⟩
  · intro i
    by_cases hi : i = a
    · subst i
      simp only [Pi.zero_apply,Pi.sub_apply,Pi.single_eq_same]
      omega
    simpa [hi] using h i
  simp [Pi.single_apply,Finset.sum_sub_distrib,he]

theorem list_three (h : 0 ≤ m) (he : ∑ i, m i = 3) :
    ∃ a b d : κ, m = Pi.single a 1 + (Pi.single b 1 + Pi.single d 1) := by
  obtain ⟨a,v,hv,he',rfl⟩ := remove_one (k := 2) h he (by decide)
  obtain ⟨b,w,hw,he'',rfl⟩ := remove_one (k := 1) hv he' (by decide)
  obtain ⟨d,z,hz,h0,rfl⟩ := remove_one (k := 0) hw he'' (by decide)
  have hez : z = 0 := by
    ext i
    exact le_antisymm ((single_le_sum (fun j _ ↦ hz j) (mem_univ i)).trans h0.le) (hz i)
  exact ⟨a,b,d,by rw [hez,add_zero]⟩

theorem phi_read (F : Matrix κ (Fin n) ℝ) (x : Fin n → ℝ) {a b d : κ}
    (he : m = Pi.single a 1 + (Pi.single b 1 + Pi.single d 1)) :
    phi F m x = - (F *ᵥ x) a + - (F *ᵥ x) b + - (F *ᵥ x) d := by
  have hs (i : κ) : realVec (Pi.single i (1:ℤ)) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  have hv (r t : κ → ℤ) : realVec (r + t) = realVec r + realVec t := by ext; simp
  rw [phi,he,hv,hv,hs,hs,hs,add_dotProduct,add_dotProduct,
    single_dotProduct,single_dotProduct,single_dotProduct]
  ring

theorem restricted_triple (F : Matrix κ (Fin n) ℝ) (P : Matrix (Fin n) (Fin s) ℤ)
    {a b d : κ} (he : m = Pi.single a 1 + (Pi.single b 1 + Pi.single d 1))
    (x : Fin s → ℝ) :
    Linkage.triple (F * realMat P) a b d x = phi F m (realMat P *ᵥ x) := by
  rw [phi_read F _ he,Linkage.triple,LinearMap.add_apply,LinearMap.add_apply,
    Restriction.centered,Restriction.centered,Restriction.centered]

omit [Fintype κ] in
theorem Restriction.values {R : Projection.Form s} {g : (Fin n → ℝ) → ℝ} (c : Restriction D F γ S I P u) (hi : i ∈ I)
    (he : ∀ x, R x = g (realMat P *ᵥ x)) (a : ℝ) :
    (∃ r, Projection.IsLift (D * P) I i r ∧ R (realVec r) = a) ↔
    (∃ q, Lift D S I i q ∧ g (realVec q) = a) := by
  constructor
  · rintro ⟨r,hr,ha⟩
    exact ⟨_,(c.lift hi).mp hr,by rwa [realVec_mulVec,← he]⟩
  rintro ⟨q,hq,ha⟩
  obtain ⟨r,rfl⟩ := c.onto hq.2.1
  exact ⟨r,(c.lift hi).mpr hq,by rwa [he,← realVec_mulVec]⟩

theorem Restriction.lower {R : Projection.Form s} (c : Restriction D F γ S I P u) (hi : i ∈ I)
    (hf : Projection.Free (D * P) I R) (he : ∀ x, R x = phi F m (realMat P *ᵥ x))
    (hp : PositiveAt D F S I m i) : Projection.Lower (D * P) I R i 1 := by
  apply (Projection.lift_lower c.data hi hf).mpr
  intro r hr
  rw [he,← realVec_mulVec]
  exact hp _ ((c.lift hi).mp hr)

theorem local_masks (h : Local D F γ j S I) (hn : NoTwo D S I)
    (hm : SumCert D F S I m)
    (ho : ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ PositiveAt D F S I m a ∧
      PositiveAt D F S I m b ∧ ¬ Single D F S I a b)
    (i : ι) (hi : i ∈ I) (k : ι) (hk : k ∈ I) (hne : i ≠ k)
    (h₁ : PositiveAt D F S I m i) (h₂ : PositiveAt D F S I m k) :
    ∃ q, Lift D S I i q ∧ phi F m (realVec q) = 1 := by
  obtain ⟨s,P,u,c⟩ := h.restriction ⟨i,hi⟩
  obtain ⟨x,y,z,he⟩ := list_three hm.1 hm.2.1
  have ht := restricted_triple F P he
  have hf := (c.free (g := phi F m) ht).mp hm.2.2
  have hs : Linkage.Obstruction (D * P) (F * realMat P) I
      (Linkage.triple (F * realMat P) x y z) := by
    obtain ⟨a,ha,b,hb,hab,h₃,h₄,hh⟩ := ho
    exact ⟨c.noTwo hn,hf,a,ha,b,hb,hab,c.lower ha hf ht h₃,c.lower hb hf ht h₄,
      fun hx ↦ hh ((c.single ha hb).mpr hx)⟩
  have hu := Linkage.masks_min c.data hs hi hk hne (c.lower hi hf ht h₁)
    (c.lower hk hf ht h₂) rfl
  exact (c.values (g := phi F m) hi ht 1).mp hu.2

theorem local_gap (h : Local D F γ j S I) (hn : NoTwo D S I) (hm : SumCert D F S I m)
    (hu : ∀ i ∈ I, PositiveAt D F S I m i ∧
      ∃ q, Lift D S I i q ∧ phi F m (realVec q) = 1)
    (q : Fin n → ℤ) (hq : PositionRay D q) (ho : On D S (realVec q))
    (hs : sumAt D I (realVec q) = 3) :
    ∃ r, PositionRay D r ∧ On D S (realVec r) ∧
      sumAt D I (realVec r) = 3 ∧ phi F m (realVec r) ≤ 2 := by
  have hi : I.Nonempty := by
    by_contra! he
    simp [sumAt,he] at hs
  obtain ⟨s,P,u,c⟩ := h.restriction hi
  obtain ⟨x,y,z,he⟩ := list_three hm.1 hm.2.1
  have ht := restricted_triple F P he
  have hf := (c.free (g := phi F m) ht).mp hm.2.2
  obtain ⟨r,rfl⟩ := c.onto ho
  have hr := (c.ray r).mpr hq
  let T := Projection.footprint (D * P) I r
  have hc : T.card = 3 := by
    rw [c.count hr] at hs
    exact_mod_cast hs
  have ha : Projection.Marked (D * P) I T := ⟨hc,r,hr,rfl⟩
  have hb (i) (hi : i ∈ T) :
      Projection.UnitMin (D * P) I (Linkage.triple (F * realMat P) x y z) i 1 := by
    have hi' : i ∈ I := (mem_filter.mp hi).1
    exact ⟨c.lower hi' hf ht (hu i hi').1,(c.values (g := phi F m) hi' ht 1).mpr (hu i hi').2⟩
  obtain ⟨a,h₁,h₂,h₃⟩ := Linkage.gap_three c.data (c.noTwo hn) ha hf hb
  refine ⟨P *ᵥ a,(c.ray a).mp h₁,c.supported a,?_,?_⟩
  · rw [c.count h₁,h₂,hc]
    norm_num
  · rwa [realVec_mulVec,← ht]

theorem siteFacts : SiteFacts :=
  ⟨local_six,local_masks,local_gap⟩

end GroupOptimization.TrimodularIP.Positive
