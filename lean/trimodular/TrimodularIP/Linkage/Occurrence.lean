import TrimodularIP.Linkage.Difference

/-! # A large positive slack at another vertex of the zero-height face -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {μ : Fin n → ℝ}
variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' S' : Finset ι'} {h' : LocalData D' F' γ' I'}
  {s : SitesMap D F D' F' v I I'} {q t : Index ι κ → ℤ}

theorem move_max (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    (hs : s.Correspond S S') (hc : MaxCover h I S) (hp : ContainsPair h S) :
    MaxCover h' I' S' ∧ ContainsPair h' S' := by
  refine ⟨⟨hs.2.1,(hs.covered h h').mp hc.2.1,?_⟩,?_⟩
  · intro j hj hj' he
    obtain ⟨i,hi⟩ := s.e.surjective (⟨j,hj⟩ : I')
    have he' : (s.e i).val = j := congrArg Subtype.val hi
    have hcov := ((SitesMap.Correspond.single s i).union hs).covered h h'
    simp only [singleton_union,he'] at hcov
    rw [← he'] at hj'
    exact hc.2.2 _ i.property (mt (hs.2.2 i).mpr hj') (hcov.mpr he)
  obtain ⟨i,hi,j,hj,hne,hu⟩ := hp
  let a : I := ⟨i,hs.1 hi⟩
  let b : I := ⟨j,hs.1 hj⟩
  have hpair := ((SitesMap.Correspond.single s a).union
    (SitesMap.Correspond.single s b)).hit h h'
  simp only [singleton_union] at hpair
  exact ⟨_,(hs.2.2 a).mpr hi,_,(hs.2.2 b).mpr hj,
    fun e ↦ hne (congrArg Subtype.val (s.e.injective (Subtype.ext e))),mt hpair.mpr hu⟩

theorem sub_budget_bound (G : Global h μ) (hw : 2 < wt D I μ)
    (hc : MaxCover h I S) (hp : ContainsPair h S)
    (hq : Cancellation D F I q) (hb : beta q = 1)
    (hs : ∀ i : I, i.val ∈ S → coeff h q i = 1)
    {a : Index ι κ} (ht : 0 ≤ t) (he : ∀ x,
      slack D F q x = slack D F (atom a) x + slack D F t x)
    (ha : 2/3 ≤ beta (atom a)) : S.card ≤ largeBound := by
  have hβ := he 0
  simp only [slack,reading,mulVec_zero,dotProduct_zero,sub_zero] at hβ
  have hl (P : Form n) (hd : Dominates D F q P) (i) (hi : i ∈ S) : Lower D I P i 1 :=
    (hs ⟨i,hc.1 hi⟩ hi) ▸ dom_lower h hq hd ⟨i,hc.1 hi⟩
  rcases a with ⟨i|k,b⟩ <;> cases b <;> rw [atom_beta] at ha hβ <;> norm_num [rhs] at hβ ha
  · apply position_bound (a := i) G hc.1
    apply hl
    intro x hx
    have hh := he x
    rw [slack,slack,slack,atom_beta,atom_read] at hh
    change beta q - reading D F q x = 1 - position D i x + (beta t - reading D F t x) at hh
    linarith [lower_only F ht (by linarith) hx]
  obtain ⟨j,hj⟩ := one_upper D F ht (by linarith)
  have hd : Dominates D F q (centered F j - centered F k) := by
    intro x hx
    have hh := he x
    rw [slack,slack,slack,atom_beta,atom_read] at hh
    change beta q - reading D F q x = 2/3 - (F *ᵥ x) k + (beta t - reading D F t x) at hh
    rw [LinearMap.sub_apply]
    change _ ≤ centered F j x - -(F *ᵥ x) k
    linarith [hj x hx]
  exact difference_bound G hw hc hp (dom_free hq hd) (hl _ hd)

theorem vertex_budget_bound (G : Global h μ) (hw : 2 < wt D I μ)
    (hc : MaxCover h I S) (hp : ContainsPair h S)
    (hq : Cancellation D F I q) (hb : beta q = 1)
    (hs : ∀ i : I, i.val ∈ S → coeff h q i = 1)
    {a : Index ι κ} (ht : 0 ≤ t) (he : ∀ x,
      slack D F q x = slack D F (atom a) x + slack D F t x)
    (hv : Positive.Vertex D F v) (hz : wt D I v = 0)
    (ha : 2/3 ≤ slack D F (atom a) v) : S.card ≤ largeBound := by
  obtain ⟨ι',κ',_,_,D',F',γ',I',s,h',_,hg⟩ := shift_data h G.excludes hv hz
  obtain ⟨μ',_,G',hw'⟩ := hg _ G
  obtain ⟨S',hS',he'⟩ := corresponding s hc.1
  obtain ⟨hc',hp'⟩ := move_max h h' hS' hc hp
  obtain ⟨q',hq',hb',hh',hu'⟩ := s.preserve h h' hq (by linarith)
  obtain ⟨t',ht',he''⟩ := s.pull ht
  obtain ⟨b,ha'⟩ := s.backward a
  rw [he']
  refine sub_budget_bound G' (by linarith) hc' hp' hq' (hb'.trans hb) ?_
    (a := b) ht' (fun x ↦ ?_) ?_
  · intro j hj
    obtain ⟨i,rfl⟩ := s.e.surjective j
    exact (hu' i).trans (hs i ((hS'.2.2 i).mp hj))
  · rw [hh',he,he'']
    exact congrArg (· + slack D F t (s.point x)) (ha' x)
  have hh := ha' 0
  rw [map_zero,add_zero] at hh
  rw [hh] at ha
  simpa [slack,reading] using ha

theorem upper_free (G : Global h μ) (hw : 2 < wt D I μ)
    (hc : MaxCover h I S) (hp : ContainsPair h S) (hbig : largeBound < S.card)
    (hq : Cancellation D F I q) (hb : beta q = 1)
    (hs : ∀ i : I, i.val ∈ S → coeff h q i = 1)
    (ht : 0 ≤ t) (he : ∀ x,
      slack D F q x = slack D F (atom (.inr k,false)) x + slack D F t x) :
    Free D I (centered F k) := by
  by_contra hn
  obtain ⟨r,hr,hz,hk⟩ := negative_ray h hn
  change -(F *ᵥ realVec r) k = -1 at hk
  apply hbig.not_ge
  by_cases ha : ∃ j, centered F j (realVec r) = 1
  · obtain ⟨j,hj⟩ := ha
    obtain ⟨hv,hw',_⟩ := shift h G.excludes hr hz hj
    apply vertex_budget_bound G hw hc hp hq hb hs ht he hv hw'
    simp [slack_atom,thirdStep,mulVec_smul]
    linarith
  obtain ⟨hv,hw'⟩ := double_vertex h hr (k := k) hk ha hz
  apply vertex_budget_bound G hw hc hp hq hb hs ht he hv hw'
  simp [slack_atom,doubleStep,mulVec_smul]
  linarith

end GroupOptimization.TrimodularIP.Linkage
