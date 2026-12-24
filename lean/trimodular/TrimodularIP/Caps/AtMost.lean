import TrimodularIP.Caps.Cover

/-! # Four private leaves force the three-row covering alternative -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}

variable {R : Finset κ} {l : ι}

structure Leaves (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I S : Finset ι) (l : ι) : Prop where
  center : l ∈ I
  inside : S ⊆ I
  outside : l ∉ S
  spokes : ∀ i ∈ S, ∃ r, Spoke D F I S l i r

def FullStar (h : LocalData D F γ I) (S : Finset ι) (l : ι) :=
  ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, j ≠ k → (Hit h {l,j,k} ↔ j = i ∨ k = i)

/-- First conclusion of Claim 7.F, quantified over the leaves. -/
def FourLeaves (h : LocalData D F γ I) :=
  ∀ S l, Leaves D F I S l → S.card = 4 → Cap h (insert l S) ∨ FullStar h S l

def HasFive (h : LocalData D F γ I) := ∃ S, Cap h S ∧ S.card = 5

omit [Fintype κ] in
theorem CoverAt.leaves (c : CoverAt D F I l R) (hl : l ∈ I)
    {f : Fin 4 → κ} {p : Fin 4 → ι} (hf : Injective f)
    (hr : ∀ i, f i ∈ R) (hp : ∀ i, Only D F I R (f i) (p i)) :
    Leaves D F I (univ.image p) l := by
  refine ⟨hl,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hp i).inside
  · intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    have eq (j) := (hp i).uniqueRow _ (hr j) (by rw [he];exact c.center _ (hr j))
    exact (show (0 : Fin 4) ≠ 1 by decide) (hf ((eq 0).trans (eq 1).symm))
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine ⟨f i,c.free _ (hr i),c.center _ (hr i),(hp i).through,?_⟩
  intro y hy hyi hh
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact hyi (congrArg p (hf ((hp j).uniqueRow _ (hr i) hh)).symm)

theorem CoverAt.atMostThree (c : CoverAt D F I l R) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hl : l ∈ I) (hf : FourLeaves h) (hn : ¬ HasFive h)
    (hm : ∀ Q, CoverAt D F I l Q → R.card ≤ Q.card) : R.card ≤ 3 := by
  by_contra! hc
  obtain ⟨f,hin,hR⟩ := enumerate (m := 4) hc
  obtain ⟨a,b,ha,hb,hab⟩ := c.badPair h hx hl hm (hR 0) (hR 1) (hin.ne (by decide)) (by omega)
  obtain ⟨u,v,hu,hv,huv⟩ := c.badPair h hx hl hm (hR 2) (hR 3) (hin.ne (by decide)) (by omega)
  let p := ![a,b,u,v]
  have hp (i) : Only D F I R (f i) (p i) := by
    fin_cases i <;> first | exact ha | exact hb | exact hu | exact hv
  have hpi : Injective p := fun i j he ↦ hin (by
    by_contra hne;exact (hp i).ne (hp j) (hR j) hne he)
  have hs := c.leaves hl hin hR hp
  have h4 : (univ.image p).card = 4 := by rw [card_image_of_injective _ hpi];simp
  rcases hf _ _ hs h4 with hcap|⟨x,hx,hstar⟩
  · exact hn ⟨_,hcap,by rw [card_insert_of_notMem hs.outside,h4]⟩
  have mem (i) := mem_image_of_mem p (mem_univ i)
  have edge (i j : Fin 4) (hij : i ≠ j) := (hstar _ (mem i) _ (mem j) (hpi.ne hij)).mpr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  fin_cases i
  · exact hab (edge 0 1 (by decide) (.inl rfl))
  · exact hab (edge 0 1 (by decide) (.inr rfl))
  · exact huv (edge 2 3 (by decide) (.inl rfl))
  exact huv (edge 2 3 (by decide) (.inr rfl))

omit [Fintype κ] in
theorem toThree (c : CoverAt D F I l R) (hl : l ∈ I) (hc : R.card ≤ 3) :
    ∃ A, CenterCover D F I l A := by
  obtain ⟨r,hr,_⟩ := c.cover _ hl
  let _ : Nonempty R := ⟨⟨r,hr⟩⟩
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (show Fintype.card R ≤ Fintype.card (Fin 3) by
    simpa using hc)
  let A := fun i ↦ (invFun f i).val
  refine ⟨A,⟨fun i ↦ c.free _ (invFun f i).property,?_⟩,fun i ↦ c.center _ (invFun f i).property⟩
  intro j hj
  obtain ⟨s,hs,hu⟩ := c.cover _ hj
  refine ⟨f ⟨s,hs⟩,?_⟩
  unfold A
  rw [leftInverse_invFun f.injective]
  exact hu

theorem throughThree (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hc : Complete h) (hi : 1 < I.card) (hf : FourLeaves h) (hn : ¬ HasFive h)
    (l) (hl : l ∈ I) : ∃ A, CenterCover D F I l A := by
  obtain ⟨R,hR⟩ := coverExists h hc hl hi
  obtain ⟨Q,hQ,hm⟩ := exists_min_image (univ.filter (CoverAt D F I l)) Finset.card
    ⟨R,mem_filter.mpr ⟨mem_univ _,hR⟩⟩
  have hq := (mem_filter.mp hQ).2
  exact toThree hq hl (hq.atMostThree h hx hl hf hn
    (fun S hs ↦ hm _ (mem_filter.mpr ⟨mem_univ _,hs⟩)))

end GroupOptimization.TrimodularIP.Caps
