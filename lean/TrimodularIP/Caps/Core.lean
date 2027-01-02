import TrimodularIP.Caps.Ordinary

/-! # Adding one external site to a maximum ordinary cap (§7.4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l : ι} {a b e : S} {μ : Fin n → ℝ}


structure Core (h : LocalData D F γ I) (S : Finset ι) : Prop where
  ordinary : Ordinary h S
  large : 5 ≤ S.card
  maximum : ∀ T, Cap h T → T.card ≤ S.card

def NoSingle {α : Type} (G : α → α → Prop) := ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
  G j k → ¬ G i j → ¬ G i k → False

namespace Core

theorem nonempty (A : Core h S) (hc : Complete h) (hl : l ∈ I) (hn : l ∉ S) :
    ¬ Edgeless (hitGraph h S l) := by
  intro he
  have hs := insert_subset hl A.ordinary.1.inside
  have no (i j) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : ¬ Hit h {l,i,j} :=
    he ⟨i,hi⟩ ⟨j,hj⟩ (mt (congrArg Subtype.val) hij)
  have hcap : Cap h (insert l S) := by
    refine ⟨hs,fun _ h _ g ↦ hc _ (hs h) _ (hs g),?_⟩
    intro i hi₀ j hj₀ k hk₀ hij hik hjk
    rcases mem_insert.mp hi₀ with rfl|hi
    · exact no _ _ ((mem_insert.mp hj₀).resolve_left hij.symm)
        ((mem_insert.mp hk₀).resolve_left hik.symm) hjk
    rcases mem_insert.mp hj₀ with rfl|hj
    · rw [show ({i,j,k} : Finset ι) = {j,i,k} by ext;simp;tauto]
      exact no _ _ hi ((mem_insert.mp hk₀).resolve_left hjk.symm) hik
    rcases mem_insert.mp hk₀ with rfl|hk
    · rw [show ({i,j,k} : Finset ι) = {k,i,j} by ext;simp;tauto]
      exact no _ _ hi hj hij
    exact A.ordinary.1.triple _ hi _ hj _ hk hij hik hjk
  have := A.maximum _ hcap
  rw [card_insert_of_notMem hn] at this
  omega

theorem noSingle (A : Core h S) (hc : Complete h) (hl : l ∈ I) (hn : l ∉ S) :
    NoSingle (hitGraph h S l) := by
  intro i j k hij hik hjk he hj hk
  have c := A.ordinary.1
  have ne (i : S) : i.val ≠ l := fun he ↦ hn (he ▸ i.property)
  have hix := Subtype.val_injective.ne hij
  have hiy := Subtype.val_injective.ne hik
  have hjy := Subtype.val_injective.ne hjk
  have hm (j : S) (hm : ¬ hitGraph h S l i j) : ¬ Hit h {i.val,l,j.val} := by
    rwa [show ({i.val,l,j.val} : Finset ι) = {l,i.val,j.val} by ext; simp; tauto]
  exact fourSite h (ne i) hix hiy (ne j).symm (ne k).symm hjy
    (hc _ (c.inside i.property) _ hl (ne i)) (c.pair _ i.property _ j.property hix)
    (c.pair _ i.property _ k.property hiy) (hm _ hj) (hm _ hk)
    (c.triple _ i.property _ j.property _ k.property hix hiy hjy) he

theorem noIsolate (A : Core h S) (hc : Complete h) (hl : l ∈ I) (hn : l ∉ S) :
    NoIsolate (hitGraph h S l) := by
  have hh := A.nonempty hc hl hn
  unfold Edgeless at hh
  push Not at hh
  obtain ⟨a,b,hab,he⟩ := hh
  intro i
  by_cases hia : i = a
  · subst i; exact ⟨b,hab,he⟩
  by_cases hib : i = b
  · subst i; exact ⟨a,hab.symm,hitGraph.symm he⟩
  by_contra! hg
  exact A.noSingle hc hl hn i a b hia hib hab he (hg _ hia) (hg _ hib)

/-- A neighbor of i gives a witness through i and l. Propagating on
a putative mark forces a third universal core hit. -/
theorem addFree (A : Core h S) (hx : Excludes D F γ) (hc : Complete h)
    (hl : l ∈ I) (hn : l ∉ S) : TripleFree D I (insert l S) := by
  intro T ht hm
  by_cases hlt : l ∈ T
  · have hc' : (T.erase l).card = 2 := by rw [card_erase_of_mem hlt,hm.1]
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hc'
    have hS : ({i,j} : Finset ι) ⊆ S := by
      rw [← he]
      exact fun k hk ↦ (mem_insert.mp (ht (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    have hi := hS (show i ∈ ({i,j} : Finset ι) by simp)
    have hj := hS (show j ∈ ({i,j} : Finset ι) by simp)
    have hm' : Marked D I {l,i,j} := by rw [← he,insert_erase hlt];exact hm
    obtain ⟨k,hik,hk⟩ := A.noIsolate hc hl hn ⟨i,hi⟩
    change Hit h {l,i,k.val} at hk
    have hjk : j ≠ k.val := fun e ↦ marked_not_hit h hm' (e.symm ▸ hk)
    obtain ⟨r,hf,hr⟩ := hit_single h hk
    have hu := (spans_single h (no_two h hx) hf (hr l (by simp)) (hr i (by simp))).2.2 _ hm'
    exact A.ordinary.privatePair hx hi hj k.property hij (Subtype.val_injective.ne hik)
      hjk ⟨hf,hr i (by simp),hu⟩ (hr _ (by simp))
  exact A.ordinary.2 _ (fun i hi ↦ (mem_insert.mp (ht hi)).resolve_left (fun e ↦ hlt (e ▸ hi))) hm

end Core

end GroupOptimization.TrimodularIP.Caps
