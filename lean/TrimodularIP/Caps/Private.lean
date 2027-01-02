import TrimodularIP.Caps.Spokes
import TrimodularIP.Caps.Simultaneous
import TrimodularIP.Caps.ThreeRay
import TrimodularIP.Linkage.Three
import TrimodularIP.Sites.Hit

/-! # Private leaves in Claim 7.C -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {h : LocalData D F γ I} {p : τ → ι} {c : Form n} {i j k l : ι}
  {r s t : κ} {R : Finset κ} {a b e o : τ}

def TripleFree (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) :=
  ∀ T ⊆ S, ¬ Marked D I T

theorem TripleFree.mono (h : TripleFree D I S) (ht : T ⊆ S) : TripleFree D I T :=
  fun U hu ↦ h U (hu.trans ht)

theorem TripleFree.noMulti [Fintype κ] (ht : TripleFree D I S) (h : LocalData D F γ I)
    (hx : Excludes D F γ) : NoMulti D I S := by
  intro r hr hs
  by_contra! hn
  obtain ⟨T,hT,hm⟩ := markedTriple h hx hr hn
  exact ht T (hT.trans hs) hm

theorem TripleFree.hit [Fintype κ] (ht : TripleFree D I S) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hi : S ⊆ I) (hs : Single D F I S) : Hit h S :=
  single_hit h hi (ht.noMulti h hx) hs

theorem tripleFreeThree (hn : ¬ Marked D I {i,j,k}) : TripleFree D I {i,j,k} := by
  intro T ht hm
  have hc := hm.1
  have he := eq_of_subset_of_card_le ht (by
    rw [hc]
    have := card_insert_le i {j,k}
    have := card_insert_le j {k}
    simp only [card_singleton] at *
    omega)
  exact hn (he ▸ hm)

structure Spoke (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I S : Finset ι) (l i : ι) (r : κ) : Prop where
  free : Free D I (centered F r)
  center : Through D F I r l
  leaf : Through D F I r i
  privateLeaf : ∀ j ∈ S, j ≠ i → ¬ Through D F I r j

theorem Spoke.noMark (w : Spoke D F I S l i r) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hj : j ∈ S) (hne : j ≠ i) : ¬ Marked D I {l,i,j} :=
  fun hm ↦ w.privateLeaf _ hj hne
    ((spans_single h (no_two h hx) w.free w.center w.leaf).2.2 _ hm)

theorem spokeTripleFree (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hs : TripleFree D I S) (hw : ∀ i ∈ S, ∃ r, Spoke D F I S l i r) :
    TripleFree D I (insert l S) := by
  intro T ht hm
  by_cases hl : l ∈ T
  · have hc : (T.erase l).card = 2 := by rw [card_erase_of_mem hl,hm.1]
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hc
    have hS : ({i,j} : Finset ι) ⊆ S := by
      rw [← he]
      exact fun k hk ↦ (mem_insert.mp (ht (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    obtain ⟨r,w⟩ := hw _ (hS (show i ∈ ({i,j} : Finset ι) by simp))
    exact w.noMark h hx (hS (by simp)) hij.symm (by rw [← he,insert_erase hl]; exact hm)
  exact hs _ (fun i hi ↦ (mem_insert.mp (ht hi)).resolve_left (fun he ↦ hl (he ▸ hi))) hm

theorem Spoke.trace (w : Spoke D F I S (p o) (p a) r) (h : LocalData D F γ I)
    (hu : Simultaneous D F I R p u c) (hr : r ∈ R) (hb : p b ∈ S) (he : p e ∈ S)
    (hba : b ≠ a) (hea : e ≠ a) : PrivateTrace F u a b e o r := by
  have H := hu.2.1.1
  exact ⟨universalLift w.leaf (H.lifts _),
    missedAtMinimum h (H.lifts b) (hu.2.2 _ hr _) (w.privateLeaf _ hb (H.distinct.ne hba)),
    missedAtMinimum h (H.lifts e) (hu.2.2 _ hr _) (w.privateLeaf _ he (H.distinct.ne hea)),
    universalLift w.center (H.lifts _)⟩

theorem privateSpokes [Fintype κ] [Fintype τ] (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hu : Simultaneous D F I R p u c)
    (hp : univ.image p ⊆ ({p o,p a,p b,p e} : Finset ι))
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (hn : ¬ Marked D I {p a,p b,p e})
    (hr : r ∈ R) (hs : s ∈ R) (ht : t ∈ R)
    (wr : Spoke D F I {p a,p b,p e} (p o) (p a) r)
    (ws : Spoke D F I {p a,p b,p e} (p o) (p b) s)
    (wt : Spoke D F I {p a,p b,p e} (p o) (p e) t) :
    (∀ f, |(stacked D F *ᵥ (u a + u b + u e)) f| ≤ 3/2) ∧
    ∀ j, centered F j (u a) = 2/3 → centered F j (u b) = 2/3 →
      centered F j (u e) = 2/3 → False := by
  have hf := spokeTripleFree (l := p o) (S := {p a,p b,p e}) h hx (tripleFreeThree hn) (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨_,wr⟩
    · exact ⟨_,ws⟩
    · exact ⟨_,wt⟩)
  exact spokeBound h hx hu.2.1 hu.1 (hf.mono hp)
    (wr.trace h hu hr (by simp) (by simp) hab.symm hae.symm)
    (ws.trace h hu hs (by simp) (by simp) hab hbe.symm)
    (wt.trace h hu ht (by simp) (by simp) hae hbe)

end GroupOptimization.TrimodularIP.Caps
