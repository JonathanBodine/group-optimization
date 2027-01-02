import TrimodularIP.Sites.Omitted

/-! # Lemma 5.8(c), maximal covers through an unlinked pair -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

def positiveSet (h : LocalData D F γ I) (q : Index ι κ → ℤ) :=
  I.filter fun i ↦ normal h q i = 1

def hitSet (h : LocalData D F γ I) (q : Index ι κ → ℤ) :=
  I.filter fun i ↦ normal h q i = 2/3

theorem positive_covered (h : LocalData D F γ I) (hq : Cancellation D F I q) (hb : beta q = 1) :
    Covered h (positiveSet h q) :=
  (covered_def _ _).mpr ⟨filter_subset _ _,q,hq,hb,fun _ hi ↦ (mem_filter.mp hi).2⟩

theorem hitSet_hit (h : LocalData D F γ I) (hq : Cancellation D F I q) (hb : beta q = 1/3) :
    Hit h (hitSet h q) :=
  (hit_def _ _).mpr ⟨filter_subset _ _,q,hq,hb,fun _ hi ↦ (mem_filter.mp hi).2⟩

theorem negative_off (A : Anchors h p l) (hex : Excludes D F γ)
    (hq : Cancellation D F I q) (hb : beta q = 1)
    (hp : p ∈ positiveSet h q) (hl : l ∈ positiveSet h q)
    (hi : i ∈ I) (hn : ¬ Covered h (insert i (positiveSet h q))) :
    normal h q i = -1 := by
  have hs := positive_covered h hq hb
  obtain ⟨U,hU,H⟩ := failure_exists (erase_leaves (insert_subset hi hs.1) p l)
    (fun hc ↦ hn (hc.mono ((subset_insert l _).trans (anchors_erase p l _))))
  have he (j) (hj : j ∈ U) (hne : j ≠ i) : j ∈ positiveSet h q := by
    have hj' := (mem_erase.mp (mem_erase.mp (hU hj)).2).2
    exact (mem_insert.mp hj').resolve_left hne
  have hiU : i ∈ U := by
    by_contra hn
    apply H.miss
    exact hs.mono (insert_subset hp (insert_subset hl
      (fun j hj ↦ he j hj (fun e ↦ hn (e ▸ hj)))))
  refine H.omitted A hex hiU hq hb (fun j hj ↦ ?_)
  have hj' : j ∈ positiveSet h q := by
    simp only [anchors,mem_insert,mem_erase] at hj
    rcases hj with rfl|rfl|⟨hne,hj⟩
    · exact hp
    · exact hl
    exact he j hj hne
  exact (mem_filter.mp hj').2

theorem anchor_choice (h : LocalData D F γ I) (hp : p ∈ I) (hl : l ∈ I)
    (hn : ¬ Hit h {p,l}) : Anchors h p p ∨ Anchors h p l := by
  by_cases h' : Hit h {p}
  · exact .inr ⟨hp,hl,hn,fun _ ↦ h'⟩
  exact .inl (one_anchor hp h')

theorem maximal_signs (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hq : Cancellation D F I q) (hb : beta q = 1)
    (hp : p ∈ positiveSet h q) (hl : l ∈ positiveSet h q) (hn : ¬ Hit h {p,l})
    (hmax : ∀ t, Cancellation D F I t → beta t = 1 → positiveSet h q ⊆ positiveSet h t →
      positiveSet h t ⊆ positiveSet h q) (hi : i ∈ I) :
    normal h q i = 1 ∨ normal h q i = -1 := by
  by_cases he : i ∈ positiveSet h q
  · exact .inl (mem_filter.mp he).2
  have hf : ¬ Covered h (insert i (positiveSet h q)) := by
    intro hc
    obtain ⟨hs,t,ht,hb',he'⟩ := (covered_def _ _).mp hc
    have ht' : insert i (positiveSet h q) ⊆ positiveSet h t :=
      fun j hj ↦ mem_filter.mpr ⟨hs hj,he' j hj⟩
    exact he (hmax t ht hb' ((subset_insert _ _).trans ht') (ht' (mem_insert_self _ _)))
  right
  rcases anchor_choice h (mem_filter.mp hp).1 (mem_filter.mp hl).1 hn with A|A
  · exact negative_off A hex hq hb hp hp hi hf
  exact negative_off A hex hq hb hp hl hi hf

end Projection
end GroupOptimization.TrimodularIP.Sites
