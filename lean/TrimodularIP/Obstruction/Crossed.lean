import TrimodularIP.Obstruction.Agreement

/-! # An isolated clear triple forces a crossing (Lemma 6.11) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

def Crossed (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I S : Finset ι) :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ x y d, Crossing D F I i j x y d

namespace Isolated
variable (H : Isolated h S)
include H

theorem force_triple (hex : Excludes D F γ) (hc : Clear D I S) (hn : ¬ Crossed D F I S)
    (hp : p ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hpi : p ≠ i) (hpj : p ≠ j) (hij : i ≠ j) :
    ∃ k l m, Free D I (triple F k l m) ∧ Lower D I (triple F k l m) p 1 ∧
      Lower D I (triple F k l m) i 1 ∧ UnitMin D I (triple F k l m) j (-1) := by
  have hs := H.no_single (no_two h hex) hp hi hpi
  obtain ⟨P,hu,hf,he⟩ := (certificates h hex (H.subset hp) (H.subset hi) hpi).resolve_left hs
  have ha := he p (by simp)
  have hb := he i (by simp)
  have hv := H.empty hex hc hp hi hj hpi hpj hij hu hf ha hb
  obtain ⟨r,hr,hr'⟩ := hv.2
  rcases hu with ⟨a,rfl⟩|⟨k,l,rfl⟩|⟨k,l,m,rfl⟩
  · have : 0 ≤ position D a (realVec r) := hr.1.nonneg _
    linarith
  · obtain ⟨e,hray,hker,he₁,he₂⟩ := match_ray h hs hf ha hb
    obtain ⟨x,y,hc⟩ := match_crossing h (no_two h hex) (H.subset hp) (H.subset hj) hf
      rfl ha (show realVec r ∈ Lifts D I j from ⟨r,hr,rfl⟩) (by rw [hr'];norm_num)
      hray hker he₁ he₂
    exact (hn ⟨p,hp,j,hj,hpj,x,y,_,hc⟩).elim
  exact ⟨k,l,m,hf,ha,hb,hv⟩

theorem crossed (hex : Excludes D F γ) (hc : Clear D I S)
    (hp : p ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hpi : p ≠ i) (hpj : p ≠ j) (hij : i ≠ j) : Crossed D F I S := by
  by_contra hn
  obtain ⟨k,l,m,hf,h₀,h₁,h₂⟩ := H.force_triple hex hc hn hp hi hj hpi hpj hij
  obtain ⟨k',l',m',hg,g₀,g₂,g₁⟩ := H.force_triple hex hc hn hp hj hi hpj hpi hij.symm
  obtain ⟨y,hy,ho⟩ := H.midpoint hex hp hi hj hpi hpj hij
  have hm := hc {p,i,j} (insert_subset hp (insert_subset hi (singleton_subset_iff.mpr hj)))
  have hnt := no_two h hex
  obtain ⟨u,hu,hv⟩ := agreement h hnt (H.subset hp) (H.subset hi) (H.subset hj) hpi hpj hij hm
    (.inr (.inr ⟨k,l,m,rfl⟩)) (.inr (.inr ⟨k',l',m',rfl⟩))
    hf hg h₀ h₁ h₂.1 g₀ g₁.1 g₂ hy ho
  have ob : Linkage.Obstruction D F I (triple F k l m) :=
    ⟨hnt,hf,p,H.subset hp,i,H.subset hi,hpi,h₀,h₁,H.no_single hnt hp hi hpi⟩
  have hm' : ¬ Marked D I (univ.image (three p i j)) := by
    apply hc
    intro a ha
    obtain ⟨l,_,rfl⟩ := mem_image.mp ha
    exact inside_three hp hi hj l
  obtain ⟨d,hd⟩ := adjacent_b (p := three p i j) h ob rfl rfl h₀ h₁ h₂ g₀ g₁ g₂
    (H.no_single hnt hp hj hpj) hm' hu hv
  exact hn ⟨i,hi,j,hj,hij,_,_,_,hd⟩

end Isolated
end GroupOptimization.TrimodularIP.Obstruction
