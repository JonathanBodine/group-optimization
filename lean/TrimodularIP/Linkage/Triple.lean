import TrimodularIP.Linkage.Target

/-! # Lemma 6.5, universal hits on marked triples -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}


/-- Excludes position certificates. -/
def CenteredCertificate (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (i j : ι) :=
  Single D F I {i,j} ∨ ∃ P,
    ((∃ k l, P = centered F k - centered F l) ∨ ∃ k l m, P = triple F k l m) ∧
    Free D I P ∧ Lower D I P i 1 ∧ Lower D I P j 1

/-- For prescribed single and difference certificates use spans_single
and spans_diff to obtain the prescribed row. -/
theorem triple_forward (h : LocalData D F γ I) (hn : NoTwo D I)
    (hm : Projection.Marked D I {i,j,a}) (hc : CenteredCertificate D F I i j) :
    ∃ k, Spans D I (centered F k) i j := by
  by_cases hs : Single D F I {i,j}
  · obtain ⟨k,hf,hu⟩ := hs
    exact ⟨k,spans_single h hn hf (hu i (by simp)) (hu j (by simp))⟩
  obtain ⟨P,hp,hf,hi,hj⟩ := hc.resolve_left hs
  rcases hp with ⟨k,l,rfl⟩|⟨k,l,m,he⟩
  · exact ⟨k,spans_diff h hn hf hi hj⟩
  have ht := three_of_marked hm
  have ho : Obstruction D F I P :=
    ⟨hn,hf,i,ht.inside 0,j,ht.inside 1,
      show three i j a 0 ≠ three i j a 1 from ht.distinct.ne (by decide),hi,hj,hs⟩
  obtain ⟨k',_,_,_,hk,_⟩ := spans_sum h ho ht hi hj he
  exact ⟨k',hk⟩

theorem triple_converse (h : LocalData D F γ I) (hn : NoTwo D I)
    (hm : Projection.Marked D I {i,j,a})
    (hi : Universal D I (centered F k) i) (hj : Universal D I (centered F k) j)
    (hc : Certificate D F I {i,a}) : Universal D I (centered F k) a := by
  have ht := three_of_marked hm
  obtain ⟨P,hf,hu,he⟩ := ht.certified h hn hc
  intro r hr
  obtain ⟨u,⟨hs,c,hg,hsel⟩,hx⟩ := prescribe (s := 2) h ht.inside ht.distinct hf
    (he _ ⟨r,hr,rfl⟩)
  have h₁ := universal_apply hi (hs.1.lifts 0)
  have h₂ := universal_apply hj (hs.1.lifts 1)
  obtain ⟨f,d,hd⟩ := selection_witness h hn (by simp) hu hg hsel hs
    ⟨k,0,mem_univ _,1,mem_univ _,by decide,h₁,h₂⟩
  rw [← hx]
  exact hd.hits_all h hs.1 (mem_univ 0) (mem_univ 1) (by decide) h₁ h₂ 2 (mem_univ _)

end GroupOptimization.TrimodularIP.Linkage
