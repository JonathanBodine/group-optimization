import TrimodularIP.Caps.UniqueStar

/-! # The double star and all its incident witnesses (§7.4) -/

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


def ForcedPairs (h : LocalData D F γ I) (S : Finset ι) (l : ι) :=
  ∀ a b : S, a ≠ b → hitGraph h S l a b → ∀ r, PairRow D F I a.val b.val r →
    Through D F I r l

namespace Core

theorem doubleLift (A : Core h S) (hx : Excludes D F γ) (hc : Complete h)
    (hl : l ∈ I) (hn : l ∉ S) (hm : ¬ ∃ i, Star (hitGraph h S l) i)
    (hu : x ∈ Lifts D I l) :
    (∃ a b, DoubleStar (leafGraph D F I S x) a b) ∧
    ∀ a b : S, a ≠ b → leafGraph D F I S x a b →
      ∀ r, PairRow D F I a.val b.val r → centered F r x = 2/3 := by
  have hi : ∀ i, leafIndex S l i ∈ I := by
    rintro (_|i)
    · exact hl
    exact A.ordinary.1.inside i.property
  have hd : Injective (leafIndex S l) := by
    rintro (_|i) (_|j) he
    · rfl
    · exact (hn ((show l = j.val from he).symm ▸ j.property)).elim
    · exact (hn ((show i.val = l from he) ▸ i.property)).elim
    exact congrArg some (Subtype.ext he)
  obtain ⟨c,u,⟨hg,hs,_⟩,he⟩ := simultaneousPrescribed (R := ∅) h hx
    (by constructor <;> simp) hi hd none hu (by simp)
  have hj := selectedJoint h hx hs hg (by rw [leafImage];exact A.addFree hx hc hl hn)
  subst x
  have ht := A.ordinary.exact hx hc A.large (v := some) (U := u) (o := none)
    (fun i ↦ hs.1.lifts (some i)) hu
  have hn' := A.noIsolate hc hl hn
  have hc' : 5 ≤ Fintype.card S := by simpa using A.large
  have hi' : NoIsolate (leafGraph D F I S (u none)) := by
    intro i
    obtain ⟨j,hij,hh⟩ := hn' i
    exact ⟨_,hij,hitGraph.sub hh hu⟩
  rcases (ht.full h).starsLarge h.rows hj hc' hi' with ⟨a,ha⟩|⟨a,b,hab⟩
  · exact (hm ⟨_,subStar ha hn' hitGraph.symm (fun e ↦ hitGraph.sub e hu)⟩).elim
  exact ⟨⟨_,_,hab⟩,fun _ _ hij hh _ hr ↦ ht.doubleForced h hj (by omega) hab hij hh hr⟩

theorem shape (A : Core h S) (hx : Excludes D F γ) (hc : Complete h)
    (hl : l ∈ I) (hn : l ∉ S) :
    (∃ a, Star (hitGraph h S l) a) ∨
      ((∃ a b, DoubleStar (hitGraph h S l) a b) ∧ ForcedPairs h S l) := by
  by_cases hm : ∃ a, Star (hitGraph h S l) a
  · exact .inl hm
  right
  have H (x) := A.doubleLift hx hc hl hn hm (x := x)
  have uniform (x) (hx' : x ∈ Lifts D I l) (a b : S) (hab : a ≠ b)
      (he : leafGraph D F I S x a b) (r) (hr : PairRow D F I a.val b.val r) :
      Through D F I r l := by
    obtain ⟨e,f,hef⟩ := (H x hx').1
    intro w hw
    have hy : realVec w ∈ Lifts D I l := ⟨w,hw,rfl⟩
    obtain ⟨i,j,hij⟩ := (H _ hy).1
    have hsub : ∀ {i j}, hitGraph h S l i j → leafGraph D F I S x i j :=
      fun h ↦ hitGraph.sub h hx'
    have hsub' : ∀ {i j}, hitGraph h S l i j → leafGraph D F I S (realVec w) i j :=
      fun h ↦ hitGraph.sub h hy
    have hc' : 5 ≤ Fintype.card S := by simpa using A.large
    have hi' := A.noIsolate hc hl hn
    have hs := A.noSingle hc hl hn
    have he' := doubleSubset hc' hs hitGraph.symm hi' hm hsub hef hsub' hij
    have hf' := doubleSubset hc' hs hitGraph.symm hi' hm hsub hef.flip hsub' hij
    apply (H _ hy).2 _ _ hab _ _ hr
    apply (hij.2 _ _ hab).mpr
    have := (hef.2 _ _ hab).mp he
    grind
  obtain ⟨y,hy,_⟩ := best_exists h (P := 0) (by intro z hz;simp) hl
  obtain ⟨a,b,hab⟩ := (H _ hy).1
  refine ⟨⟨a,b,hab.1,fun i j hij ↦ ?_⟩,fun i j hij he ↦ uniform _ hy i j hij (hitGraph.sub he hy)⟩
  rw [← hab.2 _ _ hij]
  refine ⟨fun e ↦ hitGraph.sub e hy,fun e ↦ ?_⟩
  obtain ⟨r,hr,hry⟩ := e
  have hu := uniform _ hy i j hij ⟨_,hr,hry⟩ r hr
  have hm' : ({l,i.val,j.val} : Finset ι) ⊆ insert l S := insert_subset (mem_insert_self _ _)
    (insert_subset (mem_insert_of_mem i.property) (singleton_subset_iff.mpr (mem_insert_of_mem j.property)))
  exact ((A.addFree hx hc hl hn).mono hm').hit h hx
    (hm'.trans (insert_subset hl A.ordinary.1.inside)) ⟨r,hr.free,by
      simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨hu,hr.left,hr.right⟩⟩

end Core

end GroupOptimization.TrimodularIP.Caps
