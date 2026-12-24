import TrimodularIP.Caps.Remove
import TrimodularIP.Caps.Ordinary
import TrimodularIP.Obstruction.Five

/-! # Spokes and separating witnesses before a shift (Claims 7.E–F and §7.4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}


variable {h : LocalData D F γ I} {U : Finset ι}

omit [Fintype κ] in
theorem Leaves.restrict (L : Leaves D F I S l) (ht : T ⊆ S) : Leaves D F I T l := by
  refine ⟨L.center,ht.trans L.inside,fun hn ↦ L.outside (ht hn),fun i hi ↦ ?_⟩
  obtain ⟨r,w⟩ := L.spokes i (ht hi)
  exact ⟨r,w.free,w.center,w.leaf,fun j hj ↦ w.privateLeaf j (ht hj)⟩

theorem Leaves.cap (L : Leaves D F I S l) (hx : Excludes D F γ) (hc : Complete h) :
    Cap h S := by
  refine ⟨L.inside,fun i hi j hj ↦ hc _ (L.inside hi) _ (L.inside hj),?_⟩
  intro i hi j hj k hk hij hik hjk hh
  let W := ({i,j,k} : Finset ι)
  have hs : W ⊆ S := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have N := L.restrict hs
  obtain ⟨x,hx',_⟩ := best_exists h (P := 0) (fun _ _ ↦ le_rfl) L.center
  obtain ⟨w,hw,hsel⟩ := N.joint h hx (tripleFreeThree (fun hm ↦ marked_not_hit h hm hh)) hx'
  obtain ⟨r,_,hr⟩ := hit_single h hh
  let a : W := ⟨i,by simp [W]⟩
  let b : W := ⟨j,by simp [W]⟩
  let e : W := ⟨k,by simp [W]⟩
  have he (z : W) := universalLift (hr _ z.property) (hsel.1.lifts z)
  exact Leaves.exclude h hw (N.traces h hx hx' hsel) (mt (congrArg Subtype.val) hij)
    (mt (congrArg Subtype.val) hik) (mt (congrArg Subtype.val) hjk) r (he a) (he b) (he e)

namespace Cap

theorem forced (A : Cap h S) (hx : Excludes D F γ)
    (ht : T ⊆ S) (hn : T.card = 3) (hs : Single D F I T) : Marked D I T := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hn
  by_contra hno
  exact A.triple _ (ht (by simp)) _ (ht (by simp)) _ (ht (by simp)) hij hik hjk
    ((tripleFreeThree hno).hit h hx (ht.trans A.inside) hs)

theorem offPair (A : Cap h S) (hx : Excludes D F γ) (ht : T ⊆ S)
    (hf : Free D I (centered F r)) (hr : ∀ i ∈ T, Through D F I r i)
    (hl : l ∈ S) (hn : ¬ Through D F I r l)
    (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
    ¬ Single D F I {i,j,l} := by
  intro hs
  have hil : i ≠ l := by rintro rfl;exact hn (hr _ hi)
  have hjl : j ≠ l := by rintro rfl;exact hn (hr _ hj)
  have hm := A.forced hx (insert_subset (ht hi) (insert_subset (ht hj)
    (singleton_subset_iff.mpr hl))) (by simp [hij,hil,hjl]) hs
  exact hn ((spans_single h (no_two h hx) hf (hr _ hi) (hr _ hj)).2.2 _ hm)

theorem spokes (A : Cap h S) (hx : Excludes D F γ) (hc : Complete h)
    (hs : 5 ≤ S.card) (ht : T ⊆ S) (hm : Marked D I T) : ∃ l, Leaves D F I T l := by
  obtain ⟨r,hf,hr⟩ := tripleWitness h hx hc hm
  have hn : ¬ ∀ i ∈ S, Through D F I r i := by
    intro hu
    obtain ⟨V,hv,h5⟩ := Finset.exists_subset_card_eq hs
    obtain ⟨U,hu',h3,hno⟩ := (Obstruction.five h hx A.inside hu).1 V hv h5
    exact hno (A.forced hx (hu'.trans hv) h3 ⟨_,hf,fun i hi ↦ hu _ (hv (hu' hi))⟩)
  push Not at hn
  obtain ⟨l,hl,hn⟩ := hn
  have ho : l ∉ T := fun hi ↦ hn (hr _ hi)
  refine ⟨l,A.inside hl,ht.trans A.inside,ho,fun i hi ↦ ?_⟩
  obtain ⟨s,pr⟩ := pairRow (A.pair _ hl _ (ht hi) (fun e ↦ ho (e.symm ▸ hi)))
  refine ⟨s,pr.free,pr.left,pr.right,fun j hj hji hu ↦ ?_⟩
  exact A.offPair hx ht hf hr hl hn hi hj hji.symm
    ⟨_,pr.free,by simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨pr.right,hu,pr.left⟩⟩

/-- A pair in any unmarked triple has a separating witness that survives
removal of T. Both the maximum-cap and the four-leaf cases use this. -/
theorem survivor (A : Cap h S) (hx : Excludes D F γ) (hc : Complete h)
    (ht : T ⊆ S) (hm : Marked D I T) (hu : U ⊆ S) (h3 : U.card = 3) (hn : ¬ Marked D I U) :
    ∃ i j k, U = {i,j,k} ∧ ∃ s, PairRow D F I i j s ∧ ¬ Through D F I s k ∧
      ¬ ∀ a ∈ T, Through D F I s a := by
  obtain ⟨r,hf,hr⟩ := tripleWitness h hx hc hm
  have he : ¬ ∀ i ∈ U, Through D F I r i := fun e ↦ hn (A.forced hx hu h3 ⟨_,hf,e⟩)
  push Not at he
  obtain ⟨i,hi,hi'⟩ := he
  obtain ⟨j,k,hij,hik,hjk⟩ := others h3 (⟨i,hi⟩ : U)
  have eq : U = {i,j.val,k.val} := (trio h3 hij hik hjk).symm
  obtain ⟨s,pr⟩ := pairRow (A.pair _ (hu hi) _ (hu j.property) (Subtype.val_injective.ne hij))
  refine ⟨i,j.val,k.val,eq,s,pr,fun h' ↦ hn (A.forced hx hu h3 ⟨s,pr.free,?_⟩),fun hs ↦ ?_⟩
  · rw [eq];simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨pr.left,pr.right,h'⟩
  obtain ⟨a,b,_,hab,_,_⟩ := tripleIndices hm.1
  exact A.offPair hx ht hf hr (hu hi) hi' a.property b.property (Subtype.val_injective.ne hab)
    ⟨s,pr.free,by simp only [forall_mem_insert,mem_singleton,forall_eq]
                  exact ⟨hs _ a.property,hs _ b.property,pr.left⟩⟩

end Cap

end GroupOptimization.TrimodularIP.Caps
