import TrimodularIP.Caps.Walk
import TrimodularIP.Caps.TracePath

/-! # Persistence of the traces over all lift selections (Claim 7.E, Step 2) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}


omit [Fintype κ] in
theorem noSplitAt (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hm : Marked D I T) (hf : Free D I (centered F r)) (hr : ∀ i ∈ T, Through D F I r i)
    (hg : Generic D c) (hu : Selected D I (leafIndex T l) u c) :
    NoSplit D F (fun a : T ↦ u (some a)) := by
  have hfam : LiftFamily D I (Subtype.val : T → ι) (fun a ↦ u (some a)) :=
    ⟨fun a ↦ hu.1.inside (some a),Subtype.val_injective,fun a ↦ hu.1.lifts (some a)⟩
  obtain ⟨a,b,_,hab,_,_⟩ := tripleIndices hm.1
  refine gap_selection (p := (Subtype.val : T → ι)) h (no_two h hx)
    (by rw [site_image];exact hm) hab
    (certified_single hf (hr _ a.property) (hr _ b.property)) hg
    ⟨hfam,hu.2.1,fun t ↦ hu.2.2 (some t)⟩ ⟨hfam,hf,fun t ↦ ?_⟩
  have hu' := hr _ t.property
  rw [universalLift hu' (hfam.lifts t)]
  exact ((universal_iff h (hfam.inside t) hf).mp hu').1

structure Retained (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I T : Finset ι) (l : ι) (u v : Option T → Fin n → ℝ) : Prop where
  allHits : ∀ s, (∀ a : T, centered F s (u (some a)) = 2/3) →
    ∀ a : T, centered F s (v (some a)) = 2/3
  misses : ∀ (a : T) s, Spoke D F I T l a.val s →
    (∀ b : T, b ≠ a → centered F s (u (some b)) = -1/3) →
    ∀ b : T, b ≠ a → centered F s (v (some b)) = -1/3

omit [Fintype κ] in
theorem Retained.privateAt (R : Retained D F I T l u v) (U : PrivateAt D F I T l u)
    (hv : LiftFamily D I (leafIndex T l) v) : PrivateAt D F I T l v := by
  refine ⟨hv,fun a ↦ ?_⟩
  obtain ⟨s,hs,he⟩ := U.spoke a
  exact ⟨s,hs,R.misses _ _ hs he⟩

omit [Fintype ι] in
theorem twoFixed (ht : T.card = 3) (t : Option T) :
    ∃ a b : T, a ≠ b ∧ some a ≠ t ∧ some b ≠ t := by
  cases t with
  | none =>
    obtain ⟨a,b,_,hab,_,_⟩ := tripleIndices ht
    exact ⟨_,_,hab,by simp,by simp⟩
  | some e =>
    obtain ⟨a,b,hea,heb,hab⟩ := others ht e
    exact ⟨_,_,hab,(Option.some_injective _).ne hea.symm,(Option.some_injective _).ne heb.symm⟩

omit [Fintype κ] in
theorem Retained.step (R : Retained D F I T l u v) {w : Option T → Fin n → ℝ}
    (h : LocalData D F γ I) (ht : T.card = 3)
    (hw : LiftFamily D I (leafIndex T l) w) (hn : NoSplit D F (fun a : T ↦ w (some a)))
    (t : Option T) (he : ∀ s, s ≠ t → w s = v s) : Retained D F I T l u w := by
  constructor
  · intro s hs
    obtain ⟨a,b,hab,ha,hb⟩ := twoFixed ht t
    exact hn.hit s a b hab (by rw [he _ ha];exact R.allHits s hs a)
      (by rw [he _ hb];exact R.allHits s hs b)
  intro a s hs hm b hba
  have miss := R.misses _ _ hs hm
  by_cases hb : some b = t
  · subst t
    obtain ⟨e,hae,hbe⟩ := remaining ht hba.symm
    apply (lift_value h (hw.lifts (some b)) s).resolve_left
    intro he'
    have hh := hn.hit s a b hba.symm (universalLift hs.leaf (hw.lifts (some a))) he' e
    rw [he _ ((Option.some_injective _).ne hbe.symm),miss e hae.symm] at hh
    norm_num at hh
  rw [he _ hb]
  exact miss b hba

theorem PrivateAt.retained (U : PrivateAt D F I T l u) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hm : Marked D I T)
    (hf : Free D I (centered F r)) (hr : ∀ i ∈ T, Through D F I r i)
    (hg : Generic D c) (hu : Selected D I (leafIndex T l) u c)
    {f : Form n} (hg' : Generic D f) (hv : Selected D I (leafIndex T l) v f) :
    Retained D F I T l u v := by
  refine tracePath h hg hu (Retained D F I T l u) ⟨fun _ e ↦ e,fun _ _ _ e ↦ e⟩ ?_ ?_ hg' hv
  · intro w g hgen hw R
    have V := R.privateAt U hw.1
    obtain ⟨_,hd,_⟩ := V.line h hx hm.1 hgen hw hr
    exact V.separates h hm.1 hd
  intro w z g hgen hz R
  exact R.step h hm.1 hz.1 (noSplitAt h hx hm hf hr hgen hz)

end GroupOptimization.TrimodularIP.Caps
