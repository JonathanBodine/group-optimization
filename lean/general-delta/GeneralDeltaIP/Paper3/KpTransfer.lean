import GeneralDeltaIP.Paper3.KpCore
import GeneralDeltaIP.CliqueFolded.Results

/-! # Connectivity after folding the unused stars -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed

variable {T K : E → Set M} {R : Set M} {A : Set (M ⊕ E)}

def body (T : E → Set M) (R : Set M) : Set (M ⊕ E) :=
  {v | Sum.elim (· ∈ R) (fun i ↦ (T i).Nontrivial) v}

section
omit [Fintype V] [Fintype C] [Fintype M] [Fintype E]

theorem lift_path {G : Net V} {H : Net C}
    {x y : V} {S : Set V} {D : Set C} (f : V → C)
    (edge : ∀ ⦃x y a⦄, G.adj x y a → H.adj (f x) (f y) a)
    (inside : ∀ x ∈ S, f x ∈ D) (h : Signed.Joined G S x y) :
    Signed.Joined H D (f x) (f y) := by
  have a := inside x h.left
  have trip := h.reaches
  clear h
  induction trip with
  | refl => exact Signed.Joined.refl a
  | tail _ step ih =>
    obtain ⟨⟨_,adj⟩,mem⟩ := step
    exact ih.extend (edge adj) (inside _ mem)

theorem remove_small {G : Net V} {S A : Set V} (h : Robust G S)
    (small : A.Subsingleton) : Signed.Connected G (S \ A) := by
  rcases A.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simpa using h.linked
  rw [small.eq_singleton_of_mem hv]
  exact h.remove v

theorem hub_reach (sub : ∀ i, T i ⊆ R) (small : A.Subsingleton)
    (x : M ⊕ E) (hx : x ∈ body T R \ A) :
    ∃ u ∈ R, Sum.inl u ∉ A ∧ Signed.Joined (stars T) (body T R \ A) x (.inl u) := by
  cases x with
  | inl u => exact ⟨u,hx.1,hx.2,Signed.Joined.refl hx⟩
  | inr i =>
    obtain ⟨u,hu,v,hv,ne⟩ := (show (T i).Nontrivial from hx.1)
    have use (w) (hw : w ∈ T i) (out : Sum.inl w ∉ A) :=
      Signed.Joined.single (G := stars T) (b := 0) (x := Sum.inr i) (y := Sum.inl w)
        ⟨hw,trivial⟩ hx (show Sum.inl w ∈ body T R \ A from ⟨sub _ hw,out⟩)
    by_cases miss : Sum.inl u ∈ A
    · have off : Sum.inl v ∉ A := fun h ↦ ne (Sum.inl.inj (small miss h))
      exact ⟨v,sub _ hv,off,use _ hv off⟩
    exact ⟨u,sub _ hu,miss,use _ hu miss⟩

theorem robust_image (B : Set (M ⊕ E)) (rob : Robust (stars T) B)
    (rep : Represents (inners T (publicPart B)) K)
    (sub : ∀ i, K i ⊆ publicPart B) : Robust (stars K) (body K (publicPart B)) := by
  let R := publicPart B
  obtain ⟨φ,inj,includeT⟩ := rep
  let F : M ⊕ E → M ⊕ E := Sum.map id φ
  have edge : ∀ ⦃x y a⦄, (stars (inners T R)).adj x y a → (stars K).adj (F x) (F y) a := by
    rintro (x|i) (y|j) a h
    · exact False.elim h
    · exact ⟨includeT j ⟨x,h.1⟩ h.1,trivial⟩
    · exact ⟨includeT i ⟨y,h.1⟩ h.1,trivial⟩
    exact False.elim h
  have one : Set.InjOn F (trimPart T B) := by
    rintro (x|i) h (y|j) k eq
    · exact congrArg Sum.inl (Sum.inl.inj eq)
    · exact False.elim (Sum.inl_ne_inr eq)
    · exact False.elim (Sum.inr_ne_inl eq)
    exact congrArg Sum.inr (inj h.2 k.2 (Sum.inr.inj eq))
  have inside (v) (hv : v ∈ trimPart T B) : F v ∈ body K R := by
    cases v with
    | inl x => exact hv.1
    | inr i =>
      have live : (inners T R i).Nonempty := hv.2
      have many : (inners T R i).Nontrivial := by
        have many := Interior.many live
        rw [inners,ite_eq_left many]
        exact many
      exact many.mono (includeT i live)
  have conn (A : Set (M ⊕ E)) (small : A.Subsingleton) :
      Signed.Connected (stars K) (body K R \ A) := by
    let D := trimPart T B ∩ F ⁻¹' A
    have thin : D.Subsingleton := fun _ hx _ hy ↦ one hx.1 hy.1 (small hx.2 hy.2)
    have pass (u) (hu : u ∈ R) (off : Sum.inl u ∉ A) : Sum.inl u ∈ B \ D :=
      ⟨hu,fun bad ↦ off bad.2⟩
    intro x hx y hy
    obtain ⟨u,hu,ou,first⟩ := hub_reach sub small _ hx
    obtain ⟨v,hv,ov,last⟩ := hub_reach sub small _ hy
    apply first.trans
    refine Signed.Joined.trans ?_ last.symm
    obtain ⟨b,S,hs,path⟩ := remove_small rob thin _ (pass u hu ou) _ (pass v hv ov)
    have sep : S ⊆ trimPart T B := by
      rintro (w|i) h
      · exact ⟨(hs h).1,trivial⟩
      exact ⟨(hs h).1,Interior.internal path (hs.trans Set.sdiff_subset) h
        Sum.inr_ne_inl Sum.inr_ne_inl⟩
    have path' : Signed.Path (stars (inners T R)) (.inl u) (.inl v) b S :=
      path.transfer (fun _ h _ h' _ adj ↦ Interior.edge (sep h) (sep h') adj)
    exact lift_path (S := S) (D := body K R \ A) F edge (fun _ h ↦ ⟨inside _ (sep h),fun ha ↦ (hs h).2 ⟨sep h,ha⟩⟩)
      (show Signed.Joined (stars (inners T R)) S (.inl u) (.inl v) from ⟨b,S,Set.Subset.rfl,path'⟩)
  exact ⟨by simpa using conn ∅ Set.subsingleton_empty,fun v ↦ conn {v} Set.subsingleton_singleton⟩

end

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
