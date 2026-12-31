import GeneralDeltaChallenges.CliqueLayout
import GeneralDeltaIP.CliqueDropCenters.Results
import GeneralDeltaIP.SignedColor.Results

/-! # Incidence graphs on the outside of a cut -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Placing

open Signed Routing
open scoped Classical

variable {M E J K : Type} {T : E → Set M} {A B : Set (M ⊕ E)} {R : Set M}
    {q : K → E} {L : J → Set (M ⊕ E)}

def interior (T : E → Set M) (A : Set (M ⊕ E)) :=
  {i | Sum.inr i ∈ A ∨ ¬ (T i).Nonempty}

theorem adjacent (T : E → Set M) (i : E) :
    near (stars T) (.inr i) ⊆ Sum.inl '' T i := by
  rintro (v|j) ⟨_,adj⟩
  · exact ⟨v,adj.1,rfl⟩
  exact False.elim adj

theorem regular [Fintype M] [Fintype E] (small : ∀ i, (T i).ncard ≤ 3)
    (sub : ∀ i, T i ⊆ R) : Ordinary (stars T) (Sum.inl '' R) := by
  rintro (u|i) out
  · have empty : near (stars T) (.inl u) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro (v|j) ⟨_,adj⟩
      · exact False.elim adj
      exact out ⟨u,sub j adj.1,rfl⟩
    simp [empty]
  exact ⟨(Set.ncard_le_ncard (adjacent T i)).trans (le_trans Set.ncard_image_le (small i)),
    (adjacent T i).trans (Set.image_mono (sub i))⟩

theorem inside (cut : Cut (stars T) A B) (sep : A ∩ B ⊆ Sum.inl '' R) :
    ∀ i ∈ interior T A, T i ⊆ Sum.inl ⁻¹' A := by
  rintro i (here|empty) u hu
  · have off : Sum.inr i ∉ B := by
      intro hit
      obtain ⟨_,_,bad⟩ := sep ⟨here,hit⟩
      contradiction
    exact cut.edge (b := 0) (x := Sum.inr i) (y := Sum.inl u) ⟨hu,trivial⟩ here off
  exact (empty ⟨u,hu⟩).elim

theorem border (cut : Cut (stars T) A B) (i : E) (out : i ∉ interior T A)
    (v : M) (hv : v ∈ T i) (mem : Sum.inl v ∈ A) : Sum.inl v ∈ A ∩ B := by
  refine ⟨mem,?_⟩
  by_contra off
  exact out (.inl (cut.edge (b := 0) (x := Sum.inl v) (y := Sum.inr i) ⟨hv,trivial⟩ mem off))

theorem transfer (cut : Cut (stars T) A B) (sep : A ∩ B ⊆ Sum.inl '' R)
    (full : Full (outside (stars T) A) L)
    (avoid : ∀ i, Disjoint (L i) (Set.range fun k ↦ Sum.inr (q k))) :
    Full (stars (upper T (interior T A) q)) L := by
  have arm (i v u) (mem : Sum.inr i ∈ L u) (hit : v ∈ T i)
      (out : ¬ (Sum.inr i ∈ A ∧ Sum.inl v ∈ A)) :
      v ∈ upper T (interior T A) q i := by
    have off : i ∉ interior T A ∪ Set.range q := by
      rintro (h|⟨k,rfl⟩)
      · exact out ⟨h.resolve_right (fun n ↦ n ⟨v,hit⟩),inside cut sep i h hit⟩
      exact Set.disjoint_left.mp (avoid u) mem ⟨k,rfl⟩
    rwa [upper,ite_eq_right off]
  have edge : ∀ i j, ∀ x ∈ L i, ∀ y ∈ L j, ∀ a, (outside (stars T) A).adj x y a →
      (stars (upper T (interior T A) q)).adj x y a := by
    rintro i j (u|s) hx (v|t) hy a ⟨adj,out⟩
    · exact False.elim adj
    · exact ⟨arm t u j hy adj.1 (fun h ↦ out h.symm),trivial⟩
    · exact ⟨arm s v i hx adj.1 out,trivial⟩
    exact False.elim adj
  refine ⟨full.1,full.2.1,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨b,S,sub,path⟩ := full.2.2.1 i x hx y hy
    exact ⟨b,S,sub,path.transfer (fun u hu v hv ↦ edge i i u (sub hu) v (sub hv))⟩
  intro i j ne
  obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
  exact ⟨a,x,hx,y,hy,edge i j x hx y hy a adj⟩

theorem incident (full : Full (stars (upper T (interior T A) q)) L)
    (i j : J) (ne : i ≠ j) (v : M) (mem : Sum.inl v ∈ L i) :
    ∃ c ∉ interior T A, v ∈ T c := by
  obtain ⟨a,x,hx,y,_,adj⟩ := full.2.2.2 i j ne
  have hit : ∃ z b, (stars (upper T (interior T A) q)).adj (.inl v) z b := by
    obtain ⟨_,_,_,path⟩ := full.2.2.1 i _ mem x hx
    unfold Signed.Path at path
    generalize (0 : ℕ) = d at path
    cases path with
    | nil => exact ⟨y,a,adj⟩
    | step edge => exact ⟨_,_,edge⟩
  obtain ⟨u|c,_,edge⟩ := hit
  · exact False.elim edge
  have hv : v ∈ upper T (interior T A) q c := edge.1
  unfold upper at hv
  split at hv
  · contradiction
  next h => exact ⟨c,fun hi ↦ h (.inl hi),hv⟩

end GroupOptimization.GeneralDeltaIP.Clique.Placing
