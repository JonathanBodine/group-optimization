import GeneralDeltaIP.AstraWalks.OpenSelection
import GeneralDeltaIP.AstraWalks.Complete
import GeneralDeltaIP.AstraWalks.Alternation

/-! # Pair parity forces the missing terminal, completing the matching correspondence -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {e : Transition f p} {S : Finset (Link f p)} {F : Finset P}
  {A : Finset (I ⊕ P)} {u : I ⊕ P}

private theorem even_on_pairs {E U : Type} {l r : E → U} {A : Finset U} {S : Finset E}
    (d : ∀ e, l e ≠ r e) (h : Perfect l r A S) (w : U → ℕ)
    (eq : ∀ e ∈ S, w (l e) = w (r e)) : Even (∑ x ∈ A, w x) := by
  rw [← h.1,sum_biUnion (fun _ a _ b n ↦ h.2 _ a _ b n)]
  refine ⟨∑ e ∈ S, w (r e),?_⟩
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e m ↦ by
    rw [nodes,sum_insert (mt mem_singleton.mp (d e)),sum_singleton,eq e m]

variable [Fintype I] [Fintype P]

theorem must_reach (ne : i ≠ j) (m : S ∈ links f p {i,j}) : seen S i (leaf j) := by
  let w (x : Node I P) := if marked S i x.1 then 1 else (0:ℕ)
  have total : Even (∑ x : Node I P, w x) := by
    rw [Fintype.sum_prod_type]
    refine ⟨∑ u : I ⊕ P, w (u,true),?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ ↦ by rw [Fintype.sum_bool]
  have k := even_on_pairs different (matched m) w
    (fun e a ↦ by simp only [w,same (i := i) m e a])
  have u : marked S i (leaf (I := I) i).1 := ⟨source i,rfl,.refl⟩
  have t : marked S i (leaf (I := I) j).1 := by
    by_contra no
    have all := sum_sdiff (s₁ := ({i,j} : Finset P).image (leaf (I := I)))
      (s₂ := univ) (subset_univ _) (f := w)
    have sub : ∑ x ∈ ({i,j} : Finset P).image (leaf (I := I)), w x = 1 := by
      rw [image_insert,image_singleton,sum_insert (mt mem_singleton.mp (leaf_inj.ne ne)),sum_singleton]
      simp [w,u,no]
    rw [sub] at all
    obtain ⟨a,d⟩ := total
    obtain ⟨b,e⟩ := k
    rw [d,e] at all
    omega
  exact (choice t).resolve_right (fun h ↦ ne (source_only (j := j) h))

theorem port_of_pair (ne : i ≠ j) (m : S ∈ links f p {i,j}) :
    ∃ L, portWalk f p i j L := by
  have u : ReflTransGen (steps f p).Adj (source i) (leaf j) :=
    ReflTransGen.mono (show chosen S ≤ (steps f p).Adj from
      fun _ _ h ↦ chosen_step h) _ _ (must_reach ne m)
  obtain ⟨L,n,c,a,b⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen u
  exact ⟨L,(List.head?_eq_some_head n).trans (congrArg some a),
    (List.getLast?_eq_some_getLast n).trans (congrArg some b),c⟩

theorem pairLaw : PairLaw := by
  intro V I P G _ _ _ f p γ zero F
  refine ⟨?_,fun _ m ↦ sum_label zero m,?_⟩
  · ext A
    constructor
    · intro m
      obtain ⟨S,h,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨mem_univ _,balance h,leaves h⟩
    intro m
    obtain ⟨_,h,l⟩ := mem_filter.mp m
    rw [← l]
    exact mem_image.mpr (realize h)
  rintro i j ne rfl ⟨S,m⟩
  exact port_of_pair ne m

theorem matchings : Matchings := ⟨pairLaw,pfSum,complementary⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
