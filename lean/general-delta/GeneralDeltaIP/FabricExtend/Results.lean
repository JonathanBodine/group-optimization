import GeneralDeltaChallenges.FabricRegular
import GeneralDeltaIP.FabricBasic.Results
import GeneralDeltaIP.PortJoin.Results
import GeneralDeltaIP.Glue.Results
import GeneralDeltaIP.Sum.Regular

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k} {J : Finset (Fin k)}

private theorem pairedCopies (tri : Triangle) (v : S.Valid) (j : Fin k)
    (reg : Regular (lanes S false J)) :
    ∃ W : Submodule Bin (Site S ⊕ Site S → Bin), Regular W ∧
      ∀ x, x ∈ W ↔ x ∈ directSum (lanes S false J) (lanes S false J) ∧
        endWord S (S.tree.parent j) j (x ∘ Sum.inl) =
          endWord S (S.tree.child j) j (x ∘ Sum.inr) := by
  have ev (u : Fin b) (f : Fin 3 → Fin (S.cols u)) (e : S.slot u j = .triple f)
      (x : Words S) (hx : x ∈ lanes S false J) :
      PortChart.even (x ∘ (fun i ↦ (⟨u,f i⟩ : Site S))) :=
    tri v u j f e _ ((mem_lanes.mp hx).1 u)
  have ar := v.paired j
  cases hp : S.slot (S.tree.parent j) j <;>
    cases hc : S.slot (S.tree.child j) j <;>
    simp [hp,hc,Signed.arity] at ar
  · refine ⟨_,reg.directSum reg,fun x ↦ ?_⟩
    simp only [endWord,LinearMap.comp_apply,hp,hc]
    exact (and_iff_left rfl).symm
  · rename_i i l
    refine ⟨_,reg.matching_edge reg ⟨S.tree.parent j,i⟩ ⟨S.tree.child j,l⟩,fun x ↦ ?_⟩
    rw [mem_matching]
    simp only [endWord,LinearMap.comp_apply,hp,hc]
    refine and_congr_right fun _ ↦ ⟨fun he ↦ ?_,fun he _ ↦ congrFun he 0⟩
    funext r
    fin_cases r
    · exact he ()
    · rfl
    · rfl
  rename_i f g
  refine ⟨_,PortChart.join _ _ _ _ reg reg (ev _ f hp) (ev _ g hc),fun x ↦ ?_⟩
  rw [mem_matching]
  simp only [endWord,LinearMap.comp_apply,hp,hc]
  exact and_congr_right fun _ ↦ funext_iff.symm

theorem extendOf (tri : Triangle) : Extend := by
  intro n b k S J j valid fresh reg
  obtain ⟨W,regW,spec⟩ := pairedCopies tri valid j reg
  let f (s : Site S) : Site S ⊕ Site S :=
    if s.1 ∈ S.tree.branch j then .inr s else .inl s
  have node (x : Site S ⊕ Site S → Bin) (u : Fin b) :
      atNode S u (read Bin f x) =
        atNode S u (if u ∈ S.tree.branch j then x ∘ Sum.inr else x ∘ Sum.inl) := by
    funext i
    by_cases e : u ∈ S.tree.branch j <;> simp [atNode,f,e]
  have eq : copies W f = lanes S false (insert j J) := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨pair,edge⟩ := (spec x).mp hx
      obtain ⟨left,right⟩ := mem_directSum.mp pair
      rw [mem_lanes] at left right ⊢
      constructor
      · intro u
        rw [node]
        split
        · exact right.1 u
        exact left.1 u
      intro l hl
      simp only [endWord,LinearMap.comp_apply,node]
      rcases mem_insert.mp hl with rfl|hl
      · rw [ite_eq_right (S.tree.outside _),ite_eq_left (S.tree.inside _)]
        exact edge
      have ne : j ≠ l := fun e ↦ fresh (e.symm ▸ hl)
      simp only [S.tree.cut j l ne]
      split
      · exact right.2 l hl
      exact left.2 l hl
    intro y hy
    obtain ⟨bags,ties⟩ := mem_lanes.mp hy
    have old : y ∈ lanes S false J :=
      mem_lanes.mpr ⟨bags,fun l hl ↦ ties l (mem_insert_of_mem hl)⟩
    refine ⟨Sum.elim y y,(spec _).mpr ⟨mem_directSum.mpr ⟨old,old⟩,
      ties j (mem_insert_self _ _)⟩,?_⟩
    funext s
    rw [read_apply]
    unfold f
    split <;> rfl
  exact eq ▸ Replication.regular f regW

end GroupOptimization.GeneralDeltaIP.Fabric
