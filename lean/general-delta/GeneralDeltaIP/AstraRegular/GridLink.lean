import GeneralDeltaIP.AstraRegular.GridFew
import GeneralDeltaIP.Saturation.Extension
import GeneralDeltaIP.TangleClosure.Cut

/-! # Ranks and linkability over an arbitrary field -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

abbrev Space (𝕜 E : Type) [Field 𝕜] := Submodule 𝕜 (E → 𝕜)

abbrev Bits (𝕜 E : Type) := E → 𝕜

variable {𝕜 : Type} [Field 𝕜]

def center {E : Type} (U : Space 𝕜 E) (I : Set E) := U ⊓ LinearMap.ker (restrictCoords 𝕜 I)

section

variable {ι : Type}

/-- Rank of a set of columns in the given labelled space. -/
def rk (B : Submodule 𝕜 (ι → 𝕜)) (S : Set ι) :=
  finrank 𝕜 (project B S)

/-- Keep Q on a shore X. The other shore remains untouched.
The pins H may be any subset of the discarded labels. -/
def Holds (B : Submodule 𝕜 (ι → 𝕜)) (X Q H : Set ι) (k : ℕ) : Prop :=
  k + rk B H + rk B ((Q ∪ Xᶜ) ∪ H) ≤ rk B (Q ∪ H) + rk B (Xᶜ ∪ H)

def Link (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule 𝕜 (ι → 𝕜)) (X Q : Set ι) (k : ℕ),
    Q ⊆ X → (∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) →
      ∃ H ⊆ X \ Q, Holds B X Q H k

end

section

namespace Linking

variable {ι : Type} [Fintype ι] (B : Submodule 𝕜 (ι → 𝕜))

theorem mono {S T : Set ι} (h : S ⊆ T) : rk B S ≤ rk B T := by
  have ker : LinearMap.ker (restrictCoords 𝕜 T) ≤
      LinearMap.ker (restrictCoords 𝕜 S) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx) ⟨i,h i.property⟩)
  have := Submodule.finrank_mono (inf_le_inf_left B ker)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords 𝕜 S)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords 𝕜 T)
  unfold rk project
  omega

/-- Q and Z are the terminals, M the remaining free labels, and H the
labels already contracted. -/
def Bound (Q Z M H : Set ι) (k : ℕ) : Prop :=
  ∀ A C : Set ι, Q ⊆ A → Z ⊆ C → H ⊆ A → H ⊆ C → M ⊆ A ∪ C →
    k + rk B H + rk B (Q ∪ Z ∪ (M ∪ H)) ≤ rk B A + rk B C

variable {B} {Q Z M H : Set ι} {k : ℕ}

theorem Bound.step {e : ι} (h : Bound B Q Z (insert e M) H k) :
    Bound B Q Z M H k ∨ Bound B Q Z M (insert e H) k := by
  by_contra fail
  unfold Bound at fail
  push Not at fail
  obtain ⟨⟨A,C,qa,zc,ha,hc,ac,del⟩,⟨D,F,qd,zf,hd,hf,df,con⟩⟩ := fail
  have cover : insert e M ⊆ (A ∩ D) ∪ (C ∪ F) := by
    rintro x (rfl | hx)
    · exact .inr (.inr (hf (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · rcases df hx with d | f
      · exact .inl ⟨a,d⟩
      · exact .inr (.inr f)
    exact .inr (.inl c)
  have other : insert e M ⊆ (A ∪ D) ∪ (C ∩ F) := by
    rintro x (rfl | hx)
    · exact .inl (.inr (hd (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · exact .inl (.inl a)
    rcases df hx with d | f
    · exact .inl (.inr d)
    exact .inr ⟨c,f⟩
  have a := h _ _ (Set.subset_inter qa qd) (zc.trans Set.subset_union_left)
    (Set.subset_inter ha ((Set.subset_insert _ _).trans hd)) (hc.trans Set.subset_union_left) cover
  have b := h _ _ (qa.trans Set.subset_union_left) (Set.subset_inter zc zf)
    (ha.trans Set.subset_union_left) (Set.subset_inter hc ((Set.subset_insert _ _).trans hf)) other
  have eq : M ∪ insert e H = insert e M ∪ H := by ext; simp; tauto
  rw [eq] at con
  have total := mono B (show Q ∪ Z ∪ (M ∪ H) ⊆ Q ∪ Z ∪ (insert e M ∪ H) from
    Set.union_subset_union_right _ (Set.union_subset_union_left _ (Set.subset_insert e M)))
  have pin : rk B (insert e H) ≤ rk B H + 1 := Saturation.finrank_project_insert_le B H e
  have left : rk B (A ∪ D) + rk B (A ∩ D) ≤ rk B A + rk B D :=
    finrank_project_submodular B A D
  have right : rk B (C ∪ F) + rk B (C ∩ F) ≤ rk B C + rk B F :=
    finrank_project_submodular B C F
  omega

end Linking

end

section

namespace Linking

variable {ι : Type} [Fintype ι] {B : Submodule 𝕜 (ι → 𝕜)}
  {Q Z X M H : Set ι} {k : ℕ}

theorem start (sub : Q ⊆ X) (order : ∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) :
    Bound B Q Xᶜ (X \ Q) ∅ k := by
  intro A C qa zc _ _ cover
  have left := order (X ∩ A) (Set.subset_inter sub qa) Set.inter_subset_left
  have right : (X ∩ A)ᶜ ⊆ C := by
    intro i hi
    by_cases hx : i ∈ X
    · have na : i ∉ A := fun h ↦ hi ⟨hx,h⟩
      exact (cover ⟨hx,fun h ↦ na (qa h)⟩).resolve_left na
    exact zc hx
  have empty : rk B ∅ = 0 := by
    have bot : project B ∅ = ⊥ := by
      refine eq_bot_iff.mpr (fun x _ ↦ ?_)
      rw [Submodule.mem_bot]
      exact funext fun i ↦ i.property.elim
    rw [rk,bot,finrank_bot]
  rw [empty,add_zero]
  refine (Nat.add_le_add left (finrank_project_le B _)).trans ?_
  rw [cutOrder_add_finrank]
  exact Nat.add_le_add (mono B Set.inter_subset_right) (mono B right)

theorem Bound.finish (h : Bound B Q Z M H k) :
    ∃ P ⊆ M ∪ H, Bound B Q Z ∅ P k := by
  induction M, Set.toFinite M using Set.Finite.induction_on generalizing H with
  | empty => exact ⟨H,Set.subset_union_right,h⟩
  | @insert e M _ _ ih =>
    rcases h.step with del | con
    · obtain ⟨P,hp,ok⟩ := ih del
      exact ⟨P,hp.trans (Set.union_subset_union_left _ (Set.subset_insert e M)),ok⟩
    obtain ⟨P,hp,ok⟩ := ih con
    rw [show M ∪ insert e H = insert e M ∪ H by ext; simp; tauto] at hp
    exact ⟨P,hp,ok⟩

end Linking

theorem link : Link 𝕜 := by
  intro ι _ B X Q k sub order
  obtain ⟨H,hH,ok⟩ := (Linking.start sub order).finish
  rw [Set.union_empty] at hH
  refine ⟨H,hH,?_⟩
  have res := ok (Q ∪ H) (Xᶜ ∪ H) Set.subset_union_left Set.subset_union_left
    Set.subset_union_right Set.subset_union_right (Set.empty_subset _)
  rwa [Set.empty_union] at res

end

section

namespace Outside

variable {ι : Type} (B : Submodule 𝕜 (ι → 𝕜))

theorem nested (D S : Set ι) :
    rk (project B D) (Subtype.val ⁻¹' S) = rk B (D ∩ S) := by
  let f : ↥((Subtype.val : D → ι) ⁻¹' S) ≃ ↥(D ∩ S) :=
    { toFun := fun i ↦ ⟨i.val.val,i.val.property,i.property⟩
      invFun := fun i ↦ ⟨⟨i.val,i.property.1⟩,i.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [rk,rk,← finrank_copies_equiv f (project B (D ∩ S)),project,project,
    Replication.copies,project,← Submodule.map_comp,← Submodule.map_comp]
  rfl

variable [Fintype ι]

theorem pin_rank (H S : Set ι) : rk (center B H) S + rk B H = rk B (S ∪ H) := by
  have kernel : center B H ⊓ LinearMap.ker (restrictCoords 𝕜 S) =
      center B (S ∪ H) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hh⟩,hs⟩
      refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      funext i
      rcases i.property with hi | hi
      · exact congrFun (LinearMap.mem_ker.mp hs) ⟨i,hi⟩
      exact congrFun (LinearMap.mem_ker.mp hh) ⟨i,hi⟩
    rintro ⟨hx,hz⟩
    have zero := LinearMap.mem_ker.mp hz
    exact ⟨⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inr i.property⟩)⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inl i.property⟩)⟩
  have rank (D : Set ι) : rk B D + finrank 𝕜 (center B D) = finrank 𝕜 B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords 𝕜 D)
  have h := finrank_map_add_finrank_inf_ker (center B H) (restrictCoords 𝕜 S)
  rw [kernel] at h
  change rk (center B H) S + _ = _ at h
  have := rank H
  have := rank (S ∪ H)
  omega

end Outside

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
