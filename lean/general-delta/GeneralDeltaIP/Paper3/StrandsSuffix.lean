import GeneralDeltaIP.Paper3.StrandsCircuit

/-!
# Finding a large low-connectivity suffix in an arbitrary restriction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


open Finset

namespace Sparse

variable {E : Type} [Fintype E]

/-- Cover the labels by the rank-one flats and one additional flat for loops. -/
theorem group (V : Rank E) (D : Set E) (a : ℕ)
    (many : (pts V D + 1) * a < D.ncard) :
    ∃ S ⊆ D, a < S.ncard ∧ rk V S ≤ 1 := by
  let G := insert (hull V ∅) (Points V D)
  let part := fun P : Set E ↦ (D ∩ P).toFinset
  have cover : D.toFinset ⊆ G.toFinset.biUnion part := by
    intro i hi
    have id := Set.mem_toFinset.mp hi
    by_cases loop : i ∈ hull V ∅
    · exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert _ _),
        Set.mem_toFinset.mpr ⟨id,loop⟩⟩
    exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert_of_mem _
      (singleton_point (sub_hull V D id) loop)),Set.mem_toFinset.mpr ⟨id,sub_hull V {i} rfl⟩⟩
  by_contra! small
  have limit (P : Set E) (hp : P ∈ G.toFinset) : (part P).card ≤ a := by
    have low : rk V P ≤ 1 := by
      rcases Set.mem_toFinset.mp hp with rfl | point
      · rw [rank_hull,rank_empty]
        omega
      exact point.2.1.le
    change (D ∩ P).toFinset.card ≤ a
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact le_of_not_gt (fun gt ↦ (small _ Set.inter_subset_left gt).not_ge
      ((Rank.mono V Set.inter_subset_right).trans low))
  have bound := (card_le_card cover).trans (card_biUnion_le_card_mul G.toFinset part a limit)
  simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  have size : G.ncard ≤ pts V D + 1 := Set.ncard_insert_le _ _
  exact many.not_ge (bound.trans (Nat.mul_le_mul_right _ size))

theorem enough {a α p r u d : ℕ} (big : 4 * (a+1) ≤ u) (small : 4 * α * (a+1) * r ≤ u)
    (bound : p ≤ α * r) (count : u ≤ d + 2) :
    (p+1)*a < d := by
  have scaled : 4 * (α*r*(a+1)) ≤ u := by
    rw [show 4 * (α*r*(a+1)) = 4 * α * (a+1) * r by ring]
    exact small
  have le := Nat.mul_le_mul_right (a+1) bound
  rw [Nat.mul_succ p] at le
  rw [Nat.add_mul,one_mul]
  omega

end Sparse

def SparseSuffix (n q a : ℕ) :=
  ∃ k : ℕ, 2 ≤ k ∧
    ∀ {E : Type} [Fintype E] (U : Rank E) (G A : Set E), Avoids n q U.rk → A ⊆ G →
      4 * (a+1) ≤ nullity U G → nullity U A ≤ 2 →
      k * overlap U A (G \ A) ≤ nullity U G →
      ∃ B ⊆ G, Disjoint A B ∧ a ≤ nullity U B ∧ overlap U A B ≤ 1

theorem sparseSuffix {n q : ℕ} (a : ℕ) (hn : 1 ≤ n) : SparseSuffix n q a := by
  obtain ⟨α,pos,linear⟩ := density (q := q) n hn
  refine ⟨4*α*(a+1),?_,?_⟩
  · have := Nat.mul_le_mul_left (4*α) (show 1 ≤ a+1 by omega)
    omega
  intro E _ U G A excluded inc big few small
  obtain ⟨J,sub,full,ind⟩ := U.basis A (G \ A)
  have off : Disjoint A J := Set.disjoint_left.mpr fun _ h hj ↦ (sub hj).2 h
  have union : A ∪ J ⊆ G := Set.union_subset inc (sub.trans Set.sdiff_subset)
  rw [Set.union_sdiff_cancel inc] at full
  have jr : rk U J = J.ncard := by
    have := U.card J
    have := U.add A J
    omega
  let D := G \ (A ∪ J)
  have count : nullity U G ≤ D.ncard + 2 := by
    have c := Set.ncard_sdiff_add_ncard_of_subset union
    rw [Set.ncard_union_eq off] at c
    unfold nullity at few ⊢
    unfold D
    omega
  have rank : rk (center U J) D ≤ overlap U A (G \ A) := by
    have ds : D ⊆ G \ A := fun _ hi ↦ ⟨hi.1,fun ha ↦ hi.2 (Or.inl ha)⟩
    have := (center U J).mono ds
    have eq := pin_rank U J (G \ A)
    rw [Set.union_eq_self_of_subset_right sub] at eq
    rw [overlap,Set.union_sdiff_cancel inc]
    omega
  have bound := (linear (center U J) (excluded.pin J) D).trans (Nat.mul_le_mul_left α rank)
  obtain ⟨S,inside,many,low⟩ := Sparse.group _ _ _ (Sparse.enough big small bound count)
  have dis : Disjoint (A ∪ J) S := Set.disjoint_left.mpr (fun _ h hs ↦ (inside hs).2 h)
  obtain ⟨asub,jsub⟩ := Set.disjoint_union_left.mp dis
  refine ⟨J ∪ S,Set.union_subset (sub.trans Set.sdiff_subset) (inside.trans Set.sdiff_subset),
    Set.disjoint_union_right.mpr ⟨off,asub⟩,?_⟩
  have pin := pin_rank U J S
  rw [Set.union_comm] at pin
  have lo := U.mono (show A ∪ J ⊆ A ∪ J ∪ S from Set.subset_union_left)
  rw [nullity,Set.ncard_union_eq jsub,overlap,← Set.union_assoc]
  omega

section
variable {E : Type}

structure Compresses (U V : Rank E) (A B : Set E) (f : E) : Prop where
  mark : f ∈ A
  keep : ∀ X ⊆ B, rk V X = rk U X
  read : ∀ X ⊆ B, ∀ Y ⊆ B, overlap V X (insert f Y) = overlap U X (A ∪ Y)

end

namespace Compression

variable {E : Type} [Fintype E] {U : Rank E} {A B I : Set E} {f : E}

theorem choose_mark (ne : A.Nonempty) (small : overlap U A B ≤ 1) :
    ∃ I ⊆ A, ∃ f ∈ A, rk U (B ∪ I) = rk U B + rk U I ∧ rk U (insert f I) = rk U A := by
  obtain ⟨I,sub,eq,ind⟩ := U.basis B A
  have free := Rank.card U I
  have bd := Rank.add U B I
  rw [Set.union_comm B A] at eq
  unfold overlap at small
  obtain ⟨J,js,span,dim⟩ := U.basis I A
  rw [Set.union_eq_self_of_subset_left sub] at span
  have one : J.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨f,hf,only⟩ : ∃ f ∈ A, J ⊆ {f} := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨f,hf⟩
    · exact ⟨ne.choose,ne.choose_spec,Set.empty_subset _⟩
    exact ⟨f,js hf,fun _ hi ↦ one hi hf⟩
  refine ⟨I,sub,f,hf,by omega,le_antisymm (Rank.mono U (Set.insert_subset hf sub)) ?_⟩
  rw [← span]
  exact Rank.mono U (Set.union_subset (Set.subset_insert _ _)
    (only.trans (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem pin_keep (ind : rk U (B ∪ I) = rk U B + rk U I) {X : Set E} (sub : X ⊆ B) :
    rk (center U I) X = rk U X := by
  have := Rank.gain U I sub
  have := Rank.add U X I
  have := pin_rank U I X
  omega

theorem pin_read (sub : I ⊆ A) (hf : f ∈ A) (span : rk U (insert f I) = rk U A)
    (Y : Set E) : rk (center U I) (insert f Y) + rk U I = rk U (A ∪ Y) := by
  rw [pin_rank, Set.insert_union, Set.union_comm Y, ← Set.insert_union]
  have incl := Set.insert_subset hf sub
  have := Rank.gain U Y incl
  exact le_antisymm (Rank.mono U (Set.union_subset_union_left Y incl)) (by omega)

end Compression

open Compression

theorem compress_mark {E : Type} [Fintype E] {n q : ℕ} {U : Rank E} {A B G : Set E}
    (h : ClassOn n q U G) (ag : A ⊆ G) (bg : B ⊆ G) (ne : A.Nonempty)
    (dis : Disjoint A B) (small : overlap U A B ≤ 1) :
    ∃ V : Rank E, ∃ f : E, ClassOn n q V (insert f B) ∧ Compresses U V A B f ∧
      nullity U B ≤ nullity V (insert f B) := by
  obtain ⟨I,sub,f,hf,ind,span⟩ := choose_mark ne small
  let J := I \ {f}
  have s : J ⊆ I := Set.sdiff_subset
  have ind' : rk U (B ∪ J) = rk U B + rk U J := by
    have gain := U.gain B s
    rw [Set.union_comm I,Set.union_comm J] at gain
    exact le_antisymm (U.add _ _) (by omega)
  have same : rk U (insert f J) = rk U A := by
    rw [show insert f J = insert f I by ext; simp [J],span]
  let V := center U J
  have keep (X : Set E) (sx : X ⊆ B) : rk V X = rk U X := pin_keep ind' sx
  have inside : insert f B ⊆ G \ J := by
    refine Set.insert_subset ⟨ag hf,fun hit ↦ hit.2 rfl⟩ ?_
    exact fun x hx ↦ ⟨bg hx,fun hit ↦ Set.disjoint_left.mp dis (sub (s hit)) hx⟩
  refine ⟨V,f,(h.pin (s.trans (sub.trans ag))).restrict inside,⟨hf,keep,?_⟩,?_⟩
  · intro X sx Y sy
    have l := pin_read (s.trans sub) hf same Y
    have r := pin_read (s.trans sub) hf same (X ∪ Y)
    have comm : X ∪ (A ∪ Y) = A ∪ (X ∪ Y) := Set.union_left_comm _ _ _
    unfold overlap
    rw [keep X sx, Set.union_insert, comm]
    unfold V
    omega
  · have le := V.step (Set.subset_insert f B)
    rw [keep B Set.Subset.rfl] at le
    unfold nullity
    omega

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
