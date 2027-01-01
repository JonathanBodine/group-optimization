import GeneralDeltaIP.AstraRegular.GridPick

/-! # Normal circuit restrictions and complete bipartite pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}
def splits (C : Set E) (v : Bits 𝕜 E) := ∃ x ∈ C, ∃ y ∈ C, v x ≠ v y

structure Bipartite [Fintype E] (U : Space 𝕜 E) (A B : Set (Set E)) : Prop where
  sep : Disjoint A B
  direct : Direct U (A ∪ B)
  normal : Normal U (A ∪ B)
  pairs : ∀ C ∈ A, ∀ D ∈ B, ∃ e ∉ ⋃₀ (A ∪ B), ∃ S T : Bits 𝕜 E,
    splits C S ∧ splits D T ∧ ∀ x ∈ U, x e = response (x * S) C + response (x * T) D

def SliceCircuits (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P Q : Set (Set E)) (W : Set E → Set E),
    Direct U P → Q ⊆ P → (∀ C ∈ Q, W C ⊆ C ∧ (W C).Nonempty) →
    let K := ⋃₀ (W '' Q)
    Set.InjOn W Q ∧ K ⊆ ⋃₀ P ∧ (∀ C ∈ Q, C ∩ K = W C) ∧
      Direct (center U ((⋃₀ P) \ K)) (W '' Q)

def CellMinor (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P Q A B : Set (Set E)) (M : E → Bits 𝕜 E)
    (I : Set E) (W : Set E → Set E),
    Direct U P → Normal U P → Q ⊆ P → Describes U (⋃₀ P) I M → CellChoice M I Q A B W →
    ∃ J, Bipartite (center U J) (W '' A) (W '' B) ∧
      (W '' A).ncard = A.ncard ∧ (W '' B).ncard = B.ncard

def ForceBipartite (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n l r : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ r → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space 𝕜 E) (A B : Set (Set E)), OmitBoth n V ∧ Bipartite V A B ∧
        A.ncard = l ∧ B.ncard = r

end

section

theorem sliceCircuits : SliceCircuits 𝕜 := by
  intro E _ U P Q W dir sub choose
  let K := ⋃₀ (W '' Q)
  let J := (⋃₀ P) \ K
  have inj : Set.InjOn W Q := by
    intro C c D d eq
    obtain ⟨i,hi⟩ := (choose C c).2
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne)
      ((choose C c).1 hi) ((choose D d).1 (eq.subset hi))
  have inside : K ⊆ ⋃₀ P := by
    rintro i ⟨_,⟨C,c,rfl⟩,hi⟩
    exact ⟨C,sub c,(choose C c).1 hi⟩
  have cut (C : Set E) (c : C ∈ Q) : C ∩ K = W C := by
    refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨(choose C c).1 hi,W C,⟨C,c,rfl⟩,hi⟩)
    rintro i ⟨ic,_,⟨D,d,rfl⟩,id⟩
    have eq : C = D := by
      by_contra ne
      exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne) ic ((choose D d).1 id)
    rwa [eq]
  have remain (C : Set E) (c : C ∈ Q) : C \ J = W C := by
    rw [← cut C c]
    ext i
    have : i ∈ C → i ∈ ⋃₀ P := fun h ↦ ⟨C,sub c,h⟩
    simp only [J,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  refine ⟨inj,inside,cut,Reserve.direct ?_ ?_⟩
  · apply (pinBundle U P J dir.bundle Set.sdiff_subset).1.subset
    rintro _ ⟨C,c,rfl⟩
    obtain ⟨i,hi⟩ := (choose C c).2
    have m := (remain C c).symm.subset hi
    exact ⟨C,⟨sub c,fun le ↦ m.2 (le m.1)⟩,remain C c⟩
  rintro _ ⟨C,c,rfl⟩
  rw [← remain C c]
  exact (dir.circuit C (sub c)).dependency.pin J

end

section

theorem Normal.flats {E : Type} [Fintype E] {P : Set (Set E)} {U : Space 𝕜 E}
    (normal : Normal U P) (parts : Pieces P) {x : Bits 𝕜 E} (hx : x ∈ U)
    (v : Bits 𝕜 E) (flat : ∀ C ∈ P, ¬ splits C v) : response (x * v) (⋃₀ P) = 0 := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp [response]
  | @insert C P fresh _ ih =>
    have c : C ∈ insert C P := Set.mem_insert _ _
    have sep : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨D,d,id⟩
      exact Set.disjoint_left.mp (parts.apart C c D (Set.mem_insert_of_mem _ d)
        (fun eq ↦ fresh (eq.symm ▸ d))) hi id
    rw [Set.sUnion_insert,Bad.union _ sep]
    have rest := ih (fun D d ↦ normal D (Set.mem_insert_of_mem _ d))
      (parts.subset (Set.subset_insert _ _)) (fun D d ↦ flat D (Set.mem_insert_of_mem _ d))
    rw [rest,add_zero]
    obtain ⟨i,hi⟩ := parts.nonempty C c
    have eq : response (x * v) C = response x C * v i := by
      unfold response
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      have same : v j = v i := by_contra fun ne ↦ flat C c ⟨j,Set.mem_toFinset.mp hj,i,hi,ne⟩
      simp [same]
    rw [eq,normal C c x hx,zero_mul]

theorem Normal.pair {E : Type} [Fintype E] {P : Set (Set E)} {U : Space 𝕜 E} {C D : Set E}
    (normal : Normal U P) (parts : Pieces P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    {x : Bits 𝕜 E} (hx : x ∈ U) (v : Bits 𝕜 E)
    (flat : ∀ J ∈ P, J ≠ C → J ≠ D → ¬ splits J v) :
    response (x * v) (⋃₀ P) = response (x * v) C + response (x * v) D := by
  let R := P \ {C,D}
  have sub : R ⊆ P := Set.sdiff_subset
  have silence : response (x * v) (⋃₀ R) = 0 :=
    Normal.flats (fun J j ↦ normal J (sub j)) (parts.subset sub) hx v
      (fun J j ↦ flat J j.1 (fun eq ↦ j.2 (.inl eq)) (fun eq ↦ j.2 (.inr eq)))
  have eq : ⋃₀ P = (C ∪ D) ∪ ⋃₀ R := by
    unfold R
    rw [← parts.omit_pair c d]
    exact (Set.union_sdiff_cancel (Set.union_subset (Set.subset_sUnion_of_mem c)
      (Set.subset_sUnion_of_mem d))).symm
  have dis : Disjoint (C ∪ D) (⋃₀ R) := by
    unfold R
    rw [← parts.omit_pair c d]
    exact Set.disjoint_left.mpr fun _ h h' ↦ h'.2 h
  rw [eq,Bad.union _ dis,Bad.union _ (parts.apart _ c _ d ne),silence,add_zero]

end

section

theorem cellMinor : CellMinor 𝕜 := by
  intro E _ U P Q A B M I W dir normal sub desc choice
  let L := W '' (A ∪ B)
  let K := ⋃₀ L
  let J := (⋃₀ P) \ K
  obtain ⟨inj,inside,cut,res⟩ := sliceCircuits U P (A ∪ B) W dir (choice.sub.trans sub) choice.cells
  have sep : Disjoint (W '' A) (W '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨C,c,rfl⟩ ⟨D,d,eq⟩
    exact Set.disjoint_left.mp choice.sep c ((inj (.inr d) (.inl c) eq) ▸ d)
  have norm : Normal (center U J) L := by
    rintro _ ⟨C,c,rfl⟩ x hx
    rw [← cut C c]
    refine (Last.restrict _ ?_).trans (normal C (sub (choice.sub c)) x hx.1)
    exact fun i hi ↦ (mem_center_iff.mp hx).2 i ⟨⟨C,sub (choice.sub c),hi.1⟩,hi.2⟩
  refine ⟨J,⟨sep,by rwa [← Set.image_union],by rwa [← Set.image_union],?_⟩,
    (inj.mono Set.subset_union_left).ncard_image,(inj.mono Set.subset_union_right).ncard_image⟩
  rw [← Set.image_union]
  rintro _ ⟨C,c,rfl⟩ _ ⟨D,d,rfl⟩
  obtain ⟨e,he,first,last,rest⟩ := choice.edges C c D d
  have outside : e ∉ K := fun m ↦ (desc e he).1 (inside m)
  have wc : W C ∈ L := Set.mem_image_of_mem W (show C ∈ A ∪ B from .inl c)
  have wd : W D ∈ L := Set.mem_image_of_mem W (show D ∈ A ∪ B from .inr d)
  have ne : W C ≠ W D := fun eq ↦ Set.disjoint_left.mp choice.sep c
    ((inj (.inr d) (.inl c) eq.symm) ▸ d)
  refine ⟨e,outside,M e,M e,first,last,fun x hx ↦ ?_⟩
  rw [desc.pin he inside hx]
  apply norm.pair res.toPieces wc wd ne hx
  rintro _ ⟨T,t,rfl⟩ nc nd
  exact rest T t (fun eq ↦ nc (congrArg W eq)) (fun eq ↦ nd (congrArg W eq))

end

section

theorem forceBipartite [Fintype 𝕜] : ForceBipartite 𝕜 := by
  intro n l r hn hl hr
  obtain ⟨a,ha,sparse⟩ := sparseBound (𝕜 := 𝕜) n hn
  let c := 2 * Fintype.card 𝕜 ^ a + 1
  obtain ⟨m,pick⟩ := pickCells (𝕜 := 𝕜) a l r ha hl hr
  obtain ⟨k,thin⟩ := masksSmall n a c m sparse
  have two : 2 ≤ c := by
    have pos : 0 < Fintype.card 𝕜 ^ a := by positivity
    unfold c
    omega
  obtain ⟨h,hh,pairs⟩ := allPairs (𝕜 := 𝕜) n c (k+2) hn two
  refine ⟨k+2,h,by omega,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨Z,L,good,straight,assigned⟩ := pairs U P exc dir count links
  obtain ⟨u,norm⟩ := straight.normalize
  let V := scale u Z
  have omits := good.scaleBy u
  have direct := straight.scaleBy u
  have ass := assigned.scaleBy u
  obtain ⟨M,des⟩ := ass.describe
  obtain ⟨Q,sub,sz,few⟩ := thin V P L M omits direct ass des (by omega)
  have both := seeBoth V P Q L M a c ass des sub few (Nat.lt_succ_self _)
  obtain ⟨A,B,W,al,br,choice⟩ := pick Q M L sz.ge few both
  obtain ⟨J,bic,left,right⟩ := cellMinor V P Q A B M (used L Q) W direct norm sub
    (des.subset (used_mono _ sub)) choice
  exact ⟨_,_,_,(paddedExclusion n V J omits).1,bic,left.trans al,right.trans br⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
