import GeneralDeltaIP.Paper3.StrandsLoss
import GeneralDeltaIP.GridBasis.Edges

/-!
# Realizing a graphic grid by triangles across a flat
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type} [Fintype E] {U : Rank E}
    {S T X Y Z C D F A B P Q H J : Set E} {x y e : E} {t q : ℕ}


structure Triangle (U : Rank E) (x y z : E) : Prop where
  base : z ∈ hull U {x,y}
  left : x ∈ hull U {z,y}
  right : y ∈ hull U {z,x}

theorem triangle_of_pair (hp : Flat U P) (hy : y ∉ P) (he : e ∈ P)
    (eq : hull (center U {x}) {e} = hull (center U {x}) {y}) : Triangle U x y e := by
  rw [hull_center,hull_center,Set.singleton_union,Set.singleton_union] at eq
  have right : y ∈ hull U {e,x} := eq.symm.subset (sub_hull U {y,x} (by simp))
  refine ⟨?_,?_,right⟩
  · rw [Set.pair_comm]
    exact eq.subset (sub_hull U {e,x} (by simp))
  have off : U.rk {y,e} ≠ U.rk {e} :=
    fun same ↦ hy (hp.contains_hull (Set.singleton_subset_iff.mpr he) same)
  have add := U.insert_le x {e}
  have inc := U.mono (Set.subset_insert y {e})
  change U.rk {y,e,x} = U.rk {e,x} at right
  rw [Set.pair_comm e x] at right
  have lo := U.mono (Set.subset_insert x {y,e})
  rw [Set.pair_comm e y]
  change U.rk {x,y,e} = U.rk {y,e}
  rw [Set.insert_comm y x] at right
  omega

theorem Flat.by_pair (hp : Flat U P) (hx : x ∈ P) (hy : y ∈ P)
    (he : e ∈ hull U {x,y}) : e ∈ P :=
  hp.contains_hull (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)) he

/-- Projecting away one part of an independent set preserves the
rank of every subset of the closure of its other part. -/
theorem skew_projection (ind : U.rk J = J.ncard) (sub : S ⊆ J)
    (inc : X ⊆ hull U S) : rk (center U (J \ S)) X = U.rk X := by
  have size := Set.ncard_sdiff_add_ncard_of_subset sub
  have hS := Rank.independent ind sub
  have hR := Rank.independent ind (Set.sdiff_subset : J \ S ⊆ J)
  have lo := U.mono (show J ⊆ hull U S ∪ J \ S from by
    intro i hi
    by_cases ii : i ∈ S
    · exact .inl (sub_hull U S ii)
    exact .inr ⟨hi,ii⟩)
  have g := U.gain (J \ S) inc
  rw [rank_hull] at g
  have pin := pin_rank U (J \ S) X
  exact le_antisymm (pin_le U _ _) (by omega)

variable {v : Grid.Vertex t → E} {f : Grid.Edge t → E}

theorem edge_separation (hp : Flat U P) (ind : U.rk J = J.ncard)
    (inside : ∀ i, v i ∈ J \ P) (inj : Injective v)
    (base : ∀ i, f i ∈ P) (tri : ∀ i, Triangle U (v (first i)) (v (last i)) (f i))
    {L : Set (Grid.Edge t)} {i : Grid.Edge t} (sp : f i ∈ hull U (f '' L))
    (A : Set (Grid.Vertex t)) (h : ∀ j ∈ L, first j ∈ A ↔ last j ∈ A) :
    first i ∈ A ↔ last i ∈ A := by
  let S := v '' A
  have sub : S ⊆ J := by rintro _ ⟨j,_,rfl⟩; exact (inside j).1
  let K := P ∩ hull U S
  let R := J \ S
  let H := hull U (K ∪ R)
  have flat : Flat U H := flat_hull U _
  have right {j} (out : j ∉ A) : v j ∈ H :=
    sub_hull U _ (.inr ⟨(inside j).1,by rintro ⟨k,hk,h⟩; exact out (inj h ▸ hk)⟩)
  have left {j} (mem : j ∈ A) : v j ∉ H := by
    intro hit
    have pin : v j ∈ hull (center U R) K := by rwa [hull_center]
    have inS := sub_hull U S (Set.mem_image_of_mem v mem)
    change rk (center U (J \ S)) (insert (v j) K) = rk (center U (J \ S)) K at pin
    rw [skew_projection ind sub (Set.insert_subset inS Set.inter_subset_right),
      skew_projection ind sub Set.inter_subset_right] at pin
    exact (inside j).2 (hp.contains_hull (Set.inter_subset_left : K ⊆ P) pin)
  have within : f '' L ⊆ H := by
    rintro _ ⟨j,hj,rfl⟩
    by_cases lo : first j ∈ A
    · have high := (h j hj).mp lo
      exact sub_hull U _ (.inl ⟨base j,hull_mono U
        (Set.insert_subset (Set.mem_image_of_mem v lo)
          (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem v high))) (tri j).base⟩)
    exact flat.by_pair (right lo) (right (mt (h j hj).mpr lo)) (tri j).base
  have fi := flat.contains_hull within sp
  constructor
  · intro ha
    by_contra hb
    exact left ha (flat.by_pair fi (right hb) (tri i).left)
  intro hb
  by_contra ha
  exact left hb (flat.by_pair fi (right ha) (tri i).right)

theorem grid_realization (hp : Flat U P) (ind : U.rk J = J.ncard)
    (inside : ∀ i, v i ∈ J \ P) (inj : Injective v)
    (base : ∀ i, f i ∈ P) (tri : ∀ i, Triangle U (v (first i)) (v (last i)) (f i)) :
    GridOn U.rk t f := by
  have iff (L : Set (Grid.Edge t)) (i : Grid.Edge t) :
      f i ∈ hull U (f '' L) ↔ GridClosure t L i := by
    refine ⟨edge_separation hp ind inside inj base tri,?_⟩
    intro cl
    let H := hull U (insert (v (first i)) (f '' L))
    have flat : Flat U H := flat_hull U _
    have same (j) (hj : j ∈ L) : v (first j) ∈ H ↔ v (last j) ∈ H := by
      have hit : f j ∈ H := sub_hull U _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem f hj))
      exact ⟨fun a ↦ flat.by_pair hit a (tri j).right,fun b ↦ flat.by_pair hit b (tri j).left⟩
    have fi : v (first i) ∈ H := sub_hull U _ (Set.mem_insert _ _)
    have li : v (last i) ∈ H := (cl (v ⁻¹' H) same).mp fi
    have edge := flat.by_pair fi li (tri i).base
    have sub : f '' L ⊆ P := by rintro _ ⟨j,_,rfl⟩; exact base j
    apply (hp.mem_project (inside (first i)).2 sub (base i)).mp
    rw [hull_center,Set.union_singleton]
    exact edge
  refine ⟨?_,iff⟩
  intro i j eq
  have eqv (A : Set (Grid.Vertex t)) :
      (first i ∈ A ↔ last i ∈ A) ↔ (first j ∈ A ↔ last j ∈ A) := by
    have aux (p q : Grid.Edge t) (he : f p = f q)
        (ha : first p ∈ A ↔ last p ∈ A) : first q ∈ A ↔ last q ∈ A := by
      have hit : f q ∈ hull U (f '' {p}) := by rw [← he]; exact sub_hull _ _ (by simp)
      exact (iff _ _).mp hit A (by simpa using ha)
    exact ⟨aux i j eq,aux j i eq.symm⟩
  apply Grid.GridBasis.distinguish
  intro p
  have read (e : Grid.Edge t) :
      Grid.difference t p e = 0 ↔ (first e ∈ {w | p w = 0} ↔ last e ∈ {w | p w = 0}) := by
    rw [Grid.GridBasis.value]
    exact (by decide : ∀ a b : ZMod 2, a+b = 0 ↔ (a = 0 ↔ b = 0)) _ _
  exact (by decide : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _
    ((read i).trans ((eqv _).trans (read j).symm))

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
