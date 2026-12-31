import GeneralDeltaChallenges.RouteEnclose
import GeneralDeltaIP.RouteRestrict.Basic
import GeneralDeltaIP.SignedIntact.Results

/-! # Counting the branches met by a cut and combining two enclosures -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z A B X Y : Set V}

theorem hitBound : HitBound := by
  intro V I _ _ G C Z A B full enc
  apply le_trans _ (Signed.touched C full.2.1 (A ∩ B))
  refine Set.ncard_le_ncard ?_
  intro i hit
  obtain ⟨x,hx,xa⟩ := Set.not_disjoint_iff.mp hit
  obtain ⟨j,miss⟩ := enc.2.2
  have ne : j ≠ i := fun eq ↦ hit (eq ▸ miss)
  obtain ⟨_,y,hy,z,hz,edge⟩ := full.2.2.2 j i ne
  have zb := enc.1.right edge (fun ya ↦ Set.disjoint_left.mp miss hy ya)
  obtain ⟨w,hw,path⟩ := enc.1.first (full.2.2.1 i z hz x hx) zb xa
  exact Set.not_disjoint_iff.mpr ⟨w,path.right.1,hw⟩

private theorem misses_of_few [Fintype I]
    (few : {i | ¬ Disjoint (C i) A}.ncard < Fintype.card I) : Misses C A := by
  by_contra no
  have all : (Set.univ : Set I) ⊆ {i | ¬ Disjoint (C i) A} :=
    fun i _ h ↦ no ⟨i,h⟩
  have count := Set.ncard_le_ncard all
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at count
  exact few.not_ge count

theorem selfLow [Fintype V] [Fintype I] (full : Full G C)
    (small : Z.ncard < Fintype.card I) : Low G C Z Z.ncard := by
  refine ⟨Z,Set.univ,⟨⟨fun _ ↦ .inr trivial,?_⟩,Set.Subset.rfl,
    misses_of_few ((Signed.touched C full.2.1 Z).trans_lt small)⟩,by simp⟩
  exact fun _ _ _ _ _ no ↦ (no trivial).elim

theorem Cut.join (a : Cut G A B) (x : Cut G X Y) : Cut G (A ∪ X) (B ∩ Y) := by
  constructor
  · intro v
    have av := a.cover v
    have xv := x.cover v
    simp only [Set.mem_union,Set.mem_inter_iff]
    tauto
  intro v w b edge _ out
  by_cases vb : v ∈ B
  · have vy : v ∉ Y := fun mem ↦ out ⟨vb,mem⟩
    exact .inr (x.edge edge ((x.cover v).resolve_right vy) vy)
  exact .inl (a.edge edge ((a.cover v).resolve_right vb) vb)

theorem Cut.meet (a : Cut G A B) (x : Cut G X Y) : Cut G (A ∩ X) (B ∪ Y) :=
  (a.flip.join x.flip).flip

/-- A vertex lies on the same number of boundaries before and after taking
the two corners. This is recorded by the union and the intersection. -/
theorem Cut.corner_count [Fintype V] (a : Cut G A B) (x : Cut G X Y) :
    ((A ∪ X) ∩ (B ∩ Y)).ncard + ((A ∩ X) ∩ (B ∪ Y)).ncard =
      (A ∩ B).ncard + (X ∩ Y).ncard := by
  rw [← Set.ncard_union_add_ncard_inter,← Set.ncard_union_add_ncard_inter (A ∩ B)]
  have un : ((A ∪ X) ∩ (B ∩ Y)) ∪ ((A ∩ X) ∩ (B ∪ Y)) = (A ∩ B) ∪ (X ∩ Y) := by
    ext v
    have av := a.cover v
    have xv := x.cover v
    simp only [Set.mem_union,Set.mem_inter_iff]
    tauto
  have both : ((A ∪ X) ∩ (B ∩ Y)) ∩ ((A ∩ X) ∩ (B ∪ Y)) = (A ∩ B) ∩ (X ∩ Y) := by
    ext v
    simp only [Set.mem_union,Set.mem_inter_iff]
    tauto
  rw [un,both]

theorem corner : Corner := by
  intro V I _ _ G C Z T A B X Y full a x small
  have miss : Misses C (A ∪ X) := by
    apply misses_of_few
    have sub : {i | ¬ Disjoint (C i) (A ∪ X)} ⊆
        {i | ¬ Disjoint (C i) A} ∪ {i | ¬ Disjoint (C i) X} := by
      intro i hi
      by_cases d : Disjoint (C i) A
      · exact .inr fun e ↦ hi (d.sup_right e)
      exact .inl d
    exact ((Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (hitBound G C Z A B full a) (hitBound G C T X Y full x)))).trans_lt small
  obtain ⟨i,dis⟩ := a.2.2
  exact ⟨⟨a.1.join x.1,Set.union_subset_union a.2.1 x.2.1,miss⟩,
    ⟨a.1.meet x.1,Set.inter_subset_inter a.2.1 x.2.1,i,dis.mono_right Set.inter_subset_left⟩,
    a.1.corner_count x.1⟩

theorem lowUnion : LowUnion := by
  rintro V I _ _ G C Z T r s full ⟨A,B,a,ha⟩ ⟨X,Y,x,hx⟩ small
  have bound := Nat.add_le_add ha hx
  obtain ⟨joined,_,eq⟩ := corner G C Z T A B X Y full a x (bound.trans_lt small)
  exact ⟨_,_,joined,(Nat.le_add_right _ _).trans (eq.le.trans bound)⟩

end GroupOptimization.GeneralDeltaIP.Routing
