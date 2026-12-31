import GroupOptimization.Elementary.Unrooted
import GeneralDeltaIP.FlowEqualityGeometry.Swarm

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open RootedWall LinkageWall BrambleWall Packing Critical
open private scc_mem scc_strong from GroupOptimization.EP.QuotientWallBridge

def Cylinder (f : I → Dart V) (R : Finset V) (b q : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧
    ∃ W : WallSubdivision D q, ∀ X : Finset V, X.card ≤ b →
      ∀ T, Hub f (R \ X) T →
        (univ.filter (fun i ↦ ∃ j, W.branch (outNail (i,j)) ∉ T)).card ≤ 2*X.card

variable {M : Rack f γ R h l t} {C T : Finset (State V)} {D : Digraph (State V)}

theorem doubleClean (hx : X.card ≤ l) {Y : Finset V} (hy : Y.card ≤ l)
    (M : Rack f γ R h l t) : ∃ i, i ∉ M.miss X ∧ i ∉ M.miss Y := by
  by_contra! bad
  have low : univ ⊆ M.miss X ∪ M.miss Y := fun i _ ↦ mem_union.mpr (or_iff_not_imp_left.mpr (bad i))
  have := (card_le_card low).trans ((card_union_le _ _).trans (Nat.add_le_add (M.loss _ hx) (M.loss _ hy)))
  rw [card_univ,Fintype.card_fin] at this
  have := M.many
  omega

variable [Fintype V]

private theorem absorb (hub : Hub f R T) (small : sites C ⊆ R)
    (str : SimpleIsStronglyConnectedSet (directed f) C) (meet : (T ∩ C).Nonempty) : C ⊆ T := by
  let S := T ∪ C ∪ C.image mate
  have sub : sites S ⊆ R := by
    have a := sites_sub.mp hub.sub
    have b := sites_sub.mp small
    have c := sites_sub.mp (show sites (C.image mate) ⊆ R by rwa [sites_reverse])
    exact sites_sub.mpr (union_subset (union_subset a b) c)
  have strong : SimpleIsStronglyConnectedSet (directed f) S := by
    obtain ⟨v,hv⟩ := meet
    exact strong_union (strong_union hub.strong str ⟨v,hv⟩) (mate_strong str)
      ⟨mate v,mem_inter.mpr ⟨mem_union_left _ (hub.stable _ (mem_inter.mp hv).1),
        mem_image_of_mem _ (mem_inter.mp hv).2⟩⟩
  refine (subset_union_right.trans subset_union_left).trans (hub.cover S sub strong ?_)
  intro x hx
  rcases mem_union.mp hx with h|h
  · rcases mem_union.mp h with f|f
    · exact mem_union_left _ (mem_union_left _ (hub.stable _ f))
    exact mem_union_right _ (mem_image_of_mem _ f)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  rw [mate_twice]
  exact mem_union_left _ (mem_union_right _ hv)

private theorem inside_center (le : D ≤ inside f R) (hub : Hub f (R \ X) T)
    (scc : IsSCCAfter D (both X) C) (meet : (T ∩ C).Nonempty) : C ⊆ T := by
  have str := scc_strong scc
  apply absorb hub _ _ meet
  · apply sites_sub.mpr
    intro v hv
    obtain ⟨z,hz⟩ := meet
    obtain ⟨P,rfl,rfl,_⟩ := str.2 z (mem_inter.mp hz).2 v hv
    apply in_both.mpr
    apply mem_sdiff.mpr
    have mem := (mem_sdiff.mp (hub.sub (mem_image_of_mem _ (mem_inter.mp hz).1))).1
    have visit := P.chain.induction (fun x ↦ x.1 ∈ R) P.verts
      (fun _ _ e _ ↦ (le e).2.1) (fun _ ↦ mem)
    exact ⟨visit _ (List.getLast_mem _),fun h ↦ (scc_mem scc hv).1 (in_both.mpr h)⟩
  exact ⟨str.1,fun x hx y hy ↦ by
    obtain ⟨P,a,b,c⟩ := str.2 x hx y hy
    exact ⟨⟨⟨P.verts,P.nonempty,P.chain.imp fun _ _ e ↦ (le e).2.2⟩,P.nodup⟩,a,b,c⟩⟩

omit [Fintype V] in
private theorem nail {q : ℕ} (W : WallSubdivision D q) (i : Fin q) (j : Fin (2*q)) :
    W.branch (outNail (i,j)) ∈ ringVertices W i := by
  let k : Fin (2*q) := ⟨(j.val + 1) % (2*q), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  have e : (CylindricalWall q).Adj (outNail (i,j)) (inNail (i,k)) :=
    Or.inr ⟨Or.inl ⟨rfl,rfl⟩,rfl,rfl⟩
  exact ⟨_,_,e,rfl,rfl,(W.endpoints e).1 ▸ List.head_mem (W.arcPath e).nonempty⟩

theorem root {b q : ℕ} (sz : 2*b+1 < q) :
    ∃ K, ∀ {V I G : Type} [Fintype V] [AddCommGroup G] {f : I → Dart V} {γ : I → G}
      {R : Finset V} {h l t : ℕ} {M : Rack f γ R h l t},
      b ≤ l → Swarm M K → Cylinder f R b q := by
  obtain ⟨a,_,pos,wall⟩ := Elementary.unrooted.{0}
  let s := 2*b+1
  let K := s*Elementary.tower a q
  refine ⟨K,?_⟩
  rintro V I G _ _ f γ R h l t M budget ⟨D,le,sheet,d,get⟩
  let F := univ.filter fun C ↦ SimpleIsStronglyConnectedSet D C ∧ covers M d C
  have br : SimpleIsIntersectingBramble D F := by
    refine ⟨fun _ h ↦ (mem_filter.mp h).2.1,fun S hs T ht ↦ ?_⟩
    obtain ⟨X,hx,x⟩ := (mem_filter.mp hs).2.2
    obtain ⟨Y,hy,y⟩ := (mem_filter.mp ht).2.2
    obtain ⟨i,u,v⟩ := doubleClean hx hy M
    exact ⟨_, mem_inter.mpr ⟨x _ u,y _ v⟩⟩
  have hard : SimpleHittingNumberGe F K := by
    intro Z hits
    by_contra! small
    obtain ⟨C,str,dis,cov⟩ := get Z small.le
    obtain ⟨v,hv⟩ := hits _ (mem_filter.mpr ⟨mem_univ _,str,cov⟩)
    exact disjoint_left.mp dis (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have sk : s ≤ K := Nat.le_mul_of_pos_right _ (pos _)
  obtain ⟨Q,keep⟩ := centers br hard sk
  obtain ⟨W,survive⟩ := localize (q := q) (k := Elementary.tower a q)
    (wall q (by omega)) (by omega) sz br hard keep
  refine ⟨D,le,sheet,W,fun X size T hub ↦ ?_⟩
  have count : (both X).card = 2*X.card := by simp [both,mul_comm]
  have short : (both X).card < s := by dsimp [s]; omega
  obtain ⟨C,str,sep,Y,sy,full⟩ := get (both X) (short.le.trans sk)
  obtain ⟨i,hi,hj⟩ := doubleClean sy (size.trans budget) M
  obtain ⟨scc,sub⟩ := keep _ short
  have inQ := sub C (mem_filter.mpr ⟨mem_univ _,str,Y,sy,full⟩) sep (full i hi)
  have inT := inside_center le hub scc
    ⟨_,mem_inter.mpr ⟨((M.hub X (size.trans budget) T hub i hj).2 d).1,inQ⟩⟩
  by_contra! large
  rw [← count] at large
  obtain ⟨i,hi,ok⟩ := survive _ short _ large
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  exact hj (inT (ok (nail W i j)))

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
