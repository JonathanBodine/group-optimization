import GeneralDeltaIP.AstraStars.Transfer
import GeneralDeltaIP.Paper4.Visible

/-! # The trace at a singleton cannot disappear inside its wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP Polyhedra StarRefinement Assembly Signed Matrix Finset
open PortChart (Bin Triple)
open scoped Classical

variable {n b k p e : ℕ} {S : SignedTree n b k}

open Fabric Binary Packing DisplayTree Replication
open private point coord mates pairAt mates.ne point_unique tied_iff unnamed
  from GeneralDeltaIP.FabricTied.Results

variable {home : Fin n → Fin b} {u : Fin b} {j : Fin k} {i : Fin (S.cols u)}
    {x : Words S} {W : Space n}

def restrictWing (u : Fin b) (j : Fin k) (x : Words S) : Words S :=
  fun a ↦ if a.1 ∈ wing S u j then x a else 0

theorem restrict_bags (hx : x ∈ joined S false) :
    restrictWing u j x ∈ allBags S false := by
  refine mem_bags.mpr fun w ↦ ?_
  by_cases hw : w ∈ wing S u j
  · have eq : atNode S w (restrictWing u j x) = atNode S w x :=
      funext fun _ ↦ ite_eq_left hw
    rw [eq]
    exact (mem_joined.mp hx).1 w
  have z : atNode S w (restrictWing u j x) = 0 := funext fun _ ↦ ite_eq_right hw
  rw [z]
  exact Submodule.zero_mem _

theorem link_mask (v : S.Placement) (inc : S.incident u j) (slot : S.slot u j = .single i)
    (hx : x ∈ joined S false) (one : x ⟨u,i⟩ = 1) :
    restrictWing u j x + Pi.single ⟨u,i⟩ 1 ∈ tied S univ := by
  let z : Site S := ⟨u,i⟩
  have here : point S u j 0 = some z := by simp [point,slot,coord,z]
  have matchX := (tied_iff v x).mp hx.2
  have atJ {a : Site S} {r : Fin 3} (ha : point S u j r = some a) : z = a := by
    fin_cases r <;> simp [point,slot,coord,z] at ha ⊢
    exact ha
  have agree (a b : Site S) (p : pairAt S a b) :
      (restrictWing u j x + Pi.single z 1 : Words S) a = (restrictWing u j x + Pi.single z 1 : Words S) b := by
    have m : mates S a b := .inl p
    have e := matchX _ _ m
    have ne := mates.ne m
    obtain ⟨l,r,pa,pb⟩ := p
    have al : a.1 = S.tree.parent l := by
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp pa
      rfl
    have bl : b.1 = S.tree.child l := by
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp pb
      rfl
    by_cases eq : l = j
    · subst l
      rcases inc with hp|hc
      · have za := atJ (hp ▸ pa)
        subst a
        simp only [Pi.add_apply,restrictWing,al,bl,wing,← hp]
        simp [S.tree.distinct j,S.tree.outside,S.tree.inside,ne.symm,← e,
          show x z = 1 from one]
      have zb := atJ (hc ▸ pb)
      subst b
      simp only [Pi.add_apply,restrictWing,al,bl,wing,← hc]
      simp [S.tree.outside,S.tree.inside,ne,e,show x z = 1 from one]
    have az : a ≠ z := fun h ↦ eq (point_unique v pa (h.symm ▸ here)).2.1
    have bz : b ≠ z := fun h ↦ eq (point_unique v pb (h.symm ▸ here)).2.1
    simp only [Pi.add_apply,Pi.single_eq_of_ne az,Pi.single_eq_of_ne bz,restrictWing,al,bl,e]
    unfold wing
    split <;> simp [S.tree.cut j l (Ne.symm eq)]
  apply (tied_iff v _).mpr
  intro a b m
  exact m.elim (agree a b) fun q ↦ (agree b a q).symm

theorem cannot_split (v : S.Valid) (bin : BinaryTree S) (own : Owns S home)
    (inc : S.incident u j) (slot : S.slot u j = .single i) (shown : shows S false W)
    (hx : x ∈ joined S false) (one : x ⟨u,i⟩ = 1) :
    (↑(shore S home u j) : Set (Fin n)).indicator (x ∘ location v.toPlacement) ∉ W := by
  intro split
  rw [← shown v.toPlacement] at split
  obtain ⟨w,hw,eq⟩ := split
  let z : Site S := ⟨u,i⟩
  have free (a) : location v.toPlacement a ≠ z := by
    intro e
    have nm := name_location v.toPlacement a
    rw [e] at nm
    exact (v.partition u i).mp (by simp [show S.name u i = some a from nm]) j
      (by rw [slot]; exact rfl)
  let y := restrictWing u j x + Pi.single z 1
  have dy : y - w ∈ dual (tied S univ) := by
    rw [tiedDual v.toPlacement]
    refine ⟨Submodule.sub_mem _ (link_mask v.toPlacement inc slot hx one) hw.2,?_⟩
    change Replication.read Bin (location v.toPlacement) (y-w) = 0
    rw [map_sub,eq,sub_eq_zero]
    funext a
    simp [read_apply,y,free,restrictWing,shore,Set.indicator,home_location v.toPlacement own]
  obtain ⟨a,ker,trace⟩ := bin.surjective u j (fun _ ↦ 1)
  rw [slot] at trace
  obtain ⟨t,ht,ha⟩ := liftCycle bin u a ((cycles_spec ..).mpr ker)
  have hit : t z = 1 := (congrFun ha i).trans (congrFun trace 0)
  have ortho (r : Words S) (hr : r ∈ allBags S false) : t ⬝ᵥ r = 0 := by
    have d : r ∈ dual (allBags S true) := by rw [dual_bags]; exact hr
    exact mem_dual.mp d t ht.1
  have e := mem_dual.mp dy t ht.2
  rw [dotProduct_sub,ortho w hw.1,sub_zero] at e
  unfold y at e
  rw [dotProduct_add,ortho _ (restrict_bags hx),dotProduct_single,hit] at e
  simp at e

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
