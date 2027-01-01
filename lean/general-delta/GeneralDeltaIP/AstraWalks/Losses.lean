import GeneralDeltaIP.AstraWalks.Marks

/-! # Congestion and deletion losses of anchored columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Marks

open GeneralDeltaIP.Flow DirectedPaths Finset BrambleWall
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D : Digraph (State V)}

def affected (P : Fin n → DirPath D) (X : Finset V) :=
  X.biUnion fun v ↦ univ.filter fun j ↦ v ∈ used (P j).verts

private theorem safe {P : Fin n → DirPath D} {j} (h : j ∉ affected P X) :
    Disjoint (used (P j).verts) X :=
  disjoint_left.mpr fun v hv hx ↦ h (mem_biUnion.mpr ⟨v,hx,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)

private theorem lossBound (P : Fin n → DirPath D) (X : Finset V) (c : ℕ)
    (lim : ∀ v, (univ.filter fun j ↦ v ∈ used (P j).verts).card ≤ c) :
    (affected P X).card ≤ c*X.card := by
  refine card_biUnion_le.trans ((sum_le_sum (fun v _ ↦ lim v)).trans ?_)
  simp [mul_comm]

theorem Load.loss {P : Fin n → DirPath D} {c : ℕ} (h : Load P c) (X : Finset V) :
    (affected P X).card ≤ c*X.card := by
  refine lossBound _ _ _ (fun v ↦ ?_)
  refine le_trans ?_ (h v)
  let U := univ.filter fun j ↦ v ∈ used (P j).verts
  calc
    U.card = ∑ _ ∈ U, 1 := by simp
    _ ≤ ∑ j ∈ U, ((P j).verts.map Prod.fst).count v := by
      exact sum_le_sum fun _ hj ↦ List.count_pos_iff.mpr
        (List.mem_toFinset.mp (mem_filter.mp hj).2)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem Separate.loss {Q : Linkage D n} (h : Separate Q) (X : Finset V) :
    (affected Q.paths X).card ≤ X.card := by
  rw [← one_mul X.card]
  apply lossBound
  intro v
  refine card_le_one.mpr fun i hi j hj ↦ Classical.byContradiction fun ne ↦ ?_
  exact disjoint_left.mp (h ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2

private theorem enterGood {B : Finset V} (p : DirPath (directed f)) {S : Finset (State V)}
    (sub : B = A.filter fun v ↦ ¬Good f X S v) {x} (hx : x ∈ p.verts)
    (ha : x.1 ∈ A) (avoid : Disjoint (used p.verts) B) : Good f X S x.1 := by
  subst B
  by_contra bad
  exact disjoint_left.mp avoid (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
    (mem_filter.mpr ⟨ha,bad⟩)

theorem losses : Losses := by
  intro V I _ f L A Ω d M D n Q le dis anc X small
  obtain ⟨H,T,h,t,e⟩ := anc
  let B := A.filter fun v ↦ ¬Good f X (Ω X) v
  have b : B.card ≤ X.card := M.bad X small
  let Z := affected Q.paths X ∪ (affected H X ∪ affected T X) ∪ (affected H B ∪ affected T B)
  have upper : Z.card ≤ 41*X.card := by
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (dis.loss X)
      ((card_union_le _ _).trans (Nat.add_le_add (h.loss X) (t.loss X)))))
      ((card_union_le _ _).trans (Nat.add_le_add (h.loss B) (t.loss B)))).trans ?_)
    omega
  refine (card_le_card ?_).trans upper
  intro j hj
  by_contra miss
  simp only [Z, mem_union, not_or] at miss
  simp only [Lost, mem_filter] at hj
  apply hj.2
  refine ⟨safe miss.1.1,?_⟩
  obtain ⟨ha,he,te,ta⟩ := e j
  have g := enterGood (H j) (S := Ω X) (A := A) (X := X) rfl
    (List.head_mem (H j).nonempty) ha (safe miss.2.1)
  have k := enterGood (T j) (S := Ω X) (A := A) (X := X) rfl
    (List.getLast_mem (T j).nonempty) ta (safe miss.2.2)
  have head := pathRoute (H j) le_rfl (safe miss.1.2.1)
  have tail := pathRoute (T j) le_rfl (safe miss.1.2.2)
  have col := pathRoute (Q.paths j) le (safe miss.1.1)
  rw [he] at head
  rw [te] at tail
  intro y hy
  have into := (g.2 _ rfl y hy).2.trans head
  have out := tail.trans (k.2 _ rfl y hy).1
  exact ⟨⟨col.trans out,into⟩,⟨out,into.trans col⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Marks
