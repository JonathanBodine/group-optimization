import GeneralDeltaIP.RuralArc.Results
import GeneralDeltaIP.RuralReserve.Results
import GeneralDeltaIP.RuralTwo.Results

/-! # A shortest open interval cannot skip another active rim vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem combine {u v : V} (l : Arc a b H A Z x y S) (r : Arc a b H A Z u v T)
    (meet : (S ∩ T).Nonempty) : Arc a b H A Z x u (S ∪ T) := by
  refine ⟨Set.union_subset l.1 r.1,l.2.1.merge r.2.1 meet,Or.inr ?_⟩
  obtain ⟨w,ws,wt⟩ := meet
  rcases l.2.2 with ⟨eq,_⟩ | ⟨⟨s,hs,ex⟩,_⟩
  · exact (Set.notMem_empty w (eq ▸ ws)).elim
  rcases r.2.2 with ⟨eq,_⟩ | ⟨⟨t,ht,eu⟩,_⟩
  · exact (Set.notMem_empty w (eq ▸ wt)).elim
  exact ⟨⟨s,Or.inl hs,ex⟩,⟨t,Or.inr ht,eu⟩⟩

def pathSet (x y : V) (S : Set V) := insert x (insert y S)

theorem pathInside (h : Arc a b H A Z x y S) (hx : x ∈ A) (hy : y ∈ A) :
    pathSet x y S ⊆ A :=
  Set.insert_subset hx (Set.insert_subset hy (h.1.trans Set.sdiff_subset))

theorem pathApart {u v : V} (l : Arc a b H A Z x y S) (r : Arc a b H A Z u v T)
    (xz : x ∈ Z) (yz : y ∈ Z) (uz : u ∈ Z) (vz : v ∈ Z)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (dis : Disjoint S T) : Disjoint (pathSet x y S) (pathSet u v T) := by
  apply Set.disjoint_left.mpr
  rintro _ (rfl | rfl | hs) (rfl | rfl | ht)
  · exact xu rfl
  · exact xv rfl
  · exact (r.1 ht).2 xz
  · exact yu rfl
  · exact yv rfl
  · exact (r.1 ht).2 yz
  · exact (l.1 hs).2 uz
  · exact (l.1 hs).2 vz
  exact Set.disjoint_left.mp dis hs ht

theorem consecutiveOf (extend : Extend) (usable : Usable) : Consecutive := by
  intro E V _ n a b H A p inj sub four flat live
  let arch := fun i j S ↦ Arc a b H A (Set.range p) (p i) (p j) S
  have start (i : Fin (n+1)) : ∃ j, i ≠ j ∧ ∃ S, arch i j S := by
    obtain ⟨_,⟨j,rfl⟩,ne,h⟩ := usable a b H A _ sub four _ (Set.mem_range_self i)
      (live _ (Set.mem_range_self i))
    exact ⟨j,fun eq ↦ ne (congrArg p eq.symm),h⟩
  let R (d : ℕ) := ∃ (i j : Fin (n+1)) (S : Set V), i < j ∧ arch i j S ∧ j.val - i.val = d
  have existsD : ∃ d, R d := by
    obtain ⟨j,ne,T,h⟩ := start 0
    exact ⟨_,0,j,T,lt_of_le_of_ne (Fin.zero_le j) ne,h,rfl⟩
  obtain ⟨i,j,S,ij,left,dist⟩ := Nat.find_spec existsD
  have shortest (u v : Fin (n+1)) (B : Set V) (lt : u < v) (hb : arch u v B) :
      j.val - i.val ≤ v.val - u.val := by
    rw [dist]
    exact Nat.find_min' existsD ⟨u,v,B,lt,hb,rfl⟩
  let t : Fin n := ⟨i.val,by omega⟩
  have ti : t.castSucc = i := rfl
  by_cases eq : t.succ = j
  · exact ⟨t,S,by rwa [ti,eq]⟩
  let k := t.succ
  have ik : i < k := by simp [k,t,Fin.lt_def]
  have kj : k < j := by
    have neq : i.val + 1 ≠ j.val := fun e ↦ eq (Fin.ext e)
    change i.val + 1 < j.val
    omega
  obtain ⟨l,ne,T,right⟩ := start k
  have side : l < i ∨ j < l := by
    rcases lt_or_gt_of_ne ne with kl | lk
    · have := shortest k l T kl right
      omega
    have := shortest l k T lk (extend _ _ _ _ _ _ _ T right).1
    omega
  have dis : Disjoint S T := by
    by_contra meet
    have := shortest i k _ ik (combine left right (Set.not_disjoint_iff.mp meet))
    omega
  have hit (j : Fin (n+1)) : p j ∈ Set.range p := Set.mem_range_self j
  have off := pathApart left right (hit i) (hit j) (hit k) (hit l)
    (inj.ne ik.ne) (inj.ne (by omega)) (inj.ne kj.ne') (inj.ne (by omega)) dis
  have lsub := pathInside left (sub (hit i)) (sub (hit j))
  have rsub := pathInside right (sub (hit k)) (sub (hit l))
  have lt := (extend _ _ _ _ _ _ _ _ left).2
  have rt := (extend _ _ _ _ _ _ _ _ right).2
  exfalso
  rcases side with before | after
  · exact flat _ rsub _ lsub rt lt off.symm l i k j before ik kj
      (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
  exact flat _ lsub _ rsub lt rt off i k j l ik kj after
    (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))

theorem consecutive : Consecutive := consecutiveOf extend usable

theorem exhaust : Exhaust := exhaustOf two

theorem expose : Expose := exposeOf two straight

end GroupOptimization.GeneralDeltaIP.Rural
