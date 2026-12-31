import GeneralDeltaChallenges.RuralPeel
import GeneralDeltaIP.RuralFork.Results

/-! # A cross with three ends on the exposed path gives a fork -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph

variable {E V I : Type} {a b : E → V} {H : Set E} {A Z S : Set V}
    {p : I → V} {x y : V}

private theorem unshed (edge : Adj a b (shed a b H p) x y) : Adj a b H x y := by
  obtain ⟨e,h,join⟩ := edge
  exact ⟨e,h.1,join⟩

private theorem internal (arc : Arc a b (shed a b H p) A Z x y S)
    (hx : x ∈ Set.range p) (hy : y ∈ Set.range p) :
    S.Nonempty ∧ hits a b H S x ∧ hits a b H S y := by
  rcases arc.2.2 with ⟨_,e,he,join⟩ | ⟨⟨u,hu,left⟩,v,hv,right⟩
  · apply False.elim
    rcases join with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he.2.elim (fun h ↦ h hx) (fun h ↦ h hy)
    exact he.2.elim (fun h ↦ h hy) (fun h ↦ h hx)
  exact ⟨⟨u,hu⟩,⟨u,hu,unshed left⟩,v,hv,unshed right⟩

private theorem withEnd (arc : Arc a b (shed a b H p) A Z x y S) :
    Tied a b H (insert y S) ∧ hits a b H (insert y S) x := by
  rcases arc.2.2 with ⟨rfl,edge⟩ | ⟨⟨u,hu,left⟩,v,hv,right⟩
  · refine ⟨?_,y,Set.mem_insert _ _,(unshed edge).flip⟩
    rw [show insert y (∅ : Set V) = {y} by ext; simp]
    rintro _ _ _ rfl _ rfl
    rfl
  exact ⟨(arc.2.1.more (fun _ h ↦ h.1)).adjoin hv (unshed right),u,Or.inr hu,unshed left⟩

theorem inner : Inner := by
  intro E V m n a b H A p w inj inside feeds i j k l ij jk kl small f cross
  let u : Fin (m+2) := ⟨i.val,by omega⟩
  let v : Fin (m+2) := ⟨j.val,by omega⟩
  let z : Fin (m+2) := ⟨k.val,small⟩
  have uv : u < v := ij
  have vz : v < z := jk
  have left (r : Fin (m+2)) : f (r.castAdd n) = p r := Fin.append_left ..
  have pr : Set.range p ⊆ Set.range f := by
    rintro _ ⟨r,rfl⟩
    exact ⟨_,left r⟩
  change RimCross a b (shed a b H p) A f (f (u.castAdd n)) (f (v.castAdd n))
    (f (z.castAdd n)) (f l) at cross
  rw [left,left,left] at cross
  obtain ⟨S,T,dis,first,second⟩ := cross
  have ds : S ⊆ A \ Set.range p := fun _ h ↦ ⟨(first.1 h).1,fun e ↦ (first.1 h).2 (pr e)⟩
  have dt : T ⊆ A \ Set.range p := fun _ h ↦ ⟨(second.1 h).1,fun e ↦ (second.1 h).2 (pr e)⟩
  have ts : Tied a b H S := first.2.1.more (fun _ h ↦ h.1)
  obtain ⟨liveS,hu,hz⟩ := internal first (Set.mem_range_self u) (Set.mem_range_self z)
  cases l using Fin.addCases with
  | left r =>
    rw [left] at second
    have tt : Tied a b H T := second.2.1.more (fun _ h ↦ h.1)
    obtain ⟨liveT,hv,hr⟩ := internal second (Set.mem_range_self v) (Set.mem_range_self r)
    rcases oneExit a b H _ _ S T feeds ds dt liveS liveT ts tt dis with
      ⟨R,sub,small,conn,exit⟩ | ⟨R,sub,small,conn,exit⟩
    · obtain ⟨c,hc,adj⟩ := hz
      exact ⟨v,z,r,T,R,vz,kl,dt,fun _ h ↦ (small h).1,
        Set.disjoint_right.mpr (fun _ h ↦ (small h).2),tt,conn,hv,hr,⟨c,sub hc,adj⟩,exit⟩
    obtain ⟨c,hc,adj⟩ := hv
    exact ⟨u,v,z,S,R,uv,vz,ds,fun _ h ↦ (small h).1,
      Set.disjoint_right.mpr (fun _ h ↦ (small h).2),ts,conn,hu,hz,⟨c,sub hc,adj⟩,exit⟩
  | right r =>
    have last : f (r.natAdd (m+2)) = w r := Fin.append_right ..
    rw [last] at second
    have out : w r ∉ Set.range p := by
      rintro ⟨d,eq⟩
      have impossible : d.val = m+2+r.val :=
        congrArg Fin.val (inj ((left d).trans (eq.trans last.symm)))
      omega
    have off : w r ∉ S := fun h ↦ (first.1 h).2 ⟨_,last⟩
    obtain ⟨conn,hv⟩ := withEnd second
    refine ⟨u,v,z,S,insert (w r) T,uv,vz,ds,
      Set.insert_subset ⟨inside (Set.mem_range_self _),out⟩ dt,?_,ts,conn,hu,hz,hv,
      w r,Set.mem_insert _ _,Set.mem_range_self r⟩
    exact Set.disjoint_left.mpr fun _ h e ↦ e.elim (fun eq ↦ off (eq ▸ h))
      (Set.disjoint_left.mp dis h)

end GroupOptimization.GeneralDeltaIP.Rural
