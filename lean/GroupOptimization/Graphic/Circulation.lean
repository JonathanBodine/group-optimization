module

public import GroupOptimization.EP.GainGraph

/-!
# Partitioning unit arcs of a balanced directed graph

The arcs are distinct tokens. The resulting simple cycles partition
the tokens and may share vertices or project to the same original arc.
This is a mathematical argument for Paper II §9. No multiplicities
are expanded by the algorithm.
-/

@[expose] public section

namespace GroupOptimization.Graphic

open GainGraphs Finset

variable {V E G : Type*} [DecidableEq V] {D : GainMultidigraph V E G}

/-- One unit of net outflow at the first vertex and net inflow at
the second. -/
def unitNet (x y : V) : V → ℤ :=
  fun v ↦ (if x = v then 1 else 0) - (if y = v then 1 else 0)

def unitArc (D : GainMultidigraph V E G) (a : E) := unitNet (D.src a) (D.dst a)

theorem follows_net {x y : V} {l : List E} (hl : Follows D x l y) :
    (l.map (unitArc D)).sum = unitNet x y := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := hl
    ext i
    simp [unitNet]
  | cons e l ih =>
    obtain ⟨rfl, h⟩ := hl
    rw [List.map_cons, List.sum_cons, ih h]
    ext i
    simp only [Pi.add_apply, unitNet, unitArc]
    abel

theorem cycle_net (C : SimpleCycle D) : (C.arcs.map (unitArc D)).sum = 0 := by
  rw [follows_net C.follows, C.closed]
  ext i
  simp [unitNet]

section

variable {S : Finset E}

private theorem outgoing (h : ∑ a ∈ S, unitArc D a = 0) {e : E} (he : e ∈ S) :
    ∃ a ∈ S, D.src a = D.dst e := by
  by_contra! hn
  have hz := congrFun h (D.dst e)
  rw [Finset.sum_apply] at hz
  have neg : (∑ a ∈ S, ((if D.src a = D.dst e then (1 : ℤ) else 0) -
      (if D.dst a = D.dst e then 1 else 0))) < 0 := by
    apply sum_neg' _ ⟨e,he,by simp [hn e he]⟩
    intro a ha
    simp [hn a ha]
    split <;> norm_num
  exact neg.ne hz

omit [DecidableEq V] in
private theorem ends_cycle {x y : V} {l : List E} (hl : Follows D x l y)
    (hs : ∀ a ∈ l, a ∈ S) (hn : (l.map D.src).Nodup) (hy : y ∈ l.map D.src) :
    ∃ C : SimpleCycle D, ∀ a ∈ C.arcs, a ∈ S := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hb
  obtain ⟨w, _, hw⟩ := (follows_append ..).mp hl
  obtain rfl : D.src b = w := hw.1
  have nn := (List.nodup_append.mp (List.map_append .. ▸ hn)).2.1
  exact ⟨⟨⟨_,_,b::q, hw⟩,rfl, by simp,nn⟩,fun a h ↦ hs a (List.mem_append_right _ h)⟩

/-- Repeatedly extending a path gives a first repeated vertex. -/
theorem cycle_of_balance [Fintype V] (h : ∑ a ∈ S, unitArc D a = 0) (ne : S.Nonempty) :
    ∃ C : SimpleCycle D, ∀ a ∈ C.arcs, a ∈ S := by
  by_contra no
  have path (n : ℕ) : ∃ (x y : V) (l : List E), l.length = n ∧ Follows D x l y ∧
      (∀ a ∈ l, a ∈ S) ∧ (l.map D.src ++ [y]).Nodup ∧ ∃ b ∈ S, D.src b = y := by
    induction n with
    | zero =>
      obtain ⟨b,hb⟩ := ne
      exact ⟨D.src b,D.src b,[],rfl,rfl,by simp,by simp,b,hb,rfl⟩

    | succ n ih =>
      obtain ⟨x,y,l,rfl,hl,hs,hn,b,hb,rfl⟩ := ih
      have hw : Follows D x (l ++ [b]) (D.dst b) :=
        (follows_append ..).mpr ⟨_,hl,rfl,rfl⟩
      have hsub (a) (ha : a ∈ l ++ [b]) : a ∈ S :=
        (List.mem_append.mp ha).elim (hs a) fun h ↦ (List.mem_singleton.mp h).symm ▸ hb
      have ht : ((l ++ [b]).map D.src).Nodup := by simpa using hn
      refine ⟨_,_,_,by simp,hw,hsub,?_,outgoing h hb⟩
      have hn' : D.dst b ∉ (l ++ [b]).map D.src := fun hy ↦ no (ends_cycle hw hsub ht hy)
      exact List.nodup_append.mpr ⟨ht,by simp,fun a ha b hb he ↦
        hn' ((he.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
  obtain ⟨x,y,l,he,_,_,hn,_⟩ := path (Fintype.card V)
  have hc := hn.length_le_card
  simp [he] at hc

end
end GroupOptimization.Graphic
