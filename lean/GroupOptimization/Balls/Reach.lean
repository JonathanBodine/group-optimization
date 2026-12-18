import GroupOptimization.Toll.Length

/-!
# Short paths and two-ball consistency

Paper II, Lemma 9.5 (Cover by pairs of balls) and Appendix F.2. Work modulo a
specified subgroup, but keep gains and switches in the original group.
Distances use only arcs of the given graph.
-/

namespace GroupOptimization.Balls

open GainGraphs WallAccess Finset
open scoped Classical

def δ : ℚ := 1 / 16

theorem positive : 0 < δ := by norm_num [δ]

variable {V E G : Type*} [AddCommGroup G]
    {D : GainMultidigraph V E G} {d : E → ℚ} {L : AddSubgroup G}
    {u v w : V} {t s : ℚ} {g h : G}

def Route (D : GainMultidigraph V E G) (d : E → ℚ) (u v : V) (t : ℚ) (g : G) :=
  ∃ xs, Follows D u xs v ∧ (xs.map d).sum ≤ t ∧ (xs.map D.gain).sum = g

def Reach (D : GainMultidigraph V E G) (d : E → ℚ) (u v : V) (t : ℚ) :=
  ∃ g, Route D d u v t g

theorem Route.nil (u : V) : Route D d u u 0 0 := ⟨[],rfl,le_rfl,rfl⟩

theorem Route.edge (a : E) : Route D d (D.tail a) (D.head a) (d a) (D.gain a) :=
  ⟨[a],⟨rfl,rfl⟩,by simp,by simp⟩

theorem Route.mono (p : Route D d u v t g) (le : t ≤ s) : Route D d u v s g := by
  obtain ⟨xs,hx,hc,hg⟩ := p
  exact ⟨xs,hx,hc.trans le,hg⟩

theorem Route.add (p : Route D d u v t g) (q : Route D d v w s h) :
    Route D d u w (t+s) (g+h) := by
  obtain ⟨xs,hx,hc,hg⟩ := p
  obtain ⟨ys,hy,hb,hh⟩ := q
  exact ⟨xs ++ ys,(follows_append _ _).mpr ⟨v,hx,hy⟩,
    by simpa only [List.map_append,List.sum_append] using add_le_add hc hb, by simp [hg,hh]⟩

theorem Reach.nil (u : V) : Reach D d u u 0 := ⟨0,Route.nil u⟩

theorem Reach.edge (a : E) : Reach D d (D.tail a) (D.head a) (d a) :=
  ⟨_,Route.edge a⟩

theorem Reach.mono (p : Reach D d u v t) (le : t ≤ s) : Reach D d u v s :=
  p.imp fun _ a ↦ a.mono le

theorem Reach.add (p : Reach D d u v t) (q : Reach D d v w s) : Reach D d u w (t+s) := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact ⟨_, p.add q⟩

variable [Fintype V]

noncomputable def area (D : GainMultidigraph V E G) (d : E → ℚ) (u v : V) : Finset V :=
  univ.filter fun x ↦ Reach D d u x (2*δ) ∧ Reach D d x v (2*δ)

@[simp] theorem mem_area {x : V} :
    x ∈ area D d u v ↔ Reach D d u x (2*δ) ∧ Reach D d x v (2*δ) := by simp [area]

theorem Reach.nonempty (p : Reach D d u v δ) : (area D d u v).Nonempty :=
  ⟨u,mem_area.mpr ⟨(Reach.nil _).mono (by linarith [positive]),p.mono (by linarith [positive])⟩⟩

end GroupOptimization.Balls
