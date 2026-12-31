import GeneralDeltaIP.FlowEquality.Dom
import GeneralDeltaIP.FlowEquality.MinorBase
import GeneralDeltaIP.CriticalLift.Sites

/-! # Obstruction arms and the first uncharged contact -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X : Finset V} {S W : Finset (State V)}
  {w x y : State V}

def regions (f : I → Dart V) (S : Finset (State V)) (X : Finset V) (w : State V) :=
  Dom (directed f) S (both X) w

def meetsOpposite (f : I → Dart V) (S : Finset (State V)) (X : Finset V)
    (A : Finset (State V)) (b : State V) :=
  ∃ u ∈ A, regions f S X b (mate u)

structure Arm (f : I → Dart V) (S : Finset (State V)) (X : Finset V)
    (W : Finset (State V)) (w x : State V) (A : Finset (State V)) : Prop where
  dom : ∀ u ∈ A, regions f S X w u
  path : ∃ k, (lift (Set.range f)).Walk A k x w
  blocked : ∀ b, mate b ∉ A → meetsOpposite f S X A b →
    ¬ Access (directed f) S (insert b (both X)) (mate x)
  unique : ∀ b ∈ topDom (directed f) S (both X) W,
    ∀ c ∈ topDom (directed f) S (both X) W, mate b ∉ A → mate c ∉ A →
    meetsOpposite f S X A b → meetsOpposite f S X A c → b = c

private theorem base_arm (h : regions f S X w w) :
    Arm f S X W w w {w} := by
  refine ⟨fun u m ↦ (mem_singleton.mp m).symm ▸ h,
    ⟨0,.here (mem_singleton_self _)⟩,?_,?_⟩
  · rintro b _ ⟨u,m,r⟩
    rw [mem_singleton.mp m] at r
    exact r.2
  rintro b mb c mc _ _ ⟨u,m,r⟩ ⟨v,n,t⟩
  rw [mem_singleton.mp m] at r
  rw [mem_singleton.mp n] at t
  exact topDom_unique mb mc r t

private theorem extend_arm {A} (h : Arm f S X W w x A)
    (hy : regions f S X w y) (e : (directed f).Adj x y) :
    Arm f S X W w y (insert y A) := by
  obtain ⟨k,p⟩ := h.path
  have backward (b) (no : mate b ∉ A)
      (contact : meetsOpposite f S X A b) :
      ¬Access (directed f) S (insert b (both X)) (mate y) := by
    intro a
    apply h.blocked b no contact
    refine .step a ((shows f).2 e) ?_
    intro m
    rcases mem_insert.mp m with eq|hit
    · exact no (by rw [← eq,mate_twice]; exact p.left)
    exact (h.dom _ p.left).1.out (in_both.mpr ((in_both (x := mate x)).mp hit))
  refine ⟨?_,⟨k+1,.step (mem_insert_self ..) ((lift _).symm (lift_edge e))
    (p.mono (subset_insert ..))⟩,?_,?_⟩
  · intro u m
    rcases mem_insert.mp m with rfl|m
    · exact hy
    exact h.dom _ m
  · rintro b no ⟨u,m,r⟩
    rcases mem_insert.mp m with rfl|m
    · exact r.2
    exact backward b (mt mem_insert_of_mem no) ⟨u,m,r⟩
  rintro b mb c mc nb nc ⟨u,m,r⟩ ⟨v,n,t⟩
  have no : mate b ∉ A := mt mem_insert_of_mem nb
  have none : mate c ∉ A := mt mem_insert_of_mem nc
  rcases mem_insert.mp m with rfl|mu <;> rcases mem_insert.mp n with rfl|nv
  · exact topDom_unique mb mc r t
  · exact topDom_unique mb mc r ⟨r.1,backward c none ⟨_,nv,t⟩⟩
  · exact topDom_unique mb mc ⟨t.1,backward b no ⟨_,mu,r⟩⟩ t
  exact h.unique _ mb _ mc no none ⟨u,mu,r⟩ ⟨v,nv,t⟩

theorem arm (W : Finset (State V)) (h : regions f S X w x) :
    ∃ A, Arm f S X W w x A := by
  have p := h.1
  induction p with
  | @start x s out =>
    by_cases eq : x = w
    · subst x; exact ⟨_,base_arm h⟩
    exact (h.2 (.start s (by simp [eq,out]))).elim
  | @step x y p e _ ih =>
    by_cases eq : y = w
    · subst y; exact ⟨_,base_arm h⟩
    obtain ⟨A,hA⟩ := ih (Dom.prev h p e eq)
    exact ⟨_,extend_arm hA h e⟩

theorem obstruction {A B} (a : Arm f S X W w x A) (b : Arm f S X W w y B)
    (edge : Edge (directed f) x y) : Negative f (sites (A ∪ B)) := by
  let R := sites (A ∪ B)
  obtain ⟨_,p⟩ := a.path
  obtain ⟨_,q⟩ := b.path
  have left := p.mono (subset_union_left.trans (both_sites (A ∪ B)))
  have right := (q.mono (subset_union_right.trans (both_sites (A ∪ B)))).flip
    (both_stable f R)
  change (lift (Set.range f)).Walk (both R) _ (mate y) (mate w) at right
  rcases edge with rfl|edge
  · rw [mate_twice] at right
    exact ⟨_,w,mate_distinct _,_,le_rfl,left.symm.trans right⟩
  exact ⟨_,w,mate_distinct _,_,le_rfl,left.symm.trans (.step left.left (lift_edge edge) right)⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
