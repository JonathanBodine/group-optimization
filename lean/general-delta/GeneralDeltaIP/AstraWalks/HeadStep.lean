import GeneralDeltaIP.AstraWalks.Stripe

/-! # Every surviving transition preserves the head orientation -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable [Fintype I] [Fintype P] {d : Bool}

theorem earlier (a : head f p side d X x) (u : spot f p (mate x) = some s) :
    ∃ y, head f p side d X y ∧ spot f p y = some (mate s) := by
  cases a with
  | start m _ =>
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    simp [source,mate,spot] at u
  | step a e _ =>
    obtain ⟨t,m,n⟩ := e
    obtain rfl : t = s := Option.some.inj (n.symm.trans u)
    exact ⟨_,a,m⟩

theorem head_step (h : separated f p side d X) (e : (steps f p).Adj x y)
    (a : x.1 ∉ dropSet f p side d X) (b : y.1 ∉ dropSet f p side d X) :
    head f p side d X x ↔ head f p side d X y := by
  constructor
  · intro k
    have m : ¬ through f p X y.1 := (allowed b).elim safe_of (fun r ↦ safe_of (x := mate y) r)
    exact .step k e (fun t ↦ m (mem_filter.mp t).2)
  intro u
  rcases allowed a with r|r
  · exact r
  obtain ⟨s,m,n⟩ := e
  obtain ⟨z,v,t⟩ := earlier u n
  obtain ⟨w,l,o⟩ := earlier r (s := mate s) (by rwa [mate_twice])
  have q : (steps f p).Adj z (mate w) := ⟨s,t,by simpa only [mate_twice] using o⟩
  exact (only_head h l (.step v q (fun k ↦ safe_of l (mem_filter.mp k).2))).elim

theorem same_side {u : P} (h : separated f p side d X)
    (a : Access (steps f p) {source u} (both (dropSet f p side d X)) x) :
    side u = d ↔ head f p side d X x := by
  induction a with
  | start m n =>
    obtain rfl := mem_singleton.mp m
    have s : ¬ through f p X (.inr u) :=
      (allowed (x := source u) (mt in_both.mpr n)).elim safe_of (fun r ↦ safe_of (x := mate (source u)) r)
    exact ⟨fun b ↦ side_source b s,source_side⟩
  | step p e m ih =>
    exact ih.trans (head_step h e (mt in_both.mpr p.out) (mt in_both.mpr m))

theorem no_diagonal (h : separated f p side d X)
    (e : side i = side j)
    (a : Access (steps f p) {source i} (both (dropSet f p side d X)) (leaf j)) : False := by
  by_cases b : side j = d
  · exact h j b ((same_side h a).mp (e.trans b))
  have v := (allowed (x := leaf j) (mt in_both.mpr a.out)).resolve_right
    (fun k ↦ b (source_side (i := j) k))
  exact b (e.symm.trans ((same_side h a).mpr v))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports