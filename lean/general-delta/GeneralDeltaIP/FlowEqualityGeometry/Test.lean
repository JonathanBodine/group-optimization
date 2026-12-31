import GeneralDeltaIP.FlowEqualityGeometry.Rack

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

def read (d : Bool) (x : State V) := if d then x else mate x

@[simp] theorem read_true (x : State V) : read true x = x := rfl
@[simp] theorem read_false (x : State V) : read false x = mate x := rfl
@[simp] theorem read_not (d : Bool) (x : State V) : read (!d) (mate x) = read d x := by
  cases d <;> simp [mate_twice]

def value (g : G) (d : Bool) (a : G) := if d then a else g - a

namespace Rack

variable (M : Rack f γ R h l t) (i : Fin t) (X : Finset V)

/-- Information on one surviving switch, retaining its far endpoint for extensions. -/
def Entry (d : Bool) (g : G) : Prop :=
  ∃ j k, k ∉ M.miss X ∧
    Trip f γ (M.around i X) Set.univ (M.port i (d,j)) (mate (M.pole k d)) g

def Exposed (d : Bool) (x : State V) (a : G) : Prop :=
  ∀ k, k ∉ M.miss X → Access f γ (M.around i X) (M.pole k) (read d x) a

structure Test (H D : AddSubgroup G) (g k : G) : Prop where
  proper : ¬ H ≤ D
  aa : M.Entry i X true g
  bb : M.Entry i X false k
  ab : ∀ a, Out f γ R (M.bulk i) (M.port i) X true false a → a ∈ D
  pair : ∀ a b, Out f γ R (M.bulk i) (M.port i) X true true a →
    Out f γ R (M.bulk i) (M.port i) X false false b → a+b ∈ D

variable {M i X} {d e : Bool} {g k c : G} {H D : AddSubgroup G}

theorem entry (sz : X.card ≤ l) (turn : M.Turns i X d) : ∃ a, M.Entry i X d a := by
  obtain ⟨j,hj,k,hk,path⟩ := turn
  obtain ⟨g,u⟩ := Trip.exists_gain γ path
  obtain ⟨s,hs⟩ := M.exit i X sz j hj d
  exact ⟨_,s,k,hk,hs.trans u⟩

theorem Entry.out (u : M.Entry i X d g) (sz : X.card ≤ l) :
    Out f γ R (M.bulk i) (M.port i) X d d g := by
  obtain ⟨s,k,hk,p⟩ := u
  obtain ⟨j,h⟩ := M.exit i X sz k hk d
  exact ⟨s,j,by simpa [around] using p.trans h.flip⟩

private theorem through (u : M.Entry i X d g) (v : M.Entry i X e k)
    (left : ∀ j, j ∉ M.miss X → Trip f γ (M.around i X) Set.univ (mate (M.pole j d)) x a)
    (right : ∀ j, j ∉ M.miss X → Trip f γ (M.around i X) Set.univ y (M.pole j e) b)
    (middle : Trip f γ (M.around i X) Set.univ x y c) :
    Out f γ R (M.bulk i) (M.port i) X d e (g+a+c+(b+k)) := by
  obtain ⟨s,j,hj,p⟩ := u
  obtain ⟨t,l,hl,q⟩ := v
  have r := q.flip
  rw [mate_twice] at r
  exact ⟨s,t,((p.trans (left _ hj)).trans middle).trans ((right _ hl).trans r)⟩

private theorem Exposed.flip (h : M.Exposed i X d x a) :
    M.Exposed i X (!d) (mate x) a := by
  intro j hj
  rw [read_not]
  exact h j hj

theorem score (u : M.Test i X H D g k) (sz : X.card ≤ l)
    (hx : M.Exposed i X d x a) (hy : M.Exposed i X e y b)
    (path : Trip f γ (M.around i X) Set.univ x y c) :
    value g d a + c - value g e b ∈ D := by
  have aa := u.aa.out sz
  have bb := u.bb.out sz
  have eq := u.pair g k aa bb
  cases d <;> cases e <;> simp only [value, Bool.false_eq_true, ite_false, ite_true]
  · have h := through u.aa u.bb (fun j hj ↦ by simpa only [read_false,mate_twice] using (hx j hj).2.flip)
      (fun j hj ↦ by simpa only [read_false,mate_twice] using (hy j hj).1.flip) path
    convert D.sub_mem (u.ab _ h) eq using 1
    abel
  · have h := through u.aa u.aa (fun j hj ↦ by simpa only [read_false,mate_twice] using (hx j hj).2.flip)
      (fun j hj ↦ (hy j hj).2) path
    convert D.sub_mem (u.pair _ _ h bb) eq using 1
    abel
  · have h := through u.bb u.bb (fun j hj ↦ (hx j hj).1)
      (fun j hj ↦ by simpa only [read_false,mate_twice] using (hy j hj).1.flip) path
    convert D.sub_mem (D.sub_mem (u.pair _ _ aa h) eq) eq using 1
    abel
  · have h := through u.aa u.bb (fun j hj ↦ (hy j hj).2.flip)
      (fun j hj ↦ by simpa only [mate_twice,read_true] using (hx j hj).1.flip) path.flip
    convert D.sub_mem (u.ab _ h) eq using 1
    abel

private theorem climb (wrap : M.Wrap) (sz : X.card ≤ l)
    {n' : Fin M.n} (u : M.Exposed i X d x a) (hk : n' ∉ M.miss X) :
    Connect f (M.around i X) (M.pole n' d) x := by
  apply (wrap i X sz n' hk d).trans
  cases d
  · simpa only [read_false,mate_twice,Bool.not_false] using (u n' hk).2.connect.flip
  exact (u n' hk).1.connect

theorem rigid (wrap : M.Wrap) (sz : X.card ≤ l) (fail : ¬ M.Turns i X d)
    (hx : M.Exposed i X d x a) (hy : M.Exposed i X e y b)
    (path : Trip f γ (M.around i X) Set.univ x y c) : e = d := by
  by_contra ne
  have eq : (!e) = d := by cases e <;> cases d <;> simp_all
  have ry := hy.flip
  rw [eq] at ry
  obtain ⟨j,hj⟩ := M.clean X sz
  apply fail
  have rev := (climb wrap sz ry hj).flip
  rw [mate_twice] at rev
  exact ⟨j,hj,j,hj,((climb wrap sz hx hj).trans path.connect).trans rev⟩

end Rack

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
