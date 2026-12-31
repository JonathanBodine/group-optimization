import GeneralDeltaIP.FlowEqualityGeometry.Stage
import GeneralDeltaIP.FlowEqualityGeometry.Rack

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

def Packet (f : I → Dart V) (γ : I → G) (x : V → ℤ) (P : I → Prop) :=
  ∃ T : Finset I, (∑ i ∈ T, Values f i) = x ∧ (∑ i ∈ T, γ i) = 0 ∧ ∀ i ∈ T, P i

namespace Packet

variable {P Q U : I → Prop} {s t : V → ℤ}

theorem mono (p : Packet f γ s P) (h : ∀ i, P i → Q i) : Packet f γ s Q := by
  obtain ⟨T,a,b,c⟩ := p
  exact ⟨T,a,b,fun i hi ↦ h i (c i hi)⟩

theorem add (p : Packet f γ s P) (q : Packet f γ t Q) (dis : ∀ i, P i → Q i → False)
    (le : ∀ i, P i → U i) (ge : ∀ i, Q i → U i) : Packet f γ (s+t) U := by
  obtain ⟨T,a,b,c⟩ := p
  obtain ⟨Z,d,e,m⟩ := q
  have sep : Disjoint T Z := disjoint_left.mpr fun i hi hj ↦ dis i (c _ hi) (m _ hj)
  exact ⟨T ∪ Z,by rw [sum_union sep,a,d],by rw [sum_union sep,b,e,zero_add],
    fun i hi ↦ (mem_union.mp hi).elim (fun h ↦ le _ (c _ h)) (fun h ↦ ge _ (m _ h))⟩

theorem none : Packet f γ 0 P := ⟨∅,by simp⟩

end Packet

variable {r c top bot z : ℕ} {wrap : Bool}

structure Window (M : Stage f γ R l r c wrap) (top bot z w : ℕ) : Prop where
  height : top + 1 < bot
  rows : bot < r
  cols : z+w ≤ c

namespace Window

variable {M : Stage f γ R l r c wrap} (W : Window M top bot z w)

def key (_ : Window M top bot z w) (i : ℕ) (j : Fin w) := M.root i (z+j.val)
def zone (_ : Window M top bot z w) :=
  {v | v ∈ R ∧ top ≤ M.row v ∧ M.row v ≤ bot ∧ z ≤ M.col v ∧ M.col v < z+w}
def bulk (W : Window M top bot z w) : Set V := {v |
  v ∈ W.zone ∧ top < M.row v ∧ (∀ j, v ≠ (W.key bot j).1) ∧
    ∃ (j k : Fin w) (x : State V) (a : G), x.1 = v ∧
      Trip f γ W.zone Set.univ (W.key top j) x a ∧
      Trip f γ W.zone Set.univ x (W.key bot k) (-a)}

def port (W : Window M top bot z w) : Terminals V w :=
  fun t ↦ if t.1 then W.key bot t.2 else mate (W.key top t.2)

def allowed (W : Window M top bot z w) (d : I) : Prop :=
  (f d).tail.1 ∈ R ∧ (f d).head.1 ∈ R ∧ ((f d).tail.1 ∈ W.bulk ∨ (f d).head.1 ∈ W.bulk)

def date (_ : Window M top bot z w) (d : I) := max (M.row (f d).tail.1) (M.row (f d).head.1)
def channel (_ : Window M top bot z w) (d : I) := M.col (f d).tail.1

theorem row {i : ℕ} (hi : i ≤ bot) (j : Fin w) : M.row (W.key i j).1 = i :=
  M.row_root _ _ (hi.trans_lt W.rows) ((Nat.add_lt_add_left j.isLt _).trans_le W.cols)
theorem col {i : ℕ} (hi : i ≤ bot) (j : Fin w) : M.col (W.key i j).1 = z+j.val :=
  M.col_root _ _ (hi.trans_lt W.rows) ((Nat.add_lt_add_left j.isLt _).trans_le W.cols)
theorem mem {i : ℕ} (lo : top ≤ i) (hi : i ≤ bot) (j : Fin w) : (W.key i j).1 ∈ W.zone :=
  ⟨M.mem _ _ (hi.trans_lt W.rows) ((Nat.add_lt_add_left j.isLt _).trans_le W.cols),
    by rw [W.row hi]; exact lo,by rw [W.row hi];exact hi,
    by rw [W.col hi];omega,by rw [W.col hi];omega⟩

theorem descend {i u : ℕ} (start : top ≤ i) (step : i ≤ u) (finish : u ≤ bot) (j : Fin w) :
    Trip f γ W.zone Set.univ (W.key i j) (W.key u j) 0 := by
  rcases step.eq_or_lt with rfl|h
  · exact .nil (W.mem start finish j)
  have hj := (Nat.add_lt_add_left j.isLt z).trans_le W.cols
  apply (M.path _ _ _ _ h (finish.trans_lt W.rows) hj hj).within
    (W.mem start (h.le.trans finish) j)
  rintro v ⟨mem,a,b,c,d⟩
  exact ⟨mem,by omega,by omega,by omega,by omega⟩

def channelUse (W : Window M top bot z w) (i : ℕ) (j k : Fin w) (d : I) : Prop :=
  W.allowed d ∧ W.date d = i+1 ∧ z+min j.val k.val ≤ W.channel d ∧ W.channel d ≤ z+max j.val k.val

theorem one {i : ℕ} (lo : top ≤ i) (hi : i < bot) (j k : Fin w)
    (last : i+1 = bot → j = k) :
    Packet f γ (atom (W.key i j) - atom (W.key (i+1) k)) (W.channelUse i j k) := by
  let A := slice R M.row M.col i (i+1) (z+j.val) (z+k.val)
  let B := insert (W.key i j).1 A
  have range {v : V} (hv : v ∈ B) :
      v ∈ W.zone ∧ i ≤ M.row v ∧ M.row v ≤ i+1 ∧
        z+min j.val k.val ≤ M.col v ∧ M.col v ≤ z+max j.val k.val := by
    rcases hv with eq|⟨a,b,c,d,e⟩
    · rw [eq]
      refine ⟨W.mem lo hi.le _,?_⟩
      rw [W.row hi.le,W.col hi.le];omega
    exact ⟨⟨a,by omega,by omega,by omega,by omega⟩,by omega⟩
  have sub : B ⊆ W.zone := fun _ hv ↦ (range hv).1
  have path : Track f γ A (W.key i j) (W.key (i+1) k) 0 :=
    M.path i (i+1) _ _ (by omega) (Nat.lt_of_le_of_lt hi W.rows)
      ((Nat.add_lt_add_left j.isLt _).trans_le W.cols)
      ((Nat.add_lt_add_left k.isLt _).trans_le W.cols)
  obtain ⟨T,sum,gain,prop⟩ := path.word
  refine ⟨T,sum,gain,fun d hd ↦ ?_⟩
  obtain ⟨u,v,a,b,go,used,p,q,price⟩ := prop _ hd
  have pu := (W.descend le_rfl lo hi.le j).trans (p.mono sub le_rfl)
  have qv := (q.mono sub le_rfl).trans (W.descend (by omega) (by omega : i+1 ≤ bot) le_rfl k)
  have st := Trip.single (γ := γ) (x := u) (y := v) pu.last qv.first (Set.mem_univ _) go
  obtain ⟨hu,ru,su,lu,cu⟩ := range p.last
  obtain ⟨hv,rv,sv,lv,cv⟩ := range q.first
  have rv' : M.row v.1 = i+1 := Nat.le_antisymm sv used.2.1
  have touched : u.1 ∈ W.bulk ∨ v.1 ∈ W.bulk := by
    by_cases exit : ∃ d, v.1 = (W.key bot d).1
    · obtain ⟨d,eq⟩ := exit
      have endRow : i+1 = bot := rv'.symm.trans ((congrArg M.row eq).trans (W.row le_rfl _))
      have same := last endRow
      subst k
      have diff : u.1 ≠ v.1 := by
        rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (f _).diff
        exact (f _).diff.symm
      left
      refine ⟨hu,by have := W.height;omega,?_,j,j,u,_,rfl,pu,?_⟩
      · intro e h
        have r := (congrArg M.col h).trans (W.col le_rfl e)
        have s := (congrArg M.col eq).trans (W.col le_rfl d)
        have ne : e = d := Fin.ext (by omega)
        exact diff (h.trans (ne.symm ▸ eq.symm))
      convert st.trans qv using 1
      rw [zero_add,add_zero]
      exact (eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact price)).symm
    right
    refine ⟨hv,by omega,fun d h ↦ exit ⟨d,h⟩,j,k,v,_,rfl,pu.trans st,?_⟩
    convert qv using 1
    rw [zero_add,add_zero]
    exact (eq_neg_of_add_eq_zero_right price).symm
  unfold channelUse allowed date channel
  rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨hu.1,hv.1,touched⟩,max_eq_right (by omega) |>.trans rv',lu,cu⟩
  exact ⟨⟨hv.1,hu.1,touched.symm⟩,max_eq_left (su.trans rv'.ge) |>.trans rv',lv,cv⟩

end Window

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
