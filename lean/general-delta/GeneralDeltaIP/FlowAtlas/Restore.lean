import GeneralDeltaIP.FlowAtlas.Transport

/-! # Pulling back plans from the quotient graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

variable (R : J.Roots (Fin m)) (H : AddSubgroup G)
  (y : Gain.Price (number n).n) (p : Orders.Plan (number n).n (G ⧸ H))

def liftSet (X : Finset (Id n)) := X.map (number n).e.toEmbedding

@[simp] theorem mem_lift {v : State (Fin n)} {X : Finset (Id n)} :
    v ∈ liftSet X ↔ (number n).e.symm v ∈ X := by
  simp [liftSet]

@[simp] theorem lift_empty : liftSet (n := n) ∅ = ∅ := by simp [liftSet]

@[simp] theorem lift_univ : liftSet (n := n) univ = univ := by ext; simp

def toll (k : Id n) := |(y.num k : ℚ) / y.den|

def restore : Atlas n G where
  y v := toll y ((number n).e.symm v)
  count := p.count
  state k := liftSet (p.state k)
  close v := liftSet (p.close ((number n).e.symm v))
  tag v u := (p.tag ((number n).e.symm v) ((number n).e.symm u)).out

theorem liftEdge {X Y} (h : p.Edge X Y) :
    (restore H y p).Edge (liftSet X) (liftSet Y) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨sub,ne⟩,j,hj⟩ := h
  refine ⟨⟨a,congrArg liftSet ha⟩,⟨b,congrArg liftSet hb⟩,⟨?_,?_⟩, (number n).e j,?_⟩
  · exact fun _ h ↦ mem_lift.mpr (sub (mem_lift.mp h))
  · intro e
    exact ne fun u hu ↦ by simpa using e (show (number n).e u ∈ liftSet X by simpa)
  intro v hv
  simp only [restore,mem_lift,Equiv.symm_apply_apply]
  exact hj (by simpa using hv)

theorem hit_eq (W : List (Walk R.graph)) (X : Finset (Id J.n)) :
    hits R.graph W (liftSet X) = Orders.hits (graph R H) (W.map (up R H)) X := by
  have aux (l : List (State (Fin m))) :
      (l.filter fun j ↦ decide (crosses R.graph (liftSet X) j)).length =
        ((l.map (number m).e.symm).filter fun j ↦ decide (Orders.crosses (graph R H) X j)).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.filter_cons,Orders.crosses,crosses,mem_lift,
        graph,start,stop,Equiv.apply_symm_apply] at *
      split <;> simp only [List.length_cons,ih]
  have he : (W.map (up R H)).flatMap Walk.arcs =
      (W.flatMap Walk.arcs).map (number m).e.symm := by
    induction W <;> simp_all only [List.flatMap_nil,List.map_nil,List.map_cons,List.flatMap_cons,
      List.map_append,up]
  rw [hits,Orders.hits,he]
  exact aux _

theorem liftCover {M B : ℕ} (y : Gain.Price (number J.n).n)
    (p : Orders.Plan (number J.n).n (G ⧸ H)) (w : State (Fin m) → ℚ)
    (h : p.Covers (graph R H) (fun k ↦ w ((number m).e k)) M B) :
    (restore H y p).Covers R.graph w M B := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩,pass⟩ := h
  refine ⟨⟨j,by simp [restore,hj]⟩,⟨k,by simp [restore,hk]⟩,?_⟩
  intro W len cost
  have eq : ((W.map (up R H)).flatMap Walk.arcs).map (fun k ↦ w ((number m).e k)) =
      (W.flatMap Walk.arcs).map w := by
    clear cost len
    induction W with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.flatMap_cons,List.map_append]
      rw [ih]
      simp [up,List.map_map,Function.comp_def]
  have chain := pass (W.map (up R H)) (by simpa) (by rwa [eq])
  have go {X Y} (c : Relation.ReflTransGen
      (fun U V ↦ p.Edge U V ∧ Orders.hits (graph R H) (W.map (up R H)) U ≤ B) X Y) :
      Relation.ReflTransGen (fun U V ↦ (restore H y p).Edge U V ∧ hits R.graph W U ≤ B)
        (liftSet X) (liftSet Y) := by
    induction c with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih ⟨liftEdge H y p h.1,(hit_eq R H W _).le.trans h.2⟩
  simpa using go chain

theorem four (f : Id m → ℚ) (l : List (Id m)) :
    (l.map fun j ↦ 4 * f j).sum = 4 * (l.map f).sum := by
  induction l <;> simp_all [mul_add]

theorem liftRoute (y : Gain.Price (number J.n).n)
    (p : Orders.Plan (number J.n).n (G ⧸ H)) (w : State (Fin m) → ℚ)
    (h : p.Routed (graph R H) (fun k ↦ 4 * w ((number m).e k))) :
    (restore H y p).Routed R.graph w H := by
  intro u v mem
  obtain ⟨a,b,as',af,bs,bf,la,lb,ga⟩ := h _ _ (mem_lift.mp mem)
  have aux (z : Walk (graph R H))
      (le : (z.arcs.map fun k ↦ 4 * w ((number m).e k)).sum ≤ 1/4) :
      ((down R H z).arcs.map w).sum ≤ 1/16 := by
    rw [four (fun k ↦ w ((number m).e k))] at le
    simp only [down,List.map_map,Function.comp_def]
    linarith
  refine ⟨down R H a, down R H b,?_,?_,?_,?_,aux _ la,aux _ lb,?_⟩
  · simp [down,as']
  · simp [down,af]
  · simp [down,bs]
  · simp [down,bf]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' H _ = 0
  rw [map_sub,downGain,ga,sub_eq_zero]
  exact (Quotient.out_eq _).symm

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
