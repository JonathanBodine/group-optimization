import GeneralDeltaIP.FlowEqualityGeometry.Stub

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Stub

variable {u : Terminals V w} {H : AddSubgroup G}

private theorem splitSum {D J B : Type} [AddCommMonoid B] (S : Finset (D ⊕ J))
    (f : D ⊕ J → B) :
    ∑ a ∈ S, f a = (∑ a ∈ S.toLeft, f (.inl a)) + ∑ c ∈ S.toRight, f (.inr c) := by
  have eq : S.toLeft.disjSum S.toRight = S := by
    ext x
    cases x <;> simp
  exact (congrArg (fun T ↦ ∑ a ∈ T, f a) eq.symm).trans (sum_disjSum _ _ _)

theorem realize (link : Protected f γ R A u h)
    (word : OpenWord (arc f R A u) (label f R A γ) (leaves V w) h a) :
    Realized f γ R a := by
  obtain ⟨S,P,eq,size,bal,cost⟩ := word
  rw [splitSum] at bal cost
  have same : S.toRight = P := by
    ext j
    have q := congrFun bal (Sum.inr j)
    simp [Values,Dart.val,atom,arc,old,leaves,sgn] at q
    simp only [mem_toRight]
    split_ifs at q <;> simp_all only [zero_ne_one,one_ne_zero]
  rw [same] at bal
  obtain ⟨T,net,zero,under⟩ := link P eq size
  have dis : Disjoint (S.toLeft.image Subtype.val) T := by
    apply disjoint_left.mpr
    intro i hi ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (under j ht).2.2.elim j.property.2.2.1 j.property.2.2.2
  refine ⟨S.toLeft.image Subtype.val ∪ T,?_,?_,?_⟩
  · rw [sum_union dis,sum_image (fun _ _ _ _ eq ↦ Subtype.ext eq),net]
    funext v
    have q := congrFun bal (Sum.inl v)
    simpa [sum_apply,Values,Dart.val,atom,arc,old,leaves,sub_eq_add_neg] using q
  · rw [sum_union dis,sum_image (fun _ _ _ _ eq ↦ Subtype.ext eq),zero,add_zero]
    simpa [label] using cost
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨j.property.1,j.property.2.1⟩
  exact ⟨(under i hi).1,(under i hi).2.1⟩

def lower (u : Terminals V w) : Site V w → V := Sum.elim id (fun i ↦ (u i).1)

variable {Z : Finset (Site V w)}

private theorem liftTrip [Fintype V]
    (t : Trip f γ (outside R A (Z.image (lower u))) Set.univ x y a) :
    Trip (arc f R A u) (label f R A γ) (↑Zᶜ) Set.univ (old x) (old y) a := by
  have safe {x : State V} (hx : x.1 ∈ outside R A (Z.image (lower u))) :
      (old (w := w) x).1 ∈ (↑Zᶜ : Set _) :=
    mem_compl.mpr fun h ↦ (mem_sdiff.mp hx.1).2 (mem_image_of_mem (lower u) h)
  induction t with
  | nil hx => exact .nil (safe hx)
  | @head x y z g hx i _ e t ih =>
    have hy := t.first
    have valid : (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R ∧ (f i).tail.1 ∉ A ∧ (f i).head.1 ∉ A := by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨(mem_sdiff.mp hx.1).1,(mem_sdiff.mp hy.1).1,hx.2,hy.2⟩
      exact ⟨(mem_sdiff.mp hy.1).1,(mem_sdiff.mp hx.1).1,hy.2,hx.2⟩
    apply Trip.head (safe hx) (i := .inl ⟨i,valid⟩) (Set.mem_univ _) _ ih
    exact e.imp (fun z ↦ ⟨congrArg old z.1,congrArg old z.2⟩)
      (fun z ↦ ⟨congrArg old z.1,congrArg old z.2⟩)

theorem passage [Fintype V] {d e : Bool}
    (out : Out f γ R A u (Z.image (lower u)) d e a) :
    Passage (arc f R A u) (label f R A γ) (leaves V w) Z d e a := by
  obtain ⟨i,j,t⟩ := out
  have safe (z : Port w) (hz : (u z).1 ∈ outside R A (Z.image (lower u))) :
      (leaves V w z).1 ∈ (↑Zᶜ : Set _) :=
    mem_compl.mpr fun h ↦ (mem_sdiff.mp hz.1).2 (mem_image_of_mem (lower u) h)
  have around : Trip (arc f R A u) (label f R A γ) (↑Zᶜ) Set.univ
      (leaves V w (d,i)) (mate (leaves V w (e,j))) a := by
    have h := liftTrip t
    have p := h.trans (Trip.single (y := mate (leaves V w (e,j))) (i := .inr (e,j)) h.last (safe _ t.last)
      (Set.mem_univ _) (Or.inr ⟨rfl,rfl⟩))
    have q := Trip.head (f := arc f R A u) (γ := label f R A γ) (i := .inr (d,i)) (safe _ t.first) (Set.mem_univ _)
      (Or.inl ⟨rfl,rfl⟩) p
    simpa [label] using q
  obtain ⟨W,start,stop,price,avoid⟩ := around.walk
  exact ⟨i,j,W,start,stop,fun v hv h ↦ mem_compl.mp (avoid v hv) (in_both.mp h),price⟩

theorem finish [Fintype V] [Fintype I] {b : ℕ}
    (pack : (lift (Set.range f)).Pack univ p)
    (link : Protected f γ R A u h) (proof : Pass f γ R A u b H) : Goal f γ R H p h b := by
  refine ⟨_,_,inferInstance,inferInstance,_,arc f R A u,label f R A γ,leaves V w,
    packing _ _ _ pack,fun _ _ h ↦ Sum.inr.inj h,law _ _ _ _,?_,fun _ ↦ realize link⟩
  intro Z sz
  obtain ⟨allD,det⟩ := proof (Z.image (lower u)) (card_image_le.trans sz)
  refine ⟨fun d ↦ ?_,det _ (fun a h ↦ AddSubgroup.subset_closure (.inl (passage h)))
    (fun a b h k ↦ AddSubgroup.subset_closure (.inr ⟨a,b,passage h,passage k,rfl⟩))⟩
  obtain ⟨a,h⟩ := allD d
  exact ⟨a,passage h⟩

end Stub

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
