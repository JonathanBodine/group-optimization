import GeneralDeltaIP.AstraTree.Rule

/-! # Selection of one maximizing row per label and interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Finset

variable {J : Box} {S A B C : J.Side} {T X Y Z : J.Table} {W b g : ℕ}

variable (J) in
structure Pool where
  len : ℕ
  atRow : Fin len → J.Entry
  live : Fin len → Prop

namespace Pool

variable (P : J.Pool)

def point (i) := (P.atRow i).x
def price (i) := J.price (P.point i)

def wins (i : Fin P.len) : Prop :=
  P.live i ∧ ∀ j, P.live j → J.key (P.point i) (P.point j) →
    P.price j < P.price i ∨ (P.price j = P.price i ∧ i ≤ j)

def keep := univ.filter P.wins

def table : J.Table := ⟨P.keep.card, fun i ↦ P.atRow (P.keep.orderEmbOfFin rfl i)⟩

theorem size : P.table.len ≤ P.len := card_finset_fin_le P.keep

theorem listed (i) : P.wins (P.keep.orderEmbOfFin rfl i) :=
  (mem_filter.mp (P.keep.orderEmbOfFin_mem rfl i)).2

theorem finds {i} (hi : P.live i) : ∃ j, P.wins j ∧ J.key (P.point i) (P.point j) ∧ P.price i ≤ P.price j := by
  let R := univ.filter fun j ↦ P.live j ∧ J.key (P.point i) (P.point j)
  have ok (j) : j ∈ R ↔ P.live j ∧ J.key (P.point i) (P.point j) := by simp [R]
  have mem : i ∈ R := (ok i).mpr ⟨hi,key_refl _ _⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image R P.price ⟨i,mem⟩
  let D := R.filter (fun j ↦ P.price j = P.price m)
  have e : D.Nonempty := ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
  let j := D.min' e
  have hj : j ∈ D := D.min'_mem e
  obtain ⟨r,f⟩ := mem_filter.mp hj
  obtain ⟨a,b⟩ := (ok j).mp r
  refine ⟨j,⟨a,fun k hk he ↦ ?_⟩,b,(hmax i mem).trans_eq f.symm⟩
  have ke := (ok k).mpr ⟨hk,key_trans b he⟩
  rcases (hmax k ke).lt_or_eq with d|d
  · exact Or.inl (d.trans_eq f.symm)
  exact Or.inr ⟨d.trans f.symm,D.min'_le _ (mem_filter.mpr ⟨ke,d⟩)⟩

structure Sound (F : J.X → Prop) : Prop where
  valid : ∀ i, P.live i → F (P.point i)
  labels : ∀ i, P.live i → (P.atRow i).label = J.tag (P.point i)
  covers : ∀ x, F x → ∃ i, P.live i ∧ J.key x (P.point i) ∧ J.price x ≤ P.price i

theorem best {F} (h : P.Sound F) : J.Best F P.table := by
  refine ⟨fun i ↦ h.valid _ (P.listed i).1,fun i ↦ h.labels _ (P.listed i).1,
    fun i j eq ↦ ?_,fun x hx ↦ ?_⟩
  · apply (P.keep.orderEmbOfFin rfl).injective
    have l := (P.listed i).2 _ (P.listed j).1 eq
    have r := (P.listed j).2 _ (P.listed i).1 (key_symm eq)
    rcases l with l|⟨l,a⟩ <;> rcases r with r|⟨r,b⟩
    · exact (lt_asymm l r).elim
    · exact (l.ne r.symm).elim
    · exact (r.ne l.symm).elim
    · exact le_antisymm a b
  obtain ⟨i,hi,a,b⟩ := h.covers x hx
  obtain ⟨j,hj,e,k⟩ := P.finds hi
  have hmem : j ∈ P.keep := mem_filter.mpr ⟨mem_univ _,hj⟩
  obtain ⟨v,hv⟩ := (show j ∈ Set.range (P.keep.orderEmbOfFin rfl) from
    by rw [Finset.range_orderEmbOfFin]; exact hmem)
  rw [← hv] at e k
  exact ⟨v,key_trans a e,b.trans k⟩

end Pool

def triples (X Y Z : J.Table) :=
  ((finProdFinEquiv.symm : Fin (X.len * Y.len * Z.len) ≃ _).trans
    (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))

def trio (x y z : J.Entry) : J.Entry := ⟨x.x+y.x+z.x,x.label+y.label+z.label⟩

def cross (S : J.Side) (X Y Z : J.Table) : J.Pool :=
  let v := fun i ↦ trio (X.row (triples X Y Z i).1.1) (Y.row (triples X Y Z i).1.2)
    (Z.row (triples X Y Z i).2)
  ⟨X.len * Y.len * Z.len, v, fun i ↦ Aff J.I.space J.I.a.val S (intVec ℚ (v i).x)⟩

theorem cross_ok (h : Partition S A B C)
    (a : J.Good A X) (b : J.Good B Y) (c : J.Good C Z) :
    J.Good S (cross S X Y Z).table := by
  refine joined h a b c ((cross S X Y Z).best ?_)
  refine ⟨fun i hi ↦ ⟨hi,(triples X Y Z i).1.1,(triples X Y Z i).1.2,(triples X Y Z i).2,rfl⟩,fun i _ ↦ ?_,?_⟩
  · simp [cross,trio,Pool.point,a.labels,b.labels,c.labels,tag_add]
  rintro x ⟨hx,i,j,k,rfl⟩
  let z := (triples X Y Z).symm ((i,j),k)
  have eq : (cross S X Y Z).point z = (X.row i).x + (Y.row j).x + (Z.row k).x := by
    simp [Pool.point,cross,z,trio]
  have ok : (cross S X Y Z).live z := by
    change Aff _ _ _ (intVec ℚ ((cross S X Y Z).point z))
    rw [eq]; exact hx
  refine ⟨z,ok,?_⟩
  constructor
  · rw [eq]; exact key_refl _ _
  · exact le_of_eq (congrArg J.price eq.symm)

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
