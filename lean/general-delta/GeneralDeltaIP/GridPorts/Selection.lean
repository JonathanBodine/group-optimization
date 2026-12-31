import GeneralDeltaIP.GridPorts.Basic

/-! # Assign one circuit to each edge and retain its two incident labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B : Set (Set E)} {k : ℕ}

theorem Bipartite.indexed (bic : Bipartite U A B) {C : Ends k → Set E} {D : Board k → Set E}
    (cl : Injective C) (dr : Injective D) (ca : ∀ v, C v ∈ A) (db : ∀ z, D z ∈ B) :
    Injective (Sum.elim C D) ∧ Direct U (Set.range (Sum.elim C D)) := by
  have diff (v z) : C v ≠ D z :=
    fun eq ↦ Set.disjoint_left.mp bic.sep (ca v) (eq.symm ▸ db z)
  constructor
  · rintro (v|z) (w|t) eq
    · exact congrArg Sum.inl (cl eq)
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    exact congrArg Sum.inr (dr eq)
  apply bic.direct.subset
  rintro _ ⟨v|z,rfl⟩
  · exact .inl (ca v)
  exact .inr (db z)

theorem portSelection_of_gates (thin : BothSides) (left : LeftGate) (right : RightGate) :
    PortSelection := by
  intro k hk
  obtain ⟨b,hb,sel⟩ := thin (2*k) (k*k) (by omega) (by nlinarith)
  refine ⟨b,hb,?_⟩
  intro E _ U A B bic ha h
  obtain ⟨C₀,c₀⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨i,_⟩ := bic.direct.nonempty _ (Or.inl c₀)
  let _ : Nonempty E := ⟨i⟩
  choose! e M N ms ns sums using bic.sums
  obtain ⟨F,fa,Q,qb,hf,hq,u,uni⟩ := sel A B M ha h ms
  obtain ⟨C,cl,cf⟩ := name_set (I := Ends k) F (by simp [Ends,hf,two_mul])
  obtain ⟨D,dr,dq⟩ := name_set (I := Board k) Q (by simp [Board,hq])
  have ca (v) := fa (cf v)
  have db (z) := qb (dq z)
  have row (v : Ends k) := left (C v) (M (C v)) Q u (D ∘ edge v)
    (uni _ (cf v)) (dr.comp (edge_injective v)) (fun t ↦ dq _) (fun t ↦ ms _ (ca v) _ (db _))
  choose K p gate using row
  have col (z : Board k) := right (D z) (N (C (.inl z.1)) (D z)) (N (C (.inr z.2)) (D z))
    (ns _ (ca _) _ (db z)) (ns _ (ca _) _ (db z))
  choose L sub r spot pair free using col
  obtain ⟨inj,direct⟩ := bic.indexed cl dr ca db
  refine ⟨u,C,D,K,L,p,r,fun v t ↦ e (C v) (D (edge v t)),inj,direct,
    fun v t ↦ (gate v).inside ((gate v).spot t),fun z ↦ sub z (spot z),
    fun v ↦ (gate v).mode,?_,fun v ↦ (gate v).realize,free⟩
  intro v t x hx cv d
  refine (sums _ (ca v) _ (db (edge v t)) x hx).trans (congrArg₂ (· + ·)
    ((gate v).eval x cv t) ?_)
  cases v with
  | inl i => exact (pair (i,t) x d).1
  | inr j => exact (pair (t,j) x d).2

end GroupOptimization.GeneralDeltaIP.Grid
