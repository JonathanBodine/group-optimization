import GeneralDeltaIP.AstraWalks.Heavy

/-! # Paying for whole families of routes before the adversarial deletion -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open GainGraphs Finset
open scoped Classical

variable {n e k c : ℕ} {G I : Type} {D : GainMultidigraph (Fin n) (Fin e) G} {d : Fin e → ℝ}

theorem costUnion (nn : 0 ≤ d) (A B : Finset (Fin e)) :
    ∑ j ∈ A ∪ B, d j ≤ (∑ j ∈ A, d j) + ∑ j ∈ B, d j := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ nn i)

theorem costList (nn : 0 ≤ d) (l : List (Fin e)) :
    ∑ j ∈ l.toFinset, d j ≤ (l.map d).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simpa using (costUnion nn {j} l.toFinset).trans (add_le_add le_rfl ih)

theorem costFamily (nn : 0 ≤ d) (S : I → Finset (Fin e)) (A : Finset I) :
    ∑ j ∈ A.biUnion S, d j ≤ ∑ i ∈ A, ∑ j ∈ S i, d j := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A h ih =>
    rw [biUnion_insert,sum_insert h]
    exact (costUnion nn _ _).trans (add_le_add le_rfl ih)

theorem survivesOne [Fintype I] {V : Type} (live : I → V → Prop)
    (sep : ∀ i j, i ≠ j → ∀ v, live i v → live j v → False)
    (X : Finset V) (lt : X.card < Fintype.card I) :
    ∃ i, ∀ v, live i v → v ∉ X := by
  by_contra! no
  choose v hv mem using no
  let f (i : I) : X := ⟨v i,mem i⟩
  have inj : Function.Injective f := fun i j eq ↦ by
    have same : v i = v j := congrArg Subtype.val eq
    exact by_contra fun ne ↦ sep i j ne (v j) (same ▸ hv i) (hv j)
  exact lt.not_ge (by simpa using Fintype.card_le_of_injective f inj)

theorem intact (L : ArcLinkage D k) (X : Finset (Fin n)) (lt : X.card < k) :
    ∃ i, ∀ v ∈ (L.path i).toWalk.verts, v ∉ X :=
  survivesOne (fun i v ↦ v ∈ (L.path i).toWalk.verts)
    (fun i j ne _ hx hy ↦ L.disjoint ne hx hy) X (by simpa using lt)

theorem starts_mem (L : ArcLinkage D k) (i : Fin k) : (L.path i).start ∈ L.starts := by
  have aux {V : Type} (f : Fin k → V) : f i ∈ univ.image f := mem_image_of_mem f (mem_univ _)
  exact aux (fun j ↦ (L.path j).start)

theorem ends_mem (L : ArcLinkage D k) (i : Fin k) : (L.path i).finish ∈ L.ends := by
  have aux {V : Type} (f : Fin k → V) : f i ∈ univ.image f := mem_image_of_mem f (mem_univ _)
  exact aux (fun j ↦ (L.path j).finish)

def Free (D : GainMultidigraph (Fin n) (Fin e) G) (S : Finset (Fin e)) (X : Finset (Fin n))
    (l : List (Fin e)) := ∀ j ∈ l, j ∈ S ∧ D.tail j ∉ X

def Bundle (D : GainMultidigraph (Fin n) (Fin e) G) (d : Fin e → ℝ)
    (c : ℕ) (b : ℝ) (P : Walk D → Prop) : Prop :=
  ∃ S : Finset (Fin e), (∑ j ∈ S, d j) ≤ b ∧
    ∀ X : Finset (Fin n), X.card ≤ c → ∃ W : Walk D, P W ∧ Free D S X W.arcs

theorem bundle {P : Walk D → Prop} (W : Fin k → Walk D) (nn : 0 ≤ d) {b : ℝ}
    (price : (∑ i, ((W i).arcs.map d).sum) ≤ b) (ok : ∀ i, P (W i))
    (omitX : ∀ X : Finset (Fin n), X.card ≤ c → ∃ i, ∀ j ∈ (W i).arcs, D.tail j ∉ X) :
    Bundle D d c b P := by
  let S := fun i ↦ (W i).arcs.toFinset
  refine ⟨univ.biUnion S,(costFamily nn S univ).trans
    ((sum_le_sum fun i _ ↦ costList nn _).trans price),fun X hx ↦ ?_⟩
  obtain ⟨i,hi⟩ := omitX X hx
  exact ⟨W i,ok i,fun j hj ↦ ⟨mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hj⟩,hi _ hj⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
