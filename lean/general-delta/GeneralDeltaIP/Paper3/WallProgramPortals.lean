import GeneralDeltaIP.Paper3.WallProgramWiring

/-! # Retaining one physical connector for each required adjacency -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

namespace Wiring

variable {M V E H : Type} {a b : M → V} {X Y : Set M} {l r : E → H} {R : H → Set V}

open Interior

def crosses (a b : M → V) (A B : Set V) (e : M) :=
  (a e ∈ A ∧ b e ∈ B) ∨ (b e ∈ A ∧ a e ∈ B)

def ports (a b : M → V) (R : H → Set V) (K : Set M) (i : H) (x : V) : Prop :=
  x ∈ R i ∧ ∃ e ∈ K, a e = x ∨ b e = x

def viable (a b : M → V) (R : H → Set V) (K X : Set M) : Prop :=
  K ⊆ X ∧ ∀ i, ∃ c ∈ R i, ∀ x, ports a b R K i x → Connects a b X (R i) c x

theorem viable.more {K : Set M} (h : viable a b R K X) (sub : X ⊆ Y) :
    viable a b R K Y := by
  refine ⟨h.1.trans sub,fun i ↦ ?_⟩
  obtain ⟨c,hc,eq⟩ := h.2 i
  refine ⟨c,hc,fun x hx w f ↦ eq x hx w ?_⟩
  rintro p hp q hq ⟨e,he,join⟩
  exact f p hp q hq ⟨e,sub he,join⟩

theorem Connects.shrink {A B : Set V} {u v : V} (h : Connects a b X A u v)
    (sub : A ⊆ B) : Connects a b X B u v :=
  fun w f ↦ h w fun p hp q hq ↦ f p (sub hp) q (sub hq)

theorem Connects.sector {A : Set V} {u v : V} (hu : u ∈ A) (_hv : v ∈ A)
    (h : Connects a b X A u v) : v ∈ WallGraph.sector a b X A {u} := by
  have t := makeComponent a b X A {u} (Set.singleton_subset_iff.mpr hu)
    (by rintro _ _ _ rfl _ rfl; rfl)
  let w : Bits V := fun x ↦ if x ∈ WallGraph.sector a b X A {u} then 1 else 0
  have same : w u = w v := by
    apply h
    intro p hp q hq e
    have iff : p ∈ WallGraph.sector a b X A {u} ↔ q ∈ WallGraph.sector a b X A {u} :=
      ⟨fun z ↦ t.extend _ z _ hq e,fun z ↦ t.extend _ z _ hp e.flip⟩
    simp [w,iff]
  by_contra miss
  simp [w,t.contains (Set.mem_singleton u),miss] at same

/-- Extending a potential by a constant to the other bag isolates its
unique crossing. -/
theorem portal {A B : Set V} {u v x y : V} {e : M}
    (dis : Disjoint A B) (hu : u ∈ A) (hv : v ∈ B)
    (hx : x ∈ A) (hy : y ∈ B) (edge : join a b e x y)
    (only : ∀ j ∈ Y, crosses a b A B j → j = e)
    (path : Connects a b Y (A ∪ B) u v) :
    e ∈ Y ∧ Connects a b Y A u x := by
  have cross (p q) (hp : p ∈ A) (hq : q ∈ B) (adj : Adj a b Y p q) : e ∈ Y ∧ p = x := by
    obtain ⟨j,t,jp⟩ := adj
    have je : j = e := only j t (by
      rcases jp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨hp,hq⟩
      exact .inr ⟨hp,hq⟩)
    subst j
    refine ⟨t,?_⟩
    have ne : p ≠ y := fun eq ↦ Set.disjoint_left.mp dis hp (eq.symm ▸ hy)
    rcases jp with ⟨l,g⟩|⟨l,g⟩ <;> rcases edge with ⟨l',g'⟩|⟨l',g'⟩ <;> grind
  have glue (w : Bits V) (k : ZMod 2)
      (same : ∀ p ∈ A, ∀ q ∈ A, Adj a b Y p q → w p = w q)
      (cut : e ∈ Y → w x = k) : w u = k := by
    let f : Bits V := fun p ↦ if p ∈ A then w p else k
    have off (p) (hp : p ∈ B) : f p = k := ite_eq_right (Set.disjoint_right.mp dis hp)
    have meet (p q) (hp : p ∈ A) (hq : q ∈ B) (adj : Adj a b Y p q) : f p = f q := by
      obtain ⟨hit,rfl⟩ := cross p q hp hq adj
      rw [off q hq,show f p = w p from ite_eq_left hp,cut hit]
    have eq : f u = f v := by
      apply path
      rintro p (hp|hp) q (hq|hq) adj
      · simp [f,hp,hq,same p hp q hq adj]
      · exact meet p q hp hq adj
      · exact (meet q p hq hp adj.flip).symm
      exact (off p hp).trans (off q hq).symm
    exact (show f u = w u from ite_eq_left hu).symm.trans (eq.trans (off v hv))
  constructor
  · by_contra miss
    exact zero_ne_one (glue 0 1 (fun _ _ _ _ _ ↦ rfl) (fun z ↦ (miss z).elim))
  exact fun w same ↦ glue w (w x) same (fun _ ↦ rfl)

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
