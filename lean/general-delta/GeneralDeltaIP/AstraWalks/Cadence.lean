import GeneralDeltaIP.AstraWalks.Weave

/-! # Bounding the number of disjoint packet hulls -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}


variable {J : Type}

theorem sortPacket [Fintype J] {t : J → Thread} (p : T.Returns C m t)
    (many : bandSize m ≤ Fintype.card J)
    (inside : ∀ j, (t j).leave 0 ∈ X ∧ (t j).arrive m ∈ X) :
    Nonempty (Packet T C m X) := by
  obtain ⟨z,hz⟩ := orderBy rfl _ (p.1.start_inj (Nat.zero_lt_succ m))
  let e (j : Fin (bandSize m)) := z (Fin.castLE many j)
  have sorted : StrictMono (fun j ↦ (t (e j)).arrive 0) := fun _ _ lt ↦ hz lt
  refine ⟨⟨fun j ↦ t (e j),⟨⟨fun _ ↦ p.1.valid _,?_⟩,?_⟩,sorted,?_⟩⟩
  · intro i hi j k ne
    exact p.1.sep _ hi (fun eq ↦ ne (sorted.injective (congrArg (fun i ↦ (t i).arrive 0) eq)))
  · obtain ⟨u,h⟩ := p.2
    exact ⟨u,h.imp (fun f j ↦ f (e j)) (fun f j ↦ f (e j))⟩
  exact fun j ↦ by rw [(p.1.valid _).first]; exact inside _

theorem hull_order {A B : Finset ℕ} (a : A.Nonempty) (b : B.Nonempty) (i : Interval A)
    (j : Interval B) (d : Disjoint A B) : Before A B ∨ Before B A := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  rcases lt_or_gt_of_ne (show x ≠ y from fun e ↦ disjoint_left.mp d (e ▸ hx) hy) with t|t
  · exact .inl (i.order j d hx hy t)
  exact .inr (j.order i d.symm hy hx t)

theorem packet_limit [Fintype J] (o : T.Orderly L) (w : FewWords f a) (pos : 1 ≤ a)
    (c : ClosedList L C m) (A : J → Finset ℕ)
    (p : ∀ j, Packet T C m (A j)) (ok : ∀ j, Interval (A j)) (sub : ∀ j, A j ⊆ C 0)
    (d : Pairwise fun i j ↦ Disjoint (A i) (A j)) : Fintype.card J ≤ a := by
  by_contra! big
  have nt := Fintype.one_lt_card_iff_nontrivial.mp (pos.trans_lt big)
  have ne (i) : (A i).Nonempty := ⟨_,((p i).inside (Packet.lower _)).1⟩
  have ordered {i j} (n : i ≠ j) := hull_order (ne i) (ne j) (ok i) (ok j) (d n)
  obtain ⟨R,h₀,r⟩ := c.read o
  have endR : R m = false := by
    obtain ⟨i,j,n⟩ := exists_pair_ne J
    exact (ordered n).elim ((p i).agree (p j) r h₀) ((p j).agree (p i) r h₀)
  choose W good inc using fun j ↦ (p j).cycle o c (ok _) (sub _) r h₀ endR
  have sep {i j} (b : Before (A i) (A j)) : Disjoint (W i) (W j) := by
    refine disjoint_left.mpr fun e u v ↦ ?_
    obtain ⟨k,hk,x⟩ := inc _ _ u
    obtain ⟨l,hl,y⟩ := inc _ _ v
    exact disjoint_left.mp ((p i).apart (p j) o c (sub _) (sub _) r h₀ b hk hl) x y
  exact big.not_ge (w W good (fun _ _ n ↦ (ordered n).elim sep fun b ↦ (sep b).symm))

theorem hit_packets (o : T.Orderly L) (w : FewWords f a) (pos : 1 ≤ a)
    (c : ClosedList L C m) :
    ∃ Z : Finset ℕ, Z.card ≤ a ∧ ∀ X ⊆ C 0, Interval X → Packet T C m X → ∃ i ∈ X, i ∈ Z := by
  let D := (C 0).powerset.filter fun X ↦ Interval X ∧ Nonempty (Packet T C m X)
  have good (i : D) := mem_filter.mp i.2
  let p (i : D) := Classical.choice (good i).2.2
  have ne (i : D) : i.val.Nonempty := ⟨_,((p i).inside (Packet.lower _)).1⟩
  have small (A : Finset D) (d : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint i.val j.val) :
      A.card ≤ a := by
    simpa using packet_limit o w pos c (fun i : A ↦ i.val.val) (fun i ↦ p i.val)
      (fun i ↦ (good i.val).2.1) (fun i ↦ mem_powerset.mp (good i.val).1)
      (fun i j n ↦ d _ i.2 _ j.2 (mt Subtype.ext n))
  obtain ⟨Z,h,hit⟩ := oneOrder (fun i : D ↦ i.val) (fun i ↦ ⟨ne i,(good i).2.1⟩) small
  exact ⟨Z,h,fun X x v p ↦ hit ⟨X,mem_filter.mpr ⟨mem_powerset.mpr x,v,⟨p⟩⟩⟩⟩

theorem hit_lists (o : T.Orderly L) (w : FewWords f a) (pos : 1 ≤ a) (m : ℕ) :
    ∃ Z : Finset ℕ, Z.card ≤ a * L.card^m ∧
      ∀ C, ClosedList L C m → ∀ X ⊆ C 0, Interval X → Packet T C m X → ∃ i ∈ X, i ∈ Z := by
  let key (y : Fin m → ↥L) (i : ℕ) := (if h : i < m then (y ⟨i,h⟩).val else ∅)
  have ex (y : Fin m → ↥L) :
      ∃ Z : Finset ℕ, Z.card ≤ a ∧ ∀ C, ClosedList L C m →
        (∀ i < m, C i = key y i) →
        ∀ X ⊆ C 0, Interval X → Packet T C m X → ∃ i ∈ X, i ∈ Z := by
    by_cases u : ∃ C, ClosedList L C m ∧ ∀ i < m, C i = key y i
    · obtain ⟨C,c,ec⟩ := u
      obtain ⟨Z,small,hit⟩ := hit_packets o w pos c
      refine ⟨Z,small,?_⟩
      intro B b eb X x v p
      have zero : B 0 = C 0 := by
        have h : 0 < m := lt_of_lt_of_le (by decide) c.1
        rw [eb 0 h,ec 0 h]
      rw [zero] at x
      refine hit _ x v {p with returns := ⟨⟨?_,p.returns.1.sep⟩,p.returns.2⟩}
      intro j
      refine {(p.returns.1.valid j) with points := ?_}
      intro i hi
      have eq : C i = B i := by
        rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|e
        · rw [e,c.2.2,b.2.2,zero]
        rw [ec _ e,eb _ e]
      rw [eq]
      exact (p.returns.1.valid j).points _ hi
    exact ⟨∅,by simp,fun C c eq ↦ (u ⟨C,c,eq⟩).elim⟩
  choose Z size hit using ex
  refine ⟨univ.biUnion Z,(card_biUnion_le_card_mul _ _ _ (fun i _ ↦ size i)).trans ?_,?_⟩
  · simp [mul_comm]
  intro C c X x v p
  let y (i : Fin m) : L := ⟨C i,c.2.1.1 _ i.isLt⟩
  obtain ⟨i,u,t⟩ := hit y C c (fun i h ↦ by simp [key,y,h]) _ x v p
  exact ⟨i,u,mem_biUnion.mpr ⟨y,mem_univ _,t⟩⟩

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
