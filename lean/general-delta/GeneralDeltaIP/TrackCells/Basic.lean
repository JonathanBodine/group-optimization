import GeneralDeltaChallenges.TrackCells

/-! # Simultaneous grouping of coordinates by their cuts -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Function
open scoped Classical

theorem separate : Separate := by
  intro P Q _ _ _ _ A B k small
  let L := (A ⊕ B) → Bool × Bool
  have count : Fintype.card L ≤ 4^k := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_right (by decide) small
  let code (p : P) (q : Q) : L :=
    Sum.elim (fun a ↦ (decide (p ≤ a.val),decide (a.val ≤ p)))
      (fun b ↦ (decide (q ≤ b.val),decide (b.val ≤ q)))
  refine ⟨fun p q ↦ Fin.castLE count (Fintype.equivFin L (code p q)),?_⟩
  intro p q u v eq
  have same : code p q = code u v :=
    (Fintype.equivFin L).injective (Fin.ext (congrArg (@Fin.val (4^k)) eq))
  constructor
  · intro a ha
    simpa [code] using congrFun same (.inl ⟨a,ha⟩)
  intro b hb
  simpa [code] using congrFun same (.inr ⟨b,hb⟩)

theorem groupAll_of_subdivide (split : Subdivide) : GroupAll := by
  intro K I _ x k pairs
  choose c alignedOn using pairs
  let L := K × K → Fin (4^k)
  let joint (i : I) : L := fun ab ↦ c ab.1 ab.2 i
  have good (l : L) : consistent x (cell joint l) := by
    intro a b
    have sub : cell joint l ⊆ cell (c a b) (l (a,b)) :=
      fun _ hi ↦ congrFun (show joint _ = l from hi) (a,b)
    rcases alignedOn a b (l (a,b)) with h|h
    · exact .inl (fun i hi j hj ↦ h i (sub hi) j (sub hj))
    exact .inr (fun i hi j hj ↦ h i (sub hi) j (sub hj))
  choose f orient using fun l ↦ split x (cell joint l) (good l)
  let M := L × Fin (3^Fintype.card K)
  have count : Fintype.card M = pool k (Fintype.card K) := by
    simp [M,L,pool]
  let e := Fintype.equivFinOfCardEq count
  refine ⟨fun i ↦ e (joint i,f (joint i) i),?_⟩
  intro j
  obtain ⟨⟨l,t⟩,rfl⟩ := e.surjective j
  have eq : cell (fun i ↦ e (joint i,f (joint i) i)) (e (l,t)) =
      {i ∈ cell joint l | f l i = t} := by
    ext i
    simp only [cell,Set.mem_ofPred_eq,e.injective.eq_iff]
    constructor
    · intro same
      have h : joint i = l := congrArg Prod.fst same
      exact ⟨h,h ▸ (show f (joint i) i = t from congrArg Prod.snd same)⟩
    rintro ⟨h,m⟩
    rw [h,m]
  rw [eq]
  exact orient l t

end GroupOptimization.GeneralDeltaIP.Track
