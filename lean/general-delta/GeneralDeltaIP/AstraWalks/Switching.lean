import GeneralDeltaIP.AstraWalks.Closed

/-! # Balanced induced graphs switch to constant signs on each arc -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
open GeneralDeltaIP.Flow GainGraphs Finset Trails
open scoped Classical

variable {V I P G : Type} {f : I → Dart V} {p : P → State V} {γ : I → G}
  {X : Finset V} {S : Finset I} {x y : State V} {u v : V} {L : List (I × Bool)}


private def restrict (f : I → Dart V) (X : Finset V) :
    GainMultidigraph V {e : I × Bool // Inside f X e.1} (ZMod 2) where
  tail e := (physical f).tail e.val
  head e := (physical f).head e.val
  gain e := (physical f).gain e.val

private theorem restrictFollows {M : List {e : I × Bool // Inside f X e.1}}
    (h : Follows (restrict f X) u M v) :
    Follows (physical f) u (M.map Subtype.val) v := by
  induction M generalizing u with
  | nil => exact h
  | cons e M ih => exact ⟨h.1,ih h.2⟩

private theorem zero (bal : BalancedOn f X) (C : SimpleCycle (restrict f X)) :
    C.gain ∈ (⊥ : AddSubgroup (ZMod 2)) := by
  change C.gain = 0
  by_contra neg
  have h := restrictFollows C.follows
  rw [C.closed] at h
  have bad : ((C.arcs.map Subtype.val).map (physical f).gain).sum ≠ 0 := by
    rw [List.map_map]
    exact neg
  obtain ⟨L,odd,sub⟩ := closed f _ _ h bad
  refine bal ⟨L,odd,?_⟩
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (sub he)
  exact a.property

private theorem bit_formula : ∀ (a b : Bool) (c d : ZMod 2),
    bit a - bit b + c - d = 0 → (a ^^ decide (c = 1)) = (b ^^ decide (d = 1)) := by
  decide

theorem potential (bal : BalancedOn f X) :
    ∃ σ, ∀ i, Inside f X i → recolor σ (f i).tail = recolor σ (f i).head := by
  obtain ⟨h,spec⟩ := (switchingLaw (D := restrict f X)).2 ⊥ (zero bal)
  refine ⟨fun v ↦ decide (h v = 1),?_⟩
  intro i hi
  have eq := spec ⟨(i,true),hi⟩
    ⟨.single ⟨⟨(i,false),hi⟩,rfl,rfl⟩,.single ⟨⟨(i,true),hi⟩,rfl,rfl⟩⟩
  exact bit_formula _ _ _ _ eq

def tone (f : I → Dart V) (p : P → State V) (X : Finset V) (σ : V → Bool) : Place V I P → Bool
  | .inl (.inl i,b) =>
    b ^^ (if (f i).tail.1 ∈ X then recolor σ (f i).tail else recolor σ (f i).head)
  | .inl (.inr j,b) => b ^^ recolor σ (p j)
  | .inr x => recolor σ x

theorem tone_flip (σ : V → Bool) (a : Place V I P) :
    tone f p X σ (flip a) ≠ tone f p X σ a := by
  rcases a with ⟨_|_,b⟩|⟨v,b⟩ <;> cases b <;> simp [tone,flip,mate,recolor]

private theorem same_tone {σ : V → Bool}
    (pot : ∀ i, Inside f X i → recolor σ (f i).tail = recolor σ (f i).head)
    {a b : Place V I P} (ha : allowed X a) (hb : allowed X b)
    (e : (walkGraph f p).Adj a b) : tone f p X σ a = tone f p X σ b := by
  have atHead (i : I) (h : (f i).head.1 ∈ X) :
      (if (f i).tail.1 ∈ X then recolor σ (f i).tail else recolor σ (f i).head) =
        recolor σ (f i).head := by
    split
    · exact pot i ⟨by assumption,h⟩
    rfl
  rcases a with ⟨i,c⟩|x <;> rcases b with ⟨j,d⟩|y
  · exact e.elim
  · cases i <;> cases c <;> simp [walkGraph,spot] at e
    · have eq := congrArg mate e
      simp [mate] at eq
      subst y
      simp [tone, atHead _ hb]
    · have eq := congrArg mate e
      simp [mate] at eq
      subst y
      simp [allowed] at hb
      simp [tone,hb,recolor]
    have eq := congrArg mate e
    simp [mate] at eq
    subst y
    simp [tone,recolor]
  · cases j <;> cases d <;> simp [walkGraph,spot,mate] at e
    · subst x
      simp [allowed] at ha
      simp [tone,ha]
    · subst x
      rw [tone,tone,atHead _ ha]
      simp [recolor]
    subst x
    simp [tone]
  exact e.elim

theorem unbalanced : Unbalanced := by
  refine ⟨closed,?_⟩
  intro V I _ _ f X
  refine ⟨potential,?_⟩
  intro P p a h
  by_contra bad
  obtain ⟨σ,pot⟩ := potential (f := f) (X := X) bad
  apply tone_flip (f := f) (p := p) (X := X) σ a
  suffices ∀ b, Relation.ReflTransGen (undirected f p X) a b → tone f p X σ b = tone f p X σ a
      from this _ h
  intro b r
  induction r with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨hx,hy,edge⟩ := e
    exact (edge.elim (fun l ↦ (same_tone pot hx hy l).symm) (same_tone pot hy hx)).trans ih

end GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
