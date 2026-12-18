import GroupOptimization.GroupConstrainedIP.Lemmas.ShortMoves
import GroupOptimization.GroupConstrainedIP.Lemmas.PotentialLayers

/-!
# Assigning table increments to potential moves

Match nonzero transfers by value and give each zero transfer its own
stationary move. This produces the simultaneous moves of Definition 4.3.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Potentials
open Polyhedra ResiduePatterns Ports Finset IP
open scoped Classical

private theorem signs {J : Type} {f g : J → ℤ} (h : Within f g) : ConformalTo f g := by
  intro i
  have := h i
  refine ⟨by omega, mul_nonneg_iff.mpr ?_⟩
  omega

private theorem matchSteps {n m : ℕ} {f : Fin n → Triple} {g : Fin m → Triple}
    (hc : ∀ v : Triple, v ≠ 0 →
      (univ.filter fun i ↦ f i = v).card = (univ.filter fun j ↦ g j = v).card) :
    ∃ a : Fin n → Option (Fin m),
      (∀ i, (a i).elim 0 g = f i) ∧
      (∀ i, f i = 0 → a i = none) ∧
      (∀ j, g j ≠ 0 → ∃ i, a i = some j) ∧
      ∀ i i' j, a i = some j → a i' = some j → i = i' := by
  let e (v : Triple) (h : v ≠ 0) : {i // f i = v} ≃ {j // g j = v} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hc v h)
  let a (i) := if h : f i = 0 then none else some (e (f i) h ⟨i,rfl⟩).val
  have eval (v : Triple) (h : v ≠ 0) (i : {i // f i = v}) :
      a i.val = some (e v h i).val := by
    obtain ⟨i,rfl⟩ := i
    simp [a,h]
  have he (i) : (a i).elim 0 g = f i := by
    by_cases h : f i = 0
    · simp [a,h]
    rw [eval (f i) h ⟨i,rfl⟩]
    exact (e (f i) h ⟨i,rfl⟩).property
  have zero (i) (h : f i = 0) : a i = none := by simp [a,h]
  refine ⟨a, he, zero, ?_, ?_⟩
  · intro j h
    let b : {j' // g j' = g j} := ⟨j,rfl⟩
    refine ⟨((e (g j) h).symm b).val,?_⟩
    rw [eval (g j) h,Equiv.apply_symm_apply]
  intro i i' j hi hi'
  have hi₁ : g j = f i := by simpa [hi] using he i
  have hi₂ : g j = f i' := by simpa [hi'] using he i'
  have h : g j ≠ 0 := fun h ↦ by rw [zero i (hi₁.symm.trans h)] at hi; contradiction
  let u : {k // f k = g j} := ⟨i,hi₁.symm⟩
  let v : {k // f k = g j} := ⟨i',hi₂.symm⟩
  have eq : e (g j) h u = e (g j) h v := by
    apply Subtype.ext
    apply Option.some.inj
    rw [← eval _ h, ← eval _ h]
    exact hi.trans hi'.symm
  exact congrArg Subtype.val ((e _ h).injective eq)

variable {n e k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {x y : Vec ℤ n} {o : Fin n} {P : TableGraph G n e k} {X Y : TableAssignment G e k}

omit [Fintype G] in
private theorem potentialMoves (hp : GraphProblem P (.inr o))
    (hx : Ordinary P (.inr o) x X) (hy : Ordinary P (.inr o) y Y) :
    Nonempty (Moves P (.inr o) x y X Y) := by
  obtain ⟨L⟩ := layers (o := o) (z := y-x) (by simp [hx.1.1,hy.1.1])
  choose D hd using fun j ↦ (hp.1.2 j) (hx.2.2.2 j) (hy.2.2.2 j)
  let R (j) := trace (P.terminals j)
  have eq (j) : Y.q j - X.q j = R j (y-x) := by rw [map_sub,hx.1.2.2,hy.1.2.2]; rfl
  have mult (j) (v : Triple) (hn : v ≠ 0) :
      (univ.filter fun i ↦ (D j).step i = v).card =
        (univ.filter fun i ↦ R j (L.step i) = v).card := by
    refine multiplicity (d := Y.q j - X.q j) (fun i _ ↦ ?_) (hd j).1
      (fun i _ ↦ ?_) (by rw [← map_sum,L.total,eq]) hn
    · have h := (hd j).2.2.1 i
      exact ⟨h.1,ConformalWithin h.2 h.1.2⟩
    · rw [eq]
      exact ⟨⟨trace_lattice _ _,fun t ↦ L.small i _ _⟩,fun t ↦ L.follows i _ _⟩
  choose a ha hz cover inj using fun j ↦ matchSteps (mult j)
  let U := Fin L.size ⊕ (Σ j, Fin (D j).n)
  let u := Fintype.equivFin U
  let step : U → Vec ℤ n := Sum.elim L.step (fun _ ↦ 0)
  let d := step ∘ u.symm
  let pos (j) (i : Fin (D j).n) : U := (a j i).elim (.inr ⟨j,i⟩) Sum.inl
  let attach (j) : Fin (D j).n ↪ Fin (Fintype.card U) :=
    ⟨u ∘ pos j,fun i i' h ↦ by
      have he : pos j i = pos j i' := u.injective h
      unfold pos at he
      cases h₁ : a j i <;> cases h₂ : a j i' <;> simp [h₁,h₂] at he
      · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
      · exact inj j i i' _ (h₁.trans (congrArg some (Sum.inl.inj he))) h₂⟩
  let A := differences P.D.tail P.D.head
  have sum : ∑ i, d i = y-x := by
    rw [show (∑ i, d i) = ∑ i, step i from u.symm.sum_comp step,Fintype.sum_sum_type]
    simpa [step] using L.total
  have follow (i) (b c : Fin n) :
      |d i c - d i b| ≤ 1 ∧ min 0 ((y-x) c - (y-x) b) ≤ d i c - d i b ∧
        d i c - d i b ≤ max 0 ((y-x) c - (y-x) b) := by
    unfold d Function.comp
    cases u.symm i with
    | inl l => exact ⟨L.small l _ _,L.follows l _ _⟩
    | inr l => simp [step]
  have anchor (i) : d i o = 0 := by
    unfold d Function.comp
    cases u.symm i with
    | inl l => exact L.anchor l
    | inr l => rfl
  refine ⟨⟨_,fun i ↦ A (d i),d,fun i j ↦ R j (d i),D,attach,
    fun j ↦ ⟨hx.2.2.2 j,hy.2.2.2 j,hd j⟩,?_,?_,?_,fun i ↦ ⟨anchor i,rfl,rfl⟩,?_,?_,?_⟩⟩
  · intro j i
    change R j (step (u.symm (u (pos j i)))) = _
    rw [u.symm_apply_apply]
    have h := ha j i
    cases h' : a j i <;> simpa [pos,h',step] using h
  · intro i j hi
    obtain ⟨b,rfl⟩ := u.surjective i
    change R j (step (u.symm (u b))) ≠ 0 at hi
    rw [u.symm_apply_apply] at hi
    cases b with
    | inr b => simp [step] at hi
    | inl b =>
      obtain ⟨i,hi⟩ := cover j b hi
      exact ⟨i,by change u (pos j i) = _; simp [pos,hi]⟩
  · intro j i hi
    have z : d (attach j i) = 0 := by
      change step (u.symm (u (pos j i))) = 0
      simp [pos,hz j i hi,step]
    refine ⟨by rw [z,map_zero],z,funext fun t ↦ by rw [z,map_zero]; rfl,?_⟩
    rintro j' ⟨i',h⟩
    have he : pos j' i' = pos j i := u.injective h
    cases h' : a j' i' <;> simp [pos,hz j i hi,h'] at he
    exact (congrArg Sigma.fst (Sum.inr.inj he)).symm
  · have arc : Y.x-X.x = A (y-x) := by rw [map_sub,hy.1.2.1,hx.1.2.1]; rfl
    rw [← map_sum,sum,arc]
    exact ⟨rfl,fun i ↦ ⟨signs fun j ↦ (follow i _ _).2,fun j ↦ (follow i _ _).1⟩⟩
  · refine ⟨sum,fun i ↦ ⟨signs fun v ↦ ?_,fun v ↦ ?_⟩⟩
    · simpa [anchor,hx.1.1,hy.1.1] using (follow i o v).2
    · simpa [anchor] using (follow i o v).1
  · ext j : 1
    rw [Finset.sum_apply,Pi.sub_apply,eq,← map_sum,sum]

theorem compress (hp : GraphProblem P (.inr o)) (hx : Ordinary P (.inr o) x X)
    (hm : ∀ z Z, Ordinary P (.inr o) z Z → P.cost X ≤ P.cost Z)
    (hy : Ordinary P (.inr o) y Y) (ht : totalLabel P Y = P.target) :
    ∃ z Z, Ordinary P (.inr o) z Z ∧ totalLabel P Z = P.target ∧ P.cost Z ≤ P.cost Y ∧
      ∀ i, (z i - x i).natAbs ≤ Fintype.card G - 1 := by
  obtain ⟨M⟩ := potentialMoves hp hx hy
  obtain ⟨s,U,hlen,hu,label,cost⟩ := M.shortApplication hp hx hy hm ht
  refine ⟨_,U,hu.1,label,cost,fun i ↦ ?_⟩
  · have h : |(∑ t ∈ s, M.dφ t) i| ≤ (s.card : ℤ) := by
      rw [Finset.sum_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using (sum_le_sum (s := s) fun t _ ↦ (M.potential.2 t).2 i)
    rw [← Int.natCast_natAbs] at h
    simp only [Pi.add_apply,add_sub_cancel_left]
    omega

end GroupOptimization.GroupConstrainedIP.Potentials
