import GeneralDeltaChallenges.Paper6TablePotential
import GeneralDeltaIP.FlowPrivate.Splitting
import GroupOptimization.GroupConstrainedIP.Lemmas.LayerLabels

/-! # Potential displacement range

The layer construction below specializes Paper II's
`GroupConstrainedIP.Lemmas.LayerLabels.potentialMoves` and retains its
pairwise bound `follow`. The original `compress` bound on the distance
to the root alone would lose a factor of two. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Polyhedra ResiduePatterns Ports Finset IP GroupConstrainedIP GroupConstrainedIP.Potentials
open scoped Classical
open private signs matchSteps from GroupOptimization.GroupConstrainedIP.Lemmas.LayerLabels

variable {n e k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {x y : Vec ℤ n} {o : Fin n} {P : TableGraph G n e k} {X Y : TableAssignment G e k}

omit [Fintype G] in
private theorem levelMoves (hp : GraphProblem P (.inr o))
    (hx : Ordinary P (.inr o) x X) (hy : Ordinary P (.inr o) y Y) :
    ∃ M : Moves P (.inr o) x y X Y, ∀ i v w, |M.dφ i v - M.dφ i w| ≤ 1 := by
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
    fun j ↦ ⟨hx.2.2.2 j,hy.2.2.2 j,hd j⟩,?_,?_,?_,fun i ↦ ⟨anchor i,rfl,rfl⟩,?_,?_,?_⟩,fun i v w ↦ (follow i w v).1⟩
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

omit [Fintype G] in
private theorem cheapest (h : ∃ y Y, Labelled P (.inr o) y Y) :
    ∃ y Y, Labelled P (.inr o) y Y ∧
      ∀ z Z, Labelled P (.inr o) z Z → P.cost Y ≤ P.cost Z := by
  let I := ↥(Finset.Icc P.lo P.hi) × (∀ i, Fin (P.table i).size)
  let f : I → ℚ := fun i ↦ evaluate P.price.val i.1.val + ∑ j, ((P.table j).row (i.2 j)).c
  let S : Set ℚ := {v | ∃ z Z, Labelled P (.inr o) z Z ∧ P.cost Z = v}
  have finite : S.Finite := by
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨z,Z,hz,rfl⟩
    obtain ⟨l,u,off⟩ := hz.1.2
    choose b eq using off
    refine ⟨(⟨Z.x,mem_Icc.mpr ⟨l,u⟩⟩,b),?_⟩
    simp [f,eq,TableGraph.cost]
  obtain ⟨z,Z,hz⟩ := h
  obtain ⟨v,hv,best⟩ := finite.toFinset.exists_min_image id
    ⟨_,finite.mem_toFinset.mpr ⟨z,Z,hz,rfl⟩⟩
  obtain ⟨y,Y,hy,rfl⟩ := finite.mem_toFinset.mp hv
  exact ⟨y,Y,hy,fun _ W hw ↦ best _ (finite.mem_toFinset.mpr ⟨_,W,hw,rfl⟩)⟩

theorem potentialProximity : PotentialProximity := by
  intro G _ _
  refine ⟨fun _ h ex ↦ ex.splitting h,?_⟩
  intro n e k P o x X hp hx hm target
  obtain ⟨y,Y,hy,best⟩ := cheapest target
  obtain ⟨M,pair⟩ := levelMoves hp hx hy.1
  obtain ⟨s,U,hlen,hu,label,cost⟩ := M.shortApplication hp hx hy.1 hm hy.2
  refine ⟨_,U,⟨hu.1,label⟩,fun _ _ h ↦ cost.trans (best _ _ h),?_⟩
  intro i j
  simp only [Pi.add_apply,add_sub_cancel_left,Finset.sum_apply,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s := s) fun a _ ↦ pair a i j
  simp at h
  exact h.trans (by omega)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
