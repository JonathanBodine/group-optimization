import GeneralDeltaIP.CliqueForest.Basic

/-! # Switching gains and contracting zero-gain forests -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Matrix
open scoped Classical

variable {E M I : Type} {U : Space E} {k n : ℕ} {a b : I → M}
    {C : Node n → Set M} {J F : Set I} {q : Link n → I} {h : I → Bits (Fin k)}

/-- Absorb a vertex shift of the gain into the vertex potential. -/
theorem GraphList.shift (graph : GraphList U a b h) (θ : M → Bits (Fin k)) :
    GraphList U a b (fun e ↦ h e + θ (a e) + θ (b e)) := by
  obtain ⟨r,read,lift⟩ := graph
  have eq (p : Bits M) (u : Bits (Fin k)) (e : I) :
      p (a e) + θ (a e) ⬝ᵥ u + (p (b e) + θ (b e) ⬝ᵥ u) =
        p (a e) + p (b e) + (θ (a e) ⬝ᵥ u + θ (b e) ⬝ᵥ u) := add_add_add_comm ..
  refine ⟨r,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,val⟩ := read x hx
    refine ⟨fun i ↦ p i + θ i ⬝ᵥ u,u,?_⟩
    intro e
    rw [val,eq,add_dotProduct,add_dotProduct,add_assoc (h e ⬝ᵥ u),
      add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  intro p u
  obtain ⟨x,hx,val⟩ := lift (fun i ↦ p i + θ i ⬝ᵥ u) u
  refine ⟨x,hx,?_⟩
  intro e
  rw [val,eq,add_dotProduct,add_dotProduct]
  ac_rfl

theorem Shape.extend (shape : Shape a b C J q) (p : Bits (Node n)) :
    ∃ y : Bits M, ∀ i, ∀ m ∈ C i, y m = p i := by
  refine ⟨fun m ↦ if h : ∃ i, m ∈ C i then p h.choose else 0,?_⟩
  intro i m hm
  have hit : ∃ j, m ∈ C j := ⟨i,hm⟩
  simp only [dite_eq_left hit]
  exact congrArg p (by
    by_contra ne
    exact Set.disjoint_left.mp (shape.apart ne) hit.choose_spec hm)

theorem Shape.read_link (shape : Shape a b C J q) {p : Bits (Node n)} {y : Bits M}
    (eq : ∀ i, ∀ m ∈ C i, y m = p i) (j : Link n) :
    y (a (q j)) + y (b (q j)) = p (src j) + p (dst j) := by
  rcases shape.cross j with ⟨ha,hb⟩|⟨hb,ha⟩
  · rw [eq _ _ ha,eq _ _ hb]
  rw [eq _ _ hb,eq _ _ ha,add_comm]

/-- For a zero-gain forest, pinning its labels imposes exactly constancy
on each branch. The unused vertices may be given arbitrary potentials. -/
theorem Forest.contract (forest : Forest a b J F) (shape : Shape a b C J q)
    (graph : GraphList U a b h) (zero : ∀ e ∈ F, h e = 0) :
    ∃ P, GraphList (center U P) src dst (fun j ↦ h (q j)) := by
  obtain ⟨r,read,lift⟩ := graph
  refine ⟨r '' F,r ∘ q,?_,?_⟩
  · intro x hx
    obtain ⟨y,u,val⟩ := read x hx.1
    have agree (e) (he : e ∈ F) : y (a e) = y (b e) := by
      have bit := (Wing.mem_center_iff.mp hx).2 _ (Set.mem_image_of_mem r he)
      rw [val,zero e he,zero_dotProduct,add_zero] at bit
      exact add_right_cancel (bit.trans (CharTwo.add_self_eq_zero _).symm)
    choose v hv using shape.active
    have same := shape.connected y (forest.span y agree)
    refine ⟨fun i ↦ y (v i),u,?_⟩
    intro j
    rw [Function.comp_apply,val,shape.read_link (p := fun i ↦ y (v i))
      (fun i m hm ↦ same i m hm _ (hv i))]
  intro p u
  obtain ⟨y,eq⟩ := shape.extend p
  obtain ⟨x,hx,val⟩ := lift y u
  refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    obtain ⟨i,ha,hb⟩ := shape.within e (forest.sub he)
    rw [val,eq i _ ha,eq i _ hb,zero e he,zero_dotProduct,add_zero,CharTwo.add_self_eq_zero]
  intro j
  rw [Function.comp_apply,val,shape.read_link eq]

theorem contractForest : ContractForest := by
  intro E I M _ _ _ k n U a b h C J F q θ graph shape forest gains
  apply forest.contract shape (graph.shift θ)
  intro e he
  rw [gains e he,add_assoc]
  funext t
  exact CharTwo.add_self_eq_zero ((θ (a e) + θ (b e)) t)

end GroupOptimization.GeneralDeltaIP.Clique
