import GroupOptimization.Minimization.SolverProgram

/-!
# Inlined evaluators on a restricted domain

The register program can replace a direct oracle by a computed objective.
The evaluator takes a mask known to be legal. Both its cost and the size
of its result are bounded in terms of the raw replies it actually reads.
-/

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape

universe w

variable {Ω Ω' : Type w} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
variable {n : Ω → ℕ} {R : Ω → ℕ → ℕ}
variable {L K : ∀ u, Finset (Finset (Fin (n u)))} {f : ∀ u, Finset (Fin (n u)) → ℚ}

/-- A replacement for the oracle instruction, including all workspace and queries.
The caller proves that the mask is legal. -/
structure EvaluatesOn (E : Env Ω) (L : ∀ u, Finset (Finset (Fin (n u))))
    (f : ∀ u, Finset (Fin (n u)) → ℚ) (R : Ω → ℕ → ℕ) : Prop where
  growth : Growth E R
  query : ∀ {Ω' : Type w} {D : Env Ω'} {π : Ω' → Ω}, Lift D E π →
    ∀ {X : ∀ i, Finset (Fin (n (π i)))}, SP D (fun i ↦ .mask (X i)) →
      (∀ i, X i ∈ L (π i)) →
        Run D (fun i ↦ .rat (f (π i) (X i)))
          (fun i B ↦ ratSize (f (π i) (X i)) ≤ R (π i) B)

theorem Access.evaluatesOn (h : Access E L f) : EvaluatesOn E L f (fun _ B ↦ B) :=
  ⟨Growth.budget, fun l _ hx legal ↦ (h.pull l).query hx legal⟩

namespace EvaluatesOn

theorem pull (h : EvaluatesOn E L f R) (l : Lift D E π) :
    EvaluatesOn D (fun i ↦ L (π i)) (fun i ↦ f (π i)) (fun i ↦ R (π i)) :=
  ⟨h.growth.pull l, fun r ↦ h.query (r.trans l)⟩

theorem restrict (h : EvaluatesOn E L f R) (sub : ∀ u, K u ⊆ L u) :
    EvaluatesOn E K f R :=
  ⟨h.growth, fun l _ hx legal ↦ h.query l hx fun i ↦ sub _ (legal i)⟩

theorem pinned (h : EvaluatesOn E L f R) (P Q : ∀ u, Finset (Fin (n u))) :
    EvaluatesOn E (fun u ↦ pin (L u) (P u) (Q u)) f R :=
  h.restrict fun _ _ hx ↦ (mem_pin.mp hx).1

variable {T : ∀ u, Table (Fin (n u))} {b : Ω → ℚ}

theorem price (h : EvaluatesOn E L f R) (ht : SP E (fun u ↦ .table (T u)))
    (legal : ∀ u Y, Y ∈ (T u).samples (List.finRange (n u)) → Y ∈ L u) :
    SP E (fun u ↦ .rat ((T u).price (List.finRange (n u)) (f u))) := by
  have hs := ht.samples
  have hb := hs.listMap (B := fun _ ↦ ℚ) (f := f) (d := fun _ ↦ Value.rat) fun _ l hi ↦
    (h.query l hi fun i ↦ legal i.1 _ (List.get_mem _ _)).forget
  exact hb.envelopeQ
theorem extension (h : EvaluatesOn E L f R) (ht : SP E (fun u ↦ .table (T u)))
    (legal : ∀ u X, (T u).inside X ∈ L u)
    (hb : SP E (fun u ↦ .rat (b u))) (hw : Small E.N E.pre (fun u ↦ ratSize (b u))) :
    Evaluates E (fun u ↦ (T u).extend (f u) (b u))
      (fun u B ↦ 10 * (R u B + ratSize (b u) + n u + 8)) := by
  refine ⟨(Growth.const 10).mul (((h.growth.add (.small hw)).add
    (.time ht.fst.len.idx_time)).add (.const 8)), ?_⟩
  intro Ω' D π l X hx
  have hi := (ht.pull l).inside hx
  have ha := h.query l hi fun u ↦ legal _ _
  refine ha.assign fun F r hy hseen ↦ ?_
  have htwo := (Run.oneQ F).addQ (.oneQ F)
  have htb := htwo.mulQ (hb.pull (r.trans l))
  have hl := hy.subQ (htb.mulQ (hi.card.castQ.pull r))
  have hr := htb.mulQ ((hx.union (ht.fst.pull l)).card.castQ.pull r)
  have he := (hl.addQ hr).congr (y := fun u ↦
    .rat ((T (π u)).extend (f (π u)) (b (π u)) (X u))) fun _ ↦ by
      simp only [Table.extend, shifted, one_add_one_eq_two, id_eq]
  exact he.inherited fun u B t ↦ extension_size _ _ _ _ _ (hseen u B t)

end EvaluatesOn

end GroupOptimization.GroupSFM.Machine
