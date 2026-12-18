import GroupOptimization.Minimization.EvaluatesOn

/-!
# A uniform output-width bound for a computed evaluator

Expose a legal mask as an extra machine argument. The width theorem for this
single program bounds its result uniformly, even in further extended contexts.
Thus the exponent is fixed before any call or iteration takes place.
-/

namespace GroupOptimization.GroupSFM.Machine

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ}
variable {L : ∀ u, Finset (Finset (Fin (n u)))} {f : ∀ u, Finset (Fin (n u)) → ℚ}

private abbrev Arguments (L : ∀ u, Finset (Finset (Fin (n u)))) :=
  (u : Ω) × {X : Finset (Fin (n u)) // X ∈ L u}

private def withMask (E : Env Ω) (L : ∀ u, Finset (Finset (Fin (n u)))) (hn : Time E.N n) :
    Env (Arguments L) := by
  refine ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1, fun i ↦ .pair (E.src i.1) (.mask i.2.val),
    fun i ↦ E.pre i.1, ?_, ?_⟩
  · simp only [Value.words, Value.mask_words]
    exact ((E.words.add ((hn.add hn).add (.const 1))).add (.const 1)).pull Sigma.fst
  · simp only [Value.width, Value.mask_width]
    exact (E.width.max (.const 0)).pull Sigma.fst

theorem EvaluatesOn.build (hn : SP E (fun u ↦ .idx (n u)))
    (body : ∀ {Ω' : Type w} {D : Env Ω'} {π : Ω' → Ω}, Lift D E π →
      ∀ {X : ∀ i, Finset (Fin (n (π i)))}, SP D (fun i ↦ .mask (X i)) →
        (∀ i, X i ∈ L (π i)) → SP D (fun i ↦ .rat (f (π i) (X i)))) :
    ∃ R, EvaluatesOn E L f R := by
  let A := withMask E L hn.idx_time
  have hi : SP A (fun i ↦ .pair (E.src i.1) (.mask i.2.val)) := Run.arg A
  have hl : Lift A E Sigma.fst := ⟨fun _ ↦ rfl, rfl, fun _ _ t ↦ t, hi.fst⟩
  obtain ⟨d, h⟩ := (body hl hi.snd fun i ↦ i.2.property).width
  refine ⟨fun u B ↦ (E.N u + B + 2)^d, ⟨?_, ?_⟩⟩
  · exact ((Growth.time (Small.base (N := E.N)) : Growth E (fun u _ ↦ E.N u)).add
      .budget |>.add (.const 2)).pow d
  · intro Ω' D π l X hx legal
    let σ : Ω' → Arguments L := fun i ↦ ⟨π i, X i, legal i⟩
    have k : Lift D A σ := ⟨l.oracle, l.dim, l.pre, l.src.both hx⟩
    exact (h.pull k).weaken fun _ _ t ↦ t.2

theorem Evaluates.build (hn : SP E (fun u ↦ .idx (n u)))
    (body : ∀ {Ω' : Type w} {D : Env Ω'} {π : Ω' → Ω}, Lift D E π →
      ∀ {X : ∀ i, Finset (Fin (n (π i)))}, SP D (fun i ↦ .mask (X i)) →
        SP D (fun i ↦ .rat (f (π i) (X i)))) :
    ∃ R, Evaluates E f R := by
  obtain ⟨R, ev⟩ := EvaluatesOn.build (f := f) (L := fun _ ↦ Finset.univ) hn
    fun l _ hx _ ↦ body l hx
  exact ⟨R, ev.growth, fun l _ hx ↦ ev.query l hx fun _ ↦ Finset.mem_univ _⟩

end GroupOptimization.GroupSFM.Machine
