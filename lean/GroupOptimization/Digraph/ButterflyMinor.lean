module

public import GroupOptimization.Statements.FenceClosure

/-!
# Directed paths into branch sets

Each arc starts at the root of its source branch set. All subsequent vertices on the
route belong to the target branch set. Such models compose, even when several routes
merge before reaching the root. In a finite digraph they give butterfly minors.
-/

@[expose] public section

namespace GroupOptimization.FenceClosure

open GroupOptimization.DirectedPaths Relation

universe u v w

variable {V : Type u} {W : Type v} {Z : Type w}
variable {D : Digraph V} {H : Digraph W} {K : Digraph Z}

/-- Only positions after the start are required to lie in the specified set. -/
abbrev Route (D : Digraph V) (A : Set V) := ReflTransGen (fun x y ↦ D.Adj x y ∧ y ∈ A)

theorem Route.mono {A B : Set V} {x y : V} (p : Route D A x y) (sub : A ⊆ B) :
    Route D B x y := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1, sub h.2⟩

/-- An inward-directed branch set for each vertex, with all departures from its root. -/
structure InModel (D : Digraph V) (H : Digraph W) where
  bag : W → Set V
  root : W → V
  mem : ∀ w, root w ∈ bag w
  unique : ∀ {x i j}, x ∈ bag i → x ∈ bag j → i = j
  route : ∀ {i j}, H.Adj i j → Route D (bag j) (root i) (root j)

theorem InModel.root_injective (M : InModel D H) : Function.Injective M.root := by
  intro x y h
  exact M.unique (M.mem x) (h ▸ M.mem y)

theorem InModel.liftRoute (M : InModel D H) {A : Set W} {x y : W} (p : Route H A x y) :
    Route D {v | ∃ a ∈ A, v ∈ M.bag a} (M.root x) (M.root y) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (Route.mono (M.route h.1) fun _ hv ↦ ⟨_, h.2, hv⟩)

def InModel.comp (M : InModel D H) (N : InModel H K) : InModel D K where
  bag k := {v | ∃ a ∈ N.bag k, v ∈ M.bag a}
  root k := M.root (N.root k)
  mem k := ⟨_, N.mem k, M.mem _⟩
  unique := by
    rintro _ _ _ ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    exact N.unique ha (M.unique hx hy ▸ hb)
  route h := M.liftRoute (N.route h)

private noncomputable def ButterflyStep.proj {G : Digraph V} (b : ButterflyStep G)
    (v : V) : {x // x ≠ b.tail} := by
  classical exact if h : v = b.tail then ⟨b.head, b.distinct.symm⟩ else ⟨v, h⟩

private theorem ButterflyStep.proj_of_ne {G : Digraph V} (b : ButterflyStep G)
    {v : V} (h : v ≠ b.tail) : (b.proj v).val = v := by
  simp [ButterflyStep.proj, h]

private theorem ButterflyStep.proj_tail {G : Digraph V} (b : ButterflyStep G) :
    (b.proj b.tail).val = b.head := by simp [ButterflyStep.proj]

private theorem ButterflyStep.adj_proj {G : Digraph V} (b : ButterflyStep G)
    {x y : V} (h : G.Adj x y) (hne : b.proj x ≠ b.proj y) :
    b.contract.Adj (b.proj x) (b.proj y) := by
  refine ⟨hne, ?_⟩
  by_cases hx : x = b.tail
  · subst x
    have hy : y ≠ b.tail := fun hh ↦ hne (congrArg b.proj hh.symm)
    exact Or.inr (Or.inl ⟨b.proj_tail, by simpa only [b.proj_of_ne hy] using h⟩)
  · by_cases hy : y = b.tail
    · subst y
      exact Or.inr (Or.inr ⟨b.proj_tail, by simpa only [b.proj_of_ne hx] using h⟩)
    · exact Or.inl (by simpa only [b.proj_of_ne hx, b.proj_of_ne hy] using h)

private theorem ButterflyStep.lift_adj {G : Digraph V} (b : ButterflyStep G)
    {x y : {v // v ≠ b.tail}} (h : b.contract.Adj x y) :
    ∃ a c, G.Adj a c ∧ b.proj a = x ∧ b.proj c = y := by
  have fixed (z : {v // v ≠ b.tail}) : b.proj z.val = z := Subtype.ext (b.proj_of_ne z.property)
  rcases h.2 with hh | ⟨he, hh⟩ | ⟨he, hh⟩
  · exact ⟨_, _, hh, fixed _, fixed _⟩
  · exact ⟨_, _, hh, Subtype.ext (b.proj_tail.trans he.symm), fixed _⟩
  · exact ⟨_, _, hh, fixed _, Subtype.ext (b.proj_tail.trans he.symm)⟩

/-- Nonroots have one successor in their own fiber, at strictly smaller rank. -/
private structure ForestReduction (G : Digraph V) (H : Digraph W) where
  owner : V → W
  root : W → V
  section_root : ∀ w, owner (root w) = w
  depth : V → ℕ
  next : ∀ x, x ≠ root (owner x) →
    ∃ y, G.Adj x y ∧ owner y = owner x ∧ depth y < depth x ∧ ∀ z, G.Adj x z → z = y
  loopless : ∀ x, ¬ G.Adj x x
  sound : ∀ {x y}, G.Adj x y → owner x = owner y ∨ H.Adj (owner x) (owner y)
  covers : ∀ {a b}, H.Adj a b → ∃ x y, G.Adj x y ∧ owner x = a ∧ owner y = b

private theorem ForestReduction.contracts [Fintype V] (M : ForestReduction D H)
    (hH : ∀ w, ¬ H.Adj w w) : ButterflyContractsTo H D := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hall : ∀ v, M.root (M.owner v) = v
    · let e : V ≃ W := ⟨M.owner, M.root, hall, M.section_root⟩
      apply ButterflyContractsTo.iso (e := ⟨e, ?_⟩)
      intro x y
      change H.Adj (M.owner x) (M.owner y) ↔ D.Adj x y
      constructor
      · intro ha
        obtain ⟨a, b, hab, hx, hy⟩ := M.covers ha
        rwa [e.injective hx, e.injective hy] at hab
      · intro ha
        exact (M.sound ha).resolve_left (fun he ↦ M.loopless _ (e.injective he ▸ ha))
    · obtain ⟨x, hx⟩ := Classical.not_forall.mp hall
      obtain ⟨y, hxy, hown, hlt, huniq⟩ := M.next _ (Ne.symm hx)
      let b : ButterflyStep D := ⟨x, y, fun hh ↦ (hh ▸ hlt).false, hxy, Or.inl huniq⟩
      have hnroot (w : W) : M.root w ≠ b.tail := by
        intro hh
        change M.root w = x at hh
        exact hx (by rw [← hh, M.section_root])
      have owner (z : V) : M.owner (b.proj z).val = M.owner z := by
        by_cases hz : z = b.tail
        · subst z; simpa only [b.proj_tail] using hown
        · rw [b.proj_of_ne hz]
      have depth (z : V) : M.depth (b.proj z).val ≤ M.depth z := by
        by_cases hz : z = b.tail
        · subst z; simpa only [b.proj_tail] using hlt.le
        · rw [b.proj_of_ne hz]
      apply ButterflyContractsTo.step b
      let U := {z : V // z ≠ b.tail}
      have small : Fintype.card U < n := by
        rw [← hn]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun hs ↦ by obtain ⟨z, hz⟩ := hs b.tail; exact z.property hz)
      refine ih _ small (V := U) (D := b.contract) ?_ rfl
      refine {
        owner := fun z ↦ M.owner z.val
        root := fun w ↦ ⟨M.root w, hnroot w⟩
        section_root := M.section_root
        depth := fun z ↦ M.depth z.val
        loopless := fun z hh ↦ hh.1 rfl
        next := ?_
        sound := ?_
        covers := ?_ }
      · intro z hne
        obtain ⟨a, hza, hoa, hda, hua⟩ := M.next z.val (fun hh ↦ hne (Subtype.ext hh))
        have hd := lt_of_le_of_lt (depth a) hda
        have fixed : b.proj z.val = z := Subtype.ext (b.proj_of_ne z.property)
        have diff : b.proj z.val ≠ b.proj a := by
          rw [fixed]; intro hh; rw [← hh] at hd; exact hd.false
        refine ⟨b.proj a, fixed ▸ b.adj_proj hza diff, (owner a).trans hoa, hd, ?_⟩
        intro w hzw
        rcases hzw.2 with hh | ⟨he, hh⟩ | ⟨he, hh⟩
        · exact Subtype.ext ((b.proj_of_ne w.property).symm ▸
            congrArg (fun v ↦ (b.proj v).val) (hua _ hh))
        · have hw : w.val = b.head := huniq _ hh
          exact False.elim (hzw.1 (Subtype.ext (he.trans hw.symm)))
        · have ha : b.tail = a := hua _ hh
          exact Subtype.ext (he.trans (ha ▸ b.proj_tail.symm))
      · intro z w hh
        obtain ⟨a, c, hac, ha, hc⟩ := b.lift_adj hh
        simpa only [← ha, ← hc, owner] using M.sound hac
      · intro a c hac
        obtain ⟨p, q, hpq, hp, hq⟩ := M.covers hac
        have diff : b.proj p ≠ b.proj q := by
          intro hh
          have he := congrArg (fun z ↦ M.owner z.val) hh
          simp only [owner, hp, hq] at he
          exact hH _ (he ▸ hac)
        exact ⟨_, _, b.adj_proj hpq diff, (owner p).trans hp, (owner q).trans hq⟩

private def Steps (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, R x z ∧ Steps R n z y

private theorem steps_reach {R : V → V → Prop} {x y : V} {n : ℕ}
    (h : Steps R n x y) : ReflTransGen R x y := by
  induction n generalizing x with
  | zero => exact (show x = y from h) ▸ ReflTransGen.refl
  | succ n ih =>
    obtain ⟨z, hx, hy⟩ := h
    exact (ih hy).head hx

private theorem reach_steps {R : V → V → Prop} {x y : V} (h : ReflTransGen R x y) :
    ∃ n, Steps R n x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, _, h, hn⟩

theorem InModel.hasButterflyMinor [Finite V] (M : InModel D H) (hH : ∀ w, ¬ H.Adj w w) :
    HasButterflyMinor D H := by
  classical
  let R (w : W) (x y : V) := D.Adj x y ∧ y ∈ M.bag w
  let S : Set V := {v | ∃ w, v ∈ M.bag w ∧ ReflTransGen (R w) v (M.root w)}
  let f (x : S) := x.property.choose
  have spec (x : S) : x.val ∈ M.bag (f x) ∧ ReflTransGen (R (f x)) x.val (M.root (f x)) :=
    x.property.choose_spec
  let root (w : W) : S := ⟨M.root w, w, M.mem w, .refl⟩
  have fr (w : W) : f (root w) = w := M.unique (spec _).1 (M.mem w)
  let depth (x : S) := Nat.find (reach_steps (spec x).2)
  have next (x : S) (hne : x ≠ root (f x)) :
      ∃ z : S, D.Adj x.val z.val ∧ f z = f x ∧ depth z < depth x := by
    have path : Steps (R (f x)) (depth x) x.val (M.root (f x)) :=
      Nat.find_spec (reach_steps (spec x).2)
    cases hn : depth x with
    | zero =>
      rw [hn] at path
      exact (hne (Subtype.ext path)).elim
    | succ k =>
      rw [hn] at path
      obtain ⟨v, hv, ht⟩ := path
      let z : S := ⟨v, f x, hv.2, steps_reach ht⟩
      have hz : f z = f x := M.unique (spec _).1 hv.2
      have bound : depth z ≤ k := Nat.find_min' _ (by rw [hz]; exact ht)
      exact ⟨z, hv.1, hz, Nat.lt_succ_of_le bound⟩
  let parent (x : S) := if h : x ≠ root (f x) then (next x h).choose else x
  have ps (x : S) (h : x ≠ root (f x)) :
      D.Adj x.val (parent x).val ∧ f (parent x) = f x ∧ depth (parent x) < depth x := by
    simpa only [parent, dite_eq_left h] using (next x h).choose_spec
  let G : Digraph S := ⟨fun x y ↦ (x ≠ root (f x) ∧ y = parent x) ∨
    (x = root (f x) ∧ D.Adj x.val y.val ∧ H.Adj (f x) (f y))⟩
  have irr (x : S) : ¬ G.Adj x x := by
    rintro (⟨hx, he⟩ | ⟨_, _, ha⟩)
    · have := (ps x hx).2.2; rw [← he] at this; exact this.false
    · exact hH _ ha
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨S, ⟨G, irr⟩, ?_, ForestReduction.contracts (M := ?_) hH⟩
  · rintro x y (⟨hx, rfl⟩ | ⟨_, ha, _⟩)
    · exact (ps x hx).1
    · exact ha
  · refine { owner := f, root := root, section_root := fr, depth := depth, loopless := irr,
             next := ?_, covers := ?_, sound := ?_ }
    · intro x hx
      refine ⟨parent x, Or.inl ⟨hx, rfl⟩, (ps x hx).2.1, (ps x hx).2.2, ?_⟩
      rintro z (⟨_, he⟩ | ⟨he, _, _⟩)
      · exact he
      · exact (hx he).elim
    · rintro x y (⟨hx, rfl⟩ | ⟨_, _, h⟩)
      · exact Or.inl (ps x hx).2.1.symm
      · exact Or.inr h
    · intro a b hab
      rcases (M.route hab).cases_head with he | ⟨z, hz, tail⟩
      · exact (hH _ (M.root_injective he ▸ hab)).elim
      · let y : S := ⟨z, b, hz.2, tail⟩
        have hy : f y = b := M.unique (spec _).1 hz.2
        exact ⟨root a, y, Or.inr ⟨by rw [fr], hz.1, by rwa [fr, hy]⟩, fr _, hy⟩

end GroupOptimization.FenceClosure
