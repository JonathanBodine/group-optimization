import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalks
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.PlanarThreeTerminalNetworks
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Potentials.Definitions
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.TwoVariableSystems

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-- Theorem 12.5 with the register bound proved in Appendix G.4. The same run supplies
the tension network used in Section 16.1 and the flow network used in Appendix Q.3. -/
theorem planarThreeTerminalNetworksStrong :
    ∃ (program : Program) (d e : ℕ), ∀ (ρ : ℕ) (Ω : Finset Triple) (order : Fin Ω.card ≃ ↥Ω)
      (f : Triple → WithTop ℤ), 1 ≤ ρ → Ω.Nonempty →
      (∃ l u, (↑Ω : Set Triple) = SignedCycles.traceBox l u ∧ ∀ i, u i - l i ≤ 2 * (ρ : ℤ)) →
      (∀ ξ, f ξ ≠ ⊤ ↔ ξ ∈ Ω) → SignedCycles.RootInequalities f ↑Ω true →
      StrongRun program d e Ω.card (SignedCycles.networkInput ρ Ω order f) fun out ↦
        ∃ ξ₀ f₀ N M, SignedCycles.Represents ρ Ω f ξ₀ f₀ N M ∧
          out = .pair (.pair (.integerVector ξ₀) (.rat f₀)) (.pair N.output M.output) := by
  exact planarThreeTerminalNetworks

namespace potentialsWithTables_aux_data

open Finset

section Replacement

variable {V E U A J : Type} {G : SignedGraph V E} {H : SignedGraph U A}

/-- Signed networks meet only at the original vertices. The sign product
between any two distinct placed terminals is already present in the old graph. -/
private structure potentialsWithTablesStrong_aux_replacement
    (G : SignedGraph V E) (H : SignedGraph U A) (e : V ↪ U)
    (D : J → Set U) (s : J → U → ℤˣ) : Prop where
  privateSites : ∀ x, x ∉ Set.range e → ∀ i j, x ∈ D i → x ∈ D j → i = j
  terminals : ∀ j v w, e v ∈ D j → e w ∈ D j → v ≠ w →
    ∃ a, G.Joins a v w ∧ G.σ a = s j (e v) * s j (e w)
  edges : ∀ a x y, H.Joins a x y →
    (∃ b v w, e v = x ∧ e w = y ∧ G.Joins b v w ∧ G.σ b = H.σ a) ∨
    ∃ j, x ∈ D j ∧ y ∈ D j ∧ H.σ a = s j x * s j y

variable {e : V ↪ U} {D : J → Set U} {s : J → U → ℤˣ}

/-- Use one common sign per network. The identity character extends a
balancing of an induced subgraph, and the trivial character extends a
colouring constant on connected components. -/
private theorem potentialsWithTablesStrong_aux_extend
    (rep : potentialsWithTablesStrong_aux_replacement G H e D s)
    (φ : ℤˣ →* ℤˣ) (X : Set U) (f : V → ℤˣ)
    (compat : ∀ a v w, e v ∈ X → e w ∈ X → G.Joins a v w → φ (G.σ a) = f v * f w) :
    ∃ g : U → ℤˣ, (∀ v, e v ∈ X → g (e v) = f v) ∧
      ∀ a x y, x ∈ X → y ∈ X → H.Joins a x y → φ (H.σ a) = g x * g y := by
  have common (j : J) : ∃ z : ℤˣ, ∀ v, e v ∈ X → e v ∈ D j →
      f v = φ (s j (e v)) * z := by
    by_cases has : ∃ v, e v ∈ X ∧ e v ∈ D j
    · obtain ⟨w,hw,hd⟩ := has
      refine ⟨φ (s j (e w)) * f w,?_⟩
      intro v xv dv
      by_cases eq : v = w
      · subst v
        rw [← mul_assoc,Int.units_mul_self,one_mul]
      obtain ⟨a,join,sign⟩ := rep.terminals j v w dv hd eq
      have eq := compat a v w xv hw join
      rw [sign,map_mul] at eq
      rw [← mul_assoc,eq,mul_assoc,Int.units_mul_self,mul_one]
    · exact ⟨1,fun v xv dv ↦ (has ⟨v,xv,dv⟩).elim⟩
  choose z hz using common
  have assign (x : U) : ∃ c : ℤˣ, (∀ v, e v = x → c = f v) ∧
      (∀ j, x ∈ X → x ∈ D j → c = φ (s j x) * z j) := by
    by_cases old : x ∈ Set.range e
    · obtain ⟨v,rfl⟩ := old
      exact ⟨f v,fun w h ↦ congrArg f (e.injective h).symm,fun j ↦ hz j v⟩
    by_cases belongs : ∃ i, x ∈ D i
    · obtain ⟨i,hi⟩ := belongs
      refine ⟨φ (s i x) * z i,fun v h ↦ (old ⟨v,h⟩).elim,?_⟩
      intro j _ hj
      rw [rep.privateSites x old i j hi hj]
    exact ⟨1,fun v h ↦ (old ⟨v,h⟩).elim,fun j _ hj ↦ (belongs ⟨j,hj⟩).elim⟩
  choose g old site using assign
  refine ⟨g,fun v _ ↦ old _ v rfl,?_⟩
  intro a x y hx hy join
  rcases rep.edges a x y join with ⟨b,v,w,rfl,rfl,hb,eq⟩|⟨j,dx,dy,eq⟩
  · rw [← eq,old _ v rfl,old _ w rfl,compat _ _ _ hx hy hb]
  rw [site _ j hx dx,site _ j hy dy,eq,map_mul,mul_mul_mul_comm,
    Int.units_mul_self,mul_one]

private theorem potentialsWithTablesStrong_aux_connected
    (rep : potentialsWithTablesStrong_aux_replacement G H e D s) (v w : V)
    (path : Relation.ReflTransGen (fun x y ↦ ∃ a, H.Joins a x y) (e v) (e w)) :
    Relation.ReflTransGen (fun x y ↦ ∃ a, G.Joins a x y) v w := by
  let reaches := Relation.ReflTransGen (fun x y ↦ ∃ a, G.Joins a x y) v
  let f := fun u ↦ if reaches u then (1 : ℤˣ) else -1
  have constant : ∀ a x y, e x ∈ (Set.univ : Set U) → e y ∈ Set.univ → G.Joins a x y →
      (1 : ℤˣ →* ℤˣ) (G.σ a) = f x * f y := by
    intro a x y _ _ join
    have iff : reaches x ↔ reaches y :=
      ⟨fun h ↦ h.tail ⟨a,join⟩,fun h ↦ h.tail ⟨a,Or.symm join⟩⟩
    have equal : f x = f y := by simp only [f,iff]
    rw [equal, Int.units_mul_self]
    rfl
  obtain ⟨g,old,edge⟩ := potentialsWithTablesStrong_aux_extend rep 1 Set.univ f constant
  have spread (u : U) (walk : Relation.ReflTransGen (fun x y ↦ ∃ a, H.Joins a x y) (e v) u) :
      g (e v) = g u := by
    induction walk with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨a,join⟩ := step
      have mul := edge a _ _ trivial trivial join
      exact ih.trans (mul_right_cancel (mul.symm.trans (Int.units_mul_self _).symm))
  have eq := spread _ path
  rw [old v trivial,old w trivial] at eq
  have hv : reaches v := .refl
  by_contra no
  have hn : ¬ reaches w := no
  simp [f,hv,hn] at eq

private theorem potentialsWithTablesStrong_aux_rotate (i : Fin n) :
    finRotate n i = SignedGraph.next i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Fin.ext
    rw [coe_finRotate]
    change _ = (i.val + 1) % (n+1)
    split
    · subst i; simp
    · rw [Nat.mod_eq_of_lt (by
        have h := Fin.lt_last_iff_ne_last.mpr (by assumption : i ≠ Fin.last n)
        exact Nat.succ_lt_succ h)]

private theorem potentialsWithTablesStrong_aux_cycle [Fintype V] [Fintype E]
    (rep : potentialsWithTablesStrong_aux_replacement G H e D s)
    (simple : ∀ a, G.left a ≠ G.right a)
    (C : H.Cycle) (neg : C.Unbalanced) :
    ∃ B : G.Cycle, B.Unbalanced ∧ Set.range B.vertex ⊆ e ⁻¹' (Set.range C.vertex) := by
  let X := Set.range C.vertex
  let L : Cut.PortGraph V E Empty (ZMod 2) := ⟨G,simple,Empty.elim,Empty.elim,∅,0,0⟩
  by_contra no
  -- Lemma I.2 gives a compatible signing in the absence of an unbalanced cycle.
  obtain ⟨σ,sign⟩ := (Cut.unbalancedClosedWalks L).2.1 (e ⁻¹' X) no
  let f := fun v ↦ if hv : e v ∈ X then σ ⟨v,hv⟩ else 1
  have compat : ∀ a v w, e v ∈ X → e w ∈ X → G.Joins a v w →
      (MonoidHom.id ℤˣ) (G.σ a) = f v * f w := by
    intro a v w hv hw join
    simp only [f,hv,hw,dite_true,MonoidHom.id_apply]
    exact sign a ⟨v,hv⟩ ⟨w,hw⟩ join
  obtain ⟨g,_,edge⟩ := potentialsWithTablesStrong_aux_extend rep _ X f compat
  let h := fun i ↦ g (C.vertex i)
  have values (i) : H.σ (C.edge i) = h i * h (finRotate C.length i) := by
    rw [potentialsWithTablesStrong_aux_rotate]
    exact edge _ _ _ (Set.mem_range_self _) (Set.mem_range_self _) (C.follows i)
  unfold SignedGraph.Cycle.Unbalanced at neg
  simp_rw [values] at neg
  rw [prod_mul_distrib,Equiv.prod_comp (finRotate C.length) h,Int.units_mul_self] at neg
  exact (by decide : (1 : ℤˣ) ≠ -1) neg

private theorem potentialsWithTablesStrong_aux_packing [Fintype V] [Fintype E] {q : ℕ}
    (rep : potentialsWithTablesStrong_aux_replacement G H e D s)
    (simple : ∀ a, G.left a ≠ G.right a)
    (bound : ComponentPacking G q) : ComponentPacking H q := by
  rintro x ⟨C,hC,disj⟩
  choose B bad sub using fun i ↦ potentialsWithTablesStrong_aux_cycle rep simple (C i) (hC i).1
  have reaches (i j) : Relation.ReflTransGen (fun v w ↦ ∃ a, H.Joins a v w)
      x (e ((B i).vertex j)) := by
    obtain ⟨k,eq⟩ := sub i (Set.mem_range_self j)
    exact eq ▸ (hC i).2 k
  let v := (B 0).vertex ⟨0,(B 0).positive⟩
  have fromV : Relation.ReflTransGen (fun v w ↦ ∃ a, H.Joins a v w) (e v) x := by
    have rev {a b} (h : Relation.ReflTransGen (fun v w ↦ ∃ r, H.Joins r v w) a b) :
        Relation.ReflTransGen (fun v w ↦ ∃ r, H.Joins r v w) b a := by
      induction h with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨r,hr⟩ := step
        exact ih.head ⟨r,Or.symm hr⟩
    exact rev (reaches 0 ⟨0,(B 0).positive⟩)
  refine bound v ⟨B,fun i ↦ ⟨bad i,fun j ↦ potentialsWithTablesStrong_aux_connected rep
    _ _ (fromV.trans (reaches i j))⟩,?_⟩
  intro i j ne
  exact Set.disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (disj ne) (sub i hi) (sub j hj)

end Replacement

private theorem potentialsWithTablesStrong_aux_sites {N M q : ℕ} (P : Potentials n m t)
    (R : Readings N M) (e : Fin n ↪ Fin N) (D : Fin t → Set (Fin N)) (s : Fin t → Fin N → ℤˣ)
    (bound : ComponentPacking (linkGraph P.bounds.A P.y) q)
    (own : ∀ x, x ∉ Set.range e → ∀ i j, x ∈ D i → x ∈ D j → i = j)
    (ends : ∀ j v, e v ∈ D j → some (v,s j (e v)) ∈ Set.range (P.y j))
    (links : ∀ a x y, (linkGraph R.A Fin.elim0).Joins a x y →
      (∃ b v w, e v = x ∧ e w = y ∧ (linkGraph P.bounds.A P.y).Joins b v w ∧
        (linkGraph P.bounds.A P.y).σ b = (linkGraph R.A Fin.elim0).σ a) ∨
      ∃ j, x ∈ D j ∧ y ∈ D j ∧ (linkGraph R.A Fin.elim0).σ a = s j x * s j y) :
    ComponentPacking (linkGraph R.A Fin.elim0) q := by
  let _ : Finite ℤˣ := Finite.of_injective (fun a ↦ decide (a = (1 : ℤˣ))) (by
    intro a b h
    rcases Int.units_eq_one_or a with rfl|rfl <;>
      rcases Int.units_eq_one_or b with rfl|rfl <;> first | rfl | (revert h; decide))
  let _ : Finite (Link n m t) :=
    Finite.of_injective (fun a ↦ (a.source,a.u,a.v,a.a,a.b)) (by
      rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ eq
      simpa only [Prod.mk.injEq,Link.mk.injEq] using eq)
  let _ : Fintype {a // IsLink P.bounds.A P.y a} := Fintype.ofFinite _
  refine potentialsWithTablesStrong_aux_packing
    (e := e) (D := D) (s := s) ⟨own,?_,links⟩ (fun a ↦ a.property.1.ne) bound
  intro j v w hv hw ne
  have forward (v w) (hv : e v ∈ D j) (hw : e w ∈ D j) (lt : v < w) :
      ∃ a, (linkGraph P.bounds.A P.y).Joins a v w ∧
        (linkGraph P.bounds.A P.y).σ a = s j (e v) * s j (e w) := by
    let a : Link n m t := ⟨.inr j,v,w,s j (e v),-s j (e w)⟩
    have ha : IsLink P.bounds.A P.y a :=
      ⟨lt,ends _ _ hv,by simpa [a] using ends _ _ hw⟩
    refine ⟨⟨a,ha⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
    change -(s j (e v) * -s j (e w)) = _
    rw [mul_neg,neg_neg]
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact forward v w hv hw lt
  obtain ⟨a,join,eq⟩ := forward w v hw hv gt
  exact ⟨a,Or.symm join,eq.trans (mul_comm ..)⟩

theorem potentialsWithTablesStrong_aux_trace (y : Placement n) (x : Fin n → ℤ) :
    trace y x ∈ W ∧ ∀ i, potentialsWithTablesStrong_aux_value y x i -
      potentialsWithTablesStrong_aux_value y x (i+1) = trace y x i := by
  have h (i : Fin 3) : potentialsWithTablesStrong_aux_value y x i -
      potentialsWithTablesStrong_aux_value y x (i+1) = trace y x i := by
    fin_cases i <;> rfl
  refine ⟨?_,h⟩
  change trace y x 0 + trace y x 1 + trace y x 2 = 0
  let p := potentialsWithTablesStrong_aux_value y x
  rw [← h 0,← h 1,← h 2]
  change p 0 - p 1 + (p 1 - p 2) + (p 2 - p 0) = 0
  omega

/-- Tension witnesses are invariant under common translation. This allows
terminal potentials to be identified exactly with the signed placements. -/
private theorem potentialsWithTablesStrong_aux_align {V E : Type} (d : ArcEndpoints V E)
    (terminal : Fin 3 → V) (y : Placement n) (x : Fin n → ℤ) (w : E → ℤ)
    (η : V → ℤ) (arc : ∀ a, w a = η (d.head a) - η (d.tail a))
    (diff : ∀ i, η (terminal i) - η (terminal (i+1)) = trace y x i) :
    ∃ τ : V → ℤ, (∀ a, w a = τ (d.head a) - τ (d.tail a)) ∧
      ∀ i, τ (terminal i) = potentialsWithTablesStrong_aux_value y x i := by
  let p := potentialsWithTablesStrong_aux_value y x
  have step (i) : η (terminal i) - p i = η (terminal (i+1)) - p (i+1) := by
    have h := (diff i).trans ((potentialsWithTablesStrong_aux_trace y x).2 i).symm
    dsimp only [p]
    omega
  refine ⟨fun v ↦ η v - (η (terminal 0) - p 0),fun a ↦ ?_,fun i ↦ ?_⟩
  · dsimp only
    rw [arc]; omega
  · have h₁ : η (terminal 0) - p 0 = η (terminal 1) - p 1 := step 0
    have h₂ : η (terminal 1) - p 1 = η (terminal 2) - p 2 := step 1
    change η (terminal i) - (η (terminal 0) - p 0) = p i
    have all : η (terminal 0) - p 0 = η (terminal i) - p i := by
      fin_cases i
      · rfl
      · exact h₁
      · exact h₁.trans h₂
    omega

section Tension

variable {V E : Type} [Fintype E] (d : ArcEndpoints V E) (terminal : Fin 3 → V)
    (l u c : E → ℤ)

private def potentialsWithTablesStrong_aux_allowed (ξ : Triple) (w : E → ℤ) : Prop :=
  l ≤ w ∧ w ≤ u ∧ ∃ η : V → ℤ,
    (∀ a, w a = η (d.head a) - η (d.tail a)) ∧
    ∀ i, η (terminal i) - η (terminal (i + 1)) = ξ i

omit [Fintype E] in
private theorem potentialsWithTablesStrong_aux_shift (y : Placement n) (x : Fin n → ℤ)
    (w : E → ℤ) :
    potentialsWithTablesStrong_aux_allowed d terminal l u (trace y x) w ↔
      potentialsWithTablesStrong_aux_fixed d terminal l u y x w := by
  constructor
  · rintro ⟨lo,hi,η,arcs,diff⟩
    exact ⟨lo,hi,potentialsWithTablesStrong_aux_align d terminal y x w η arcs diff⟩
  rintro ⟨lo,hi,η,arcs,placed⟩
  refine ⟨lo,hi,η,arcs,fun i ↦ ?_⟩
  rw [placed,placed]
  exact (potentialsWithTablesStrong_aux_trace y x).2 i

private theorem potentialsWithTablesStrong_aux_exact (C : TraceTable ℕ)
    (f : Triple → WithTop ℤ) (a : ℤ)
    (dom : ∀ ξ, f ξ ≠ ⊤ ↔ ξ ∈ C.domain)
    (values : ∀ ξ ∈ C.domain, ∃ b : ℤ, f ξ = b ∧ C.cheapest ξ = ((b : ℚ) : WithTop ℚ))
    (network : ∀ ξ ∈ W, ∃ r : WithTop ℤ, f ξ = r + ↑a ∧
      (∀ w, potentialsWithTablesStrong_aux_allowed d terminal l u ξ w → r ≤ ↑(c ⬝ᵥ w)) ∧
      (r = ⊤ ∨ ∃ w, potentialsWithTablesStrong_aux_allowed d terminal l u ξ w ∧ r = ↑(c ⬝ᵥ w))) :
    potentialsWithTablesStrong_aux_realizes d terminal l u c C a := by
  intro n y x fits
  obtain ⟨r,eq,bound,attain⟩ := network _ (potentialsWithTablesStrong_aux_trace y x).1
  constructor
  · intro w feasible
    have le := bound w ((potentialsWithTablesStrong_aux_shift d terminal l u y x w).mpr feasible)
    have upper : f (trace y x) ≤ ↑(c ⬝ᵥ w + a) := by
      rw [eq,WithTop.coe_add]
      exact add_le_add_left le _
    have mem := (dom _).mp (ne_top_of_le_ne_top WithTop.coe_ne_top upper)
    obtain ⟨b,hb,cost⟩ := values _ mem
    rw [hb,WithTop.coe_le_coe] at upper
    refine ⟨mem,?_⟩
    rw [cost,WithTop.coe_le_coe]
    exact_mod_cast upper
  intro mem
  have finite : r ≠ ⊤ := by
    intro top
    apply (dom _).mpr mem
    rw [eq,top,top_add]
  obtain ⟨w,feasible,base⟩ := attain.resolve_left finite
  refine ⟨w,(potentialsWithTablesStrong_aux_shift d terminal l u y x w).mp feasible,?_⟩
  obtain ⟨b,hb,cost⟩ := values _ mem
  rw [hb,base,← WithTop.coe_add] at eq
  exact (WithTop.coe_eq_coe.mp eq) ▸ cost

end Tension

/-- Each coordinate projection of a nonempty trace box is an interval.
Taking the actual extrema avoids charging for redundant endpoints. -/
theorem potentialsWithTables_aux_width (C : TraceTable ℕ) (table : OptionTable C)
    (ne : C.domain.Nonempty) :
    ∃ l u : Triple, (∀ ξ, ξ ∈ C.domain ↔ ξ ∈ W ∧ l ≤ ξ ∧ ξ ≤ u) ∧
      (∀ i, u i - l i ≤ (C.size : ℤ)) ∧
      (∀ i, ∃ ξ ∈ C.domain, ξ i = l i) ∧ (∀ i, ∃ ξ ∈ C.domain, ξ i = u i) := by
  obtain ⟨a,b,box⟩ := table.2.1
  choose x hx low using fun i : Fin 3 ↦ C.domain.exists_min_image (fun ξ ↦ ξ i) ne
  choose y hy high using fun i : Fin 3 ↦ C.domain.exists_max_image (fun ξ ↦ ξ i) ne
  let l := fun i ↦ x i i
  let u := fun i ↦ y i i
  have bounds (ξ) (h : ξ ∈ C.domain) : l ≤ ξ ∧ ξ ≤ u :=
    ⟨fun i ↦ low i ξ h,fun i ↦ high i ξ h⟩
  have tight (ξ) : ξ ∈ C.domain ↔ ξ ∈ W ∧ l ≤ ξ ∧ ξ ≤ u := by
    refine ⟨fun h ↦ ⟨((box ξ).mp h).1,bounds ξ h⟩,?_⟩
    rintro ⟨w,hl,hu⟩
    exact (box ξ).mpr ⟨w,fun i ↦ (((box _).mp (hx i)).2.1 i).trans (hl i),
      fun i ↦ (hu i).trans (((box _).mp (hy i)).2.2 i)⟩
  refine ⟨l,u,tight,?_,fun i ↦ ⟨_,hx i,rfl⟩,fun i ↦ ⟨_,hy i,rfl⟩⟩
  have fill (i j k : Fin 3)
      (perm : ∀ ξ : Triple, ξ i + ξ j + ξ k = ξ 0 + ξ 1 + ξ 2)
      (z : ℤ) (hz : z ∈ Icc (l i) (u i)) :
      ∃ p q : ℤ, l j ≤ p ∧ p ≤ u j ∧ l k ≤ q ∧ q ≤ u k ∧ z + p + q = 0 := by
    have left : l i + u j + u k ≥ 0 := by
      have eq : x i i + x i j + x i k = 0 :=
        (perm _).trans ((tight _).mp (hx i)).1
      have top := (bounds _ (hx i)).2
      exact eq.ge.trans (add_le_add (add_le_add le_rfl (top j)) (top k))
    have right : u i + l j + l k ≤ 0 := by
      have eq : y i i + y i j + y i k = 0 :=
        (perm _).trans ((tight _).mp (hy i)).1
      have bot := (bounds _ (hy i)).1
      exact (add_le_add (add_le_add le_rfl (bot j)) (bot k)).trans eq.le
    have hj : l j ≤ u j := (bounds _ (hx j)).2 j
    have hk : l k ≤ u k := (bounds _ (hx k)).2 k
    obtain ⟨hz₁,hz₂⟩ := mem_Icc.mp hz
    refine ⟨max (l j) (-z - u k), -z - max (l j) (-z - u k),?_⟩
    omega
  intro i
  have sub : Icc (l i) (u i) ⊆ C.domain.image (fun ξ ↦ ξ i) := by
    intro z hz
    apply mem_image.mpr
    fin_cases i
    · obtain ⟨p,q,a,b,c,d,e⟩ := fill 0 1 2 (fun _ ↦ rfl) z hz
      refine ⟨![z,p,q],(tight _).mpr ⟨e,?_,?_⟩,rfl⟩
      · intro j; fin_cases j; exact (mem_Icc.mp hz).1; exact a; exact c
      · intro j; fin_cases j; exact (mem_Icc.mp hz).2; exact b; exact d
    · obtain ⟨p,q,a,b,c,d,e⟩ := fill 1 0 2 (fun _ ↦ by abel) z hz
      refine ⟨![p,z,q],(tight _).mpr ⟨show p + z + q = 0 by omega,?_,?_⟩,rfl⟩
      · intro j; fin_cases j; exact a; exact (mem_Icc.mp hz).1; exact c
      · intro j; fin_cases j; exact b; exact (mem_Icc.mp hz).2; exact d
    · obtain ⟨p,q,a,b,c,d,e⟩ := fill 2 0 1 (fun _ ↦ by abel) z hz
      refine ⟨![p,q,z],(tight _).mpr ⟨show p + q + z = 0 by omega,?_,?_⟩,rfl⟩
      · intro j; fin_cases j; exact a; exact c; exact (mem_Icc.mp hz).1
      · intro j; fin_cases j; exact b; exact d; exact (mem_Icc.mp hz).2
  have card : C.domain.card ≤ C.size := by
    unfold TraceTable.domain
    exact card_image_le.trans (by simp)
  have le := (card_le_card sub).trans (card_image_le.trans card)
  rw [Int.card_Icc] at le
  omega

/-- On the sum-zero plane the coordinate box is the convex hull of its
integer traces. The sum of the three fractional parts is 0, 1 or 2. The
two nontrivial cases are the lower and upper unit triangles. -/
private theorem potentialsWithTablesStrong_aux_convex {C : TraceTable ℕ} {l u : Triple}
    (box : ∀ ξ, ξ ∈ C.domain ↔ ξ ∈ W ∧ l ≤ ξ ∧ ξ ≤ u)
    (x : Fin 3 → ℝ) (zero : x 0 + x 1 + x 2 = 0)
    (low : ∀ i, (l i : ℝ) ≤ x i) (high : ∀ i, x i ≤ (u i : ℝ)) :
    x ∈ convexHull ℝ (intVec ℝ '' (↑C.domain : Set Triple)) := by
  have mix (a : Triple) (δ : ℤ) (w : Fin 3 → ℝ) (nonneg : ∀ i, 0 ≤ w i)
      (sum : ∑ i, w i = 1) (coord : ∀ j, x j = (a j : ℝ) + w j * δ)
      (allowed : ∀ i, w i ≠ 0 → (fun j ↦ a j + if i = j then δ else 0) ∈ C.domain) :
      x ∈ convexHull ℝ (intVec ℝ '' (↑C.domain : Set Triple)) := by
    let y := fun i ↦ intVec ℝ (fun j ↦ a j + if i = j then δ else 0)
    have eq : x = ∑ i, w i • y i := by
      ext j
      rw [coord]
      simp only [y,Finset.sum_apply,Pi.smul_apply,intVec,smul_eq_mul,Int.cast_add,
        Int.cast_ite,Int.cast_zero,mul_add,sum_add_distrib,← sum_mul,sum,one_mul]
      simp
    rw [eq,← finsum_eq_sum_of_fintype]
    apply (convex_convexHull ℝ _).finsum_mem nonneg
    · rw [finsum_eq_sum_of_fintype,sum]
    exact fun i h ↦ subset_convexHull ℝ _ ⟨_,allowed i h,rfl⟩
  let a : Triple := fun i ↦ ⌊x i⌋
  let w := fun i ↦ x i - (a i : ℝ)
  have nonneg (i) : 0 ≤ w i := sub_nonneg.mpr (Int.floor_le _)
  have small (i) : w i < 1 := by
    unfold w a
    linarith only [Int.lt_floor_add_one (x i)]
  have lo (i) : l i ≤ a i := Int.le_floor.mpr (low i)
  have hi (i) : a i ≤ u i := by
    have h := (Int.floor_le (x i)).trans (high i)
    exact_mod_cast h
  have up (i) (h : 0 < w i) : a i + 1 ≤ u i := by
    have lt := (sub_pos.mp h).trans_le (high i)
    exact Int.add_one_le_of_lt (by exact_mod_cast lt)
  let k : ℤ := -(a 0 + a 1 + a 2)
  have sum : w 0 + w 1 + w 2 = (k : ℝ) := by
    dsimp only [k,w]
    push_cast
    linarith only [zero]
  have lower : 0 ≤ k := by
    exact_mod_cast (show (0 : ℝ) ≤ k by linarith only [sum,nonneg 0,nonneg 1,nonneg 2])
  have upper : k < 3 := by
    exact_mod_cast (show (k : ℝ) < 3 by linarith only [sum,small 0,small 1,small 2])
  clear_value k
  interval_cases k
  · have van : ∀ i, w i = 0 := by
      intro i
      fin_cases i <;> norm_num at sum ⊢ <;> linarith only [sum,nonneg 0,nonneg 1,nonneg 2]
    apply subset_convexHull ℝ _
    have plain : intVec ℝ a = x := by
      ext i
      exact (sub_eq_zero.mp (van i)).symm
    refine ⟨a,(box a).mpr ⟨?_,lo,hi⟩,plain⟩
    change a 0 + a 1 + a 2 = 0
    rw [← plain] at zero
    change (a 0 : ℝ) + a 1 + a 2 = 0 at zero
    exact_mod_cast zero
  · apply mix a 1 w nonneg
    · simpa [Fin.sum_univ_three,add_assoc] using sum
    · intro j; simp [w]
    intro i h
    refine (box _).mpr ⟨?_,?_,?_⟩
    · unfold W
      simp only [Set.mem_ofPred_eq]
      have neg : a 0 + a 1 + a 2 = -1 := by
        dsimp only [w] at sum
        exact_mod_cast (show (a 0 : ℝ) + a 1 + a 2 = -1 by norm_num at sum; linarith)
      fin_cases i <;> norm_num <;> omega
    · intro j; dsimp only; specialize lo j; split <;> omega
    · intro j
      dsimp only
      split
      · next he => subst j; exact up _ (lt_of_le_of_ne (nonneg _) (Ne.symm h))
      · simpa using hi j
  · have pos (j) : 0 < w j := by
      fin_cases j <;> norm_num at sum ⊢ <;> linarith only [sum,small 0,small 1,small 2]
    apply mix (fun i ↦ a i + 1) (-1) (fun i ↦ 1 - w i) (fun i ↦ sub_nonneg.mpr (small i).le)
    · rw [Fin.sum_univ_three]
      norm_num at sum
      linarith only [sum]
    · intro j; simp only [w]; push_cast; ring
    intro i _
    refine (box _).mpr ⟨?_,?_,?_⟩
    · unfold W
      simp only [Set.mem_ofPred_eq]
      have neg : a 0 + a 1 + a 2 = -2 := by
        dsimp only [w] at sum
        exact_mod_cast (show (a 0 : ℝ) + a 1 + a 2 = -2 by norm_num at sum; linarith)
      fin_cases i <;> norm_num <;> omega
    · intro j; dsimp only; specialize lo j; split <;> omega
    · intro j; dsimp only; have h := up j (pos j); split <;> omega

def potentialsWithTablesStrong_aux_realValue (y : Placement n)
    (x : Fin n → ℝ) (i : Fin 3) : ℝ :=
  match y i with
  | none => 0
  | some (v,a) => ((a : ℤ) : ℝ) * x v

def potentialsWithTablesStrong_aux_realTrace (y : Placement n)
    (x : Fin n → ℝ) : Fin 3 → ℝ :=
  let a := potentialsWithTablesStrong_aux_realValue y x
  ![a 2 - a 0, a 0 - a 1, a 1 - a 2]

/-- Bounded differences on a connected network propagate a bound from
one terminal to all its private vertices. -/
private theorem potentialsWithTablesStrong_aux_propagate {V E X : Type} (D : ArcEndpoints V E)
    (hc : D.Connected) (η : X → V → ℝ) (T : Set X) (l u : E → ℤ)
    (arcs : ∀ x ∈ T, ∀ i, (l i : ℝ) ≤ η x (D.head i) - η x (D.tail i) ∧
      η x (D.head i) - η x (D.tail i) ≤ (u i : ℝ))
    (s t : V) (atSource : ∃ b : ℝ, ∀ x ∈ T, |η x s| ≤ b) :
    ∃ b : ℝ, ∀ x ∈ T, |η x t| ≤ b := by
  let bounded := fun v ↦ ∃ b : ℝ, ∀ x ∈ T, |η x v| ≤ b
  have step (i) : bounded (D.tail i) ↔ bounded (D.head i) := by
    constructor <;> rintro ⟨b,le⟩ <;> refine ⟨b + |(l i : ℝ)| + |(u i : ℝ)|,fun x hx ↦ ?_⟩ <;>
      obtain ⟨lo,hi⟩ := arcs x hx i <;> obtain ⟨left,right⟩ := abs_le.mp (le x hx) <;>
      apply abs_le.mpr <;> constructor <;>
      linarith only [left,right,lo,hi,le_abs_self (l i : ℝ),neg_le_abs (l i : ℝ),
        le_abs_self (u i : ℝ),neg_le_abs (u i : ℝ),abs_nonneg (l i : ℝ),abs_nonneg (u i : ℝ)]
  have same : bounded s ↔ bounded t := by
    obtain ⟨path⟩ := hc.preconnected s t
    clear atSource
    induction path with
    | nil => rfl
    | cons h _ ih =>
      refine Iff.trans ?_ ih
      rw [SimpleGraph.fromRel_adj] at h
      rcases h.2 with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
      · exact step i
      · exact (step i).symm
  exact same.mp atSource

/-- A private coordinate is the value at a vertex of a connected network
anchored at one of the original signed terminals. -/
def potentialsWithTablesStrong_aux_anchored {N M : ℕ}
    (P : Potentials n m t) (R : Readings N M) (e : Fin n ↪ Fin N) (k : Fin N) : Prop :=
  ∃ (j : Fin t) (i : Fin 3) (v r : ℕ) (D : ArcEndpoints (Fin v) (Fin r))
    (l u : Fin r → ℤ) (s a : Fin v) (η : (Fin N → ℝ) → Fin v → ℝ),
    D.Connected ∧
    (∀ x ∈ R.Q, η x s = potentialsWithTablesStrong_aux_realValue (P.y j) (x ∘ e) i) ∧
    (∀ x ∈ R.Q, η x a = x k) ∧
    ∀ x ∈ R.Q, ∀ b, (l b : ℝ) ≤ η x (D.head b) - η x (D.tail b) ∧
      η x (D.head b) - η x (D.tail b) ≤ (u b : ℝ)

theorem potentialsWithTablesStrong_aux_bounded {N M : ℕ}
    (P : Potentials n m t) (R : Readings N M) (e : Fin n ↪ Fin N) (bounded : P.Bounded)
    (orig : ∀ x ∈ R.Q, x ∘ e ∈ P.bounds.Q)
    (ranges : ∀ j, ∃ l u : Triple,
      (∀ ξ, ξ ∈ (P.C j).domain ↔ ξ ∈ W ∧ l ≤ ξ ∧ ξ ≤ u) ∧
      ∀ x ∈ R.Q, ∀ i, (l i : ℝ) ≤ potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ e) i ∧
        potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ e) i ≤ (u i : ℝ))
    (privateVars : ∀ k, k ∉ Set.range e → potentialsWithTablesStrong_aux_anchored P R e k) :
    Bornology.IsBounded R.Q := by
  obtain ⟨C,bound⟩ := isBounded_iff_forall_norm_le.mp bounded
  have old (x) (hx : x ∈ R.Q) : ‖x ∘ e‖ ≤ C := by
    apply bound
    refine ⟨orig x hx,fun j ↦ ?_⟩
    obtain ⟨l,u,box,inside⟩ := ranges j
    refine potentialsWithTablesStrong_aux_convex box
      (potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ e)) ?_
      (fun i ↦ (inside x hx i).1) (fun i ↦ (inside x hx i).2)
    let a := potentialsWithTablesStrong_aux_realValue (P.y j) (x ∘ e)
    change a 2 - a 0 + (a 0 - a 1) + (a 1 - a 2) = 0
    abel
  have coord (x) (hx : x ∈ R.Q) (i : Fin n) : |x (e i)| ≤ C := by
    have h := old x hx
    simpa only [Real.norm_eq_abs,Function.comp_apply] using
      (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mp h i
  have each (k : Fin N) : ∃ b : ℝ, ∀ x ∈ R.Q, |x k| ≤ b := by
    by_cases original : k ∈ Set.range e
    · obtain ⟨i,rfl⟩ := original
      exact ⟨C,fun x hx ↦ coord x hx i⟩
    obtain ⟨j,i,v,r,D,l,u,s,a,η,hc,terminal,here,arcs⟩ := privateVars k original
    have anchor : ∃ b : ℝ, ∀ x ∈ R.Q, |η x s| ≤ b := by
      refine ⟨max C 0,fun x hx ↦ ?_⟩
      rw [terminal x hx]
      unfold potentialsWithTablesStrong_aux_realValue
      cases eq : P.y j i with
      | none => simp
      | some pair =>
        obtain ⟨w,σ⟩ := pair
        have b := (coord x hx w).trans (le_max_left C 0)
        rcases Int.units_eq_one_or σ with rfl|rfl <;> simpa using b
    obtain ⟨b,hb⟩ := potentialsWithTablesStrong_aux_propagate D hc η R.Q l u arcs s a anchor
    refine ⟨b,fun x hx ↦ ?_⟩
    rw [← here x hx]
    exact hb x hx
  choose b hb using each
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ i, |b i|,fun x hx ↦ ?_⟩
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (hb i x hx).trans ((le_abs_self _).trans
    (single_le_sum (f := fun i ↦ |b i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)))

/-- Use the integral minimum at each trace as the cost supplied to the
three-terminal construction. -/
private theorem potentialsWithTables_aux_integral (C : TraceTable ℕ) (table : OptionTable C) :
    ∃ f : Triple → WithTop ℤ, (∀ ξ, f ξ ≠ ⊤ ↔ ξ ∈ C.domain) ∧
      SignedCycles.RootInequalities f ↑C.domain true ∧
      ∀ ξ ∈ C.domain, ∃ a : ℤ, f ξ = a ∧ C.cheapest ξ = ((a : ℚ) : WithTop ℚ) := by
  have atPoint (ξ) (h : ξ ∈ C.domain) :
      ∃ a : ℤ, C.cheapest ξ = ((a : ℚ) : WithTop ℚ) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    let v := fun j ↦ if (C.entry j).q = (C.entry i).q then
      ((C.entry j).c : WithTop ℚ) else ⊤
    obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_inf ⟨i,hi⟩ v
    have le := (le_of_eq hj.symm).trans (Finset.inf_le (f := v) hi)
    obtain ⟨a,ha⟩ := table.1 j
    refine ⟨a,hj.trans ?_⟩
    have same : (C.entry j).q = (C.entry i).q := by
      by_contra diff
      simp [v,diff] at le
    simp [v,same,ha]
  choose a ha using atPoint
  let f := fun ξ ↦ if h : ξ ∈ C.domain then (↑(a ξ h) : WithTop ℤ) else ⊤
  have eq (ξ) (h : ξ ∈ C.domain) : f ξ = ↑(a ξ h) := by simp [f,h]
  refine ⟨f,?_,?_,fun ξ h ↦ ⟨_,eq ξ h,ha ξ h⟩⟩
  · intro ξ
    by_cases h : ξ ∈ C.domain <;> simp [f,h]
  intro ξ h z w hz hw pair endpt inside
  obtain ⟨hz',hw'⟩ := inside rfl
  have finite (x) (hx : x ∈ C.domain) : C.cheapest x ≠ ⊤ := by rw [ha _ hx]; simp
  have le := table.2.2 ξ (finite _ h) z w hz hw pair (finite _ endpt)
    (fun _ ↦ ⟨finite _ hz', finite _ hw'⟩)
  rw [ha _ hz',ha _ hw',ha _ h,ha _ endpt,← WithTop.coe_add,← WithTop.coe_add,
    WithTop.coe_le_coe] at le
  rw [eq _ hz',eq _ hw',eq _ h,eq _ endpt,← WithTop.coe_add,← WithTop.coe_add,
    WithTop.coe_le_coe]
  exact_mod_cast le

/-- The network routine sees each trace once, with the minimum of its
integral option costs. Empty domains are handled before this call. -/
private theorem potentialsWithTables_aux_network :
    ∃ (network : Program) (d e : ℕ), ∀ C : TraceTable ℕ, OptionTable C → C.domain.Nonempty →
      ∃ f : Triple → WithTop ℤ,
        (∀ ξ ∈ C.domain, ∃ a : ℤ, f ξ = a ∧ C.cheapest ξ = ((a : ℚ) : WithTop ℚ)) ∧
        ∀ order : Fin C.domain.card ≃ ↥C.domain,
          StrongRun network d e C.domain.card
            (SignedCycles.networkInput (C.size + 1) C.domain order f) fun out ↦
              ∃ ξ₀ f₀ N M, SignedCycles.Represents (C.size + 1) C.domain f ξ₀ f₀ N M ∧
                potentialsWithTablesStrong_aux_realizes M.D M.terminal M.lower M.upper M.cost C f₀ ∧
                out = .pair (.pair (.integerVector ξ₀) (.rat f₀)) (.pair N.output M.output) := by
  obtain ⟨network,d,e,run⟩ := planarThreeTerminalNetworksStrong
  refine ⟨network,d,e,?_⟩
  intro C table ne
  obtain ⟨f,dom,root,val⟩ := potentialsWithTables_aux_integral C table
  obtain ⟨l,u,box,width,_⟩ := potentialsWithTables_aux_width C table ne
  have form : ∃ l u, (↑C.domain : Set Triple) = SignedCycles.traceBox l u ∧
      ∀ i, u i - l i ≤ 2 * ((C.size + 1 : ℕ) : ℤ) := by
    refine ⟨l,u,?_,fun i ↦ (width i).trans (by omega)⟩
    ext ξ
    exact box ξ
  refine ⟨f,val,?_⟩
  intro order
  obtain ⟨cost,out,exec,calls,time,bits,ξ₀,f₀,N,M,rep,output⟩ :=
    run (C.size+1) C.domain order f (Nat.succ_pos _) ne form dom root
  refine ⟨cost,out,exec,calls,time,bits,ξ₀,f₀,N,M,rep,?_,output⟩
  apply potentialsWithTablesStrong_aux_exact M.D M.terminal M.lower M.upper M.cost C f f₀ dom val
  intro ξ h
  obtain ⟨r,eq,_,least⟩ := rep.2.2.2.2.2.1 ξ h
  exact ⟨r,eq,least⟩

/-- Each option depends on three trace coordinates in a fixed branch.
The width bound gives a polynomial operation count. The register bound
comes directly from Theorem 15.4. -/
private theorem potentialsWithTables_aux_pairs (q g ν a : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (program : Program) (d e : ℕ), ∀ {n m : ℕ} (R : Readings n m) (c : Fin n → ℤ),
      Bornology.IsBounded R.Q → ComponentPacking (linkGraph R.A Fin.elim0) q →
      R.Ξ ≤ (n + m + 2)^a →
      StrongRun program d e (n + m) (.pair R.systemInput (.integerVector c)) fun out ↦
        let feasible := fun x : Fin n → ℤ ↦ intVec ℝ x ∈ R.Q
        ∃ xs, out = .ofList .integerVector xs ∧ (∀ x ∈ xs, feasible x) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : (Fin n → ℤ) → G, R.labels (3*ν) ψ → ListsMaxima xs feasible (c ⬝ᵥ ·) ψ := by
  obtain ⟨program,d,e,run⟩ := twoVariableSystems q g (3*ν) hg (by omega)
  refine ⟨program,(a+2)*d,e,?_⟩
  intro n m R c bounded packed width
  obtain ⟨t,out,exec,calls,time,bits,res⟩ := run R c bounded packed
  refine ⟨t,out,exec,calls,time.trans ?_,bits,res⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  let N := n + m + 2
  have pos : 1 ≤ N := by unfold N; omega
  have first : N ≤ N^(a+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (Nat.le_add_left 1 a)
  have second := width.trans (Nat.pow_le_pow_right pos (Nat.le_succ a))
  calc
    _ ≤ N^(a+1) * 2 := by change R.Ξ ≤ N^(a+1) at second; unfold N at *; omega
    _ ≤ N^(a+1) * N := Nat.mul_le_mul_left _ (by unfold N; omega)
    _ = _ := (pow_succ N (a+1)).symm

/-- At each trace all selections have a common cheapest representative. -/
def potentialsWithTables_aux_default (P : Potentials n m t)
    (d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size) : Prop :=
  ∀ j i, ((P.C j).entry (d j i)).q = ((P.C j).entry i).q ∧
    ((P.C j).entry (d j i)).c ≤ ((P.C j).entry i).c ∧
    ∀ k, ((P.C j).entry k).q = ((P.C j).entry i).q → d j k = d j i

def potentialsWithTables_aux_exceptions (P : Potentials n m t)
    (d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size) (z : P.Solution) :=
  univ.filter fun j ↦ d j (z.2 j) ≠ z.2 j

/-- Identify the first cheapest position for each trace by comparing it
with every rival. These tests require no conversion of a cost to an index. -/
def potentialsWithTablesStrong_aux_kept (C : TraceTable ℕ) :=
  univ.filter fun i ↦ ∀ k, (C.entry k).q = (C.entry i).q →
    (C.entry i).c ≤ (C.entry k).c ∧ ((C.entry i).c = (C.entry k).c → i ≤ k)

private theorem potentialsWithTablesStrong_aux_present (C : TraceTable ℕ)
    (ξ : Triple) (h : ξ ∈ C.domain) :
    ∃ i ∈ potentialsWithTablesStrong_aux_kept C, (C.entry i).q = ξ := by
  let S := univ.filter fun i ↦ (C.entry i).q = ξ
  have ne : S.Nonempty := by
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  obtain ⟨i,hi,best⟩ := S.exists_min_image (fun k ↦ (C.entry k).c) ne
  let T := S.filter fun k ↦ (C.entry k).c = (C.entry i).c
  let a := T.min' ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have ha : a ∈ T := min'_mem _ _
  obtain ⟨belongs,same⟩ := mem_filter.mp ha
  have eq := (mem_filter.mp belongs).2
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  intro k hk
  have ks : k ∈ S := mem_filter.mpr ⟨mem_univ _,hk.trans eq⟩
  exact ⟨same.le.trans (best k ks),fun tie ↦ min'_le _ _ (mem_filter.mpr ⟨ks,tie.symm.trans same⟩)⟩

def potentialsWithTablesStrong_aux_equiv (C : TraceTable ℕ) :
    ↥(potentialsWithTablesStrong_aux_kept C) ≃ ↥C.domain :=
  Equiv.ofBijective
    (fun i ↦ ⟨(C.entry i).q,mem_image_of_mem _ (mem_univ _)⟩) (by
      constructor
      · intro i j eq
        have he : (C.entry i).q = (C.entry j).q := congrArg Subtype.val eq
        have hi := (mem_filter.mp i.property).2 j he.symm
        have hj := (mem_filter.mp j.property).2 i he
        exact Subtype.ext (le_antisymm (hi.2 (le_antisymm hi.1 hj.1))
          (hj.2 (le_antisymm hj.1 hi.1)))
      intro ξ
      obtain ⟨i,h,eq⟩ := potentialsWithTablesStrong_aux_present C ξ ξ.property
      exact ⟨⟨i,h⟩,Subtype.ext eq⟩)

private theorem potentialsWithTablesStrong_aux_card (C : TraceTable ℕ) :
    (potentialsWithTablesStrong_aux_kept C).card = C.domain.card := by
  simpa using Fintype.card_congr (potentialsWithTablesStrong_aux_equiv C)

private def potentialsWithTablesStrong_aux_order (C : TraceTable ℕ) :
    Fin C.domain.card ≃ ↥C.domain :=
  ((potentialsWithTablesStrong_aux_kept C).orderIsoOfFin
    (potentialsWithTablesStrong_aux_card C)).toEquiv.trans (potentialsWithTablesStrong_aux_equiv C)

theorem potentialsWithTablesStrong_aux_first (P : Potentials n m t) :
    ∃ d, potentialsWithTables_aux_default P d ∧
      ∀ j i, d j i ∈ potentialsWithTablesStrong_aux_kept (P.C j) := by
  choose d kept eq using fun (j : Fin t) (ξ : ↥(P.C j).domain) ↦
    potentialsWithTablesStrong_aux_present (P.C j) ξ ξ.property
  let point := fun j i ↦ (⟨((P.C j).entry i).q,mem_image_of_mem _ (mem_univ i)⟩ :
    ↥(P.C j).domain)
  refine ⟨fun j i ↦ d j (point j i),fun j i ↦ ⟨eq j _,?_,?_⟩,fun j i ↦ kept j _⟩
  · exact ((mem_filter.mp (kept j (point j i))).2 i (eq j (point j i)).symm).1
  intro k same
  exact congrArg (d j) (show point j k = point j i from Subtype.ext same)

section TableInput

variable {Ω : Type} {E : Env Ω}

def potentialsWithTablesStrong_aux_entries (C : TraceTable ℕ) : Value :=
  .vec C.size fun i ↦ .pair (.integerVector (C.entry i).q) (.rat (C.entry i).c)

theorem potentialsWithTablesStrong_aux_compare {x y : Ω → Triple}
    (hx : SP E (fun i ↦ .integerVector (x i)))
    (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine (hx.len.all (R := fun i j ↦ (x i j : ℚ) = (y i j : ℚ)) ?_).iff ?_
  · intro D lift index
    exact ((hx.pull lift).get (i := Sigma.snd) index).eqQ
      ((hy.pull lift).get (i := Sigma.snd) index)
  intro i
  simp only [Int.cast_inj,funext_iff]

theorem potentialsWithTablesStrong_aux_mask {C : Ω → TraceTable ℕ}
    (data : SP E (fun i ↦ potentialsWithTablesStrong_aux_entries (C i))) :
    SP E (fun i ↦ .mask (potentialsWithTablesStrong_aux_kept (C i))) := by
  refine data.len.mask fun D lift index ↦ ?_
  let a := fun i : Steps (fun u ↦ (C u).size) ↦ (C i.1).entry i.2
  let b := fun (i : Steps (fun u ↦ (C u).size)) k ↦ (C i.1).entry k
  have row := (data.pull lift).get (i := Sigma.snd) index
  refine ((data.pull lift).len.all (R := fun i k ↦ (b i k).q = (a i).q →
    (a i).c ≤ (b i k).c ∧ ((a i).c = (b i k).c → i.2.val ≤ k.val)) ?_).iff ?_
  · intro F next other
    have rival := ((data.pull lift).pull next).get (i := Sigma.snd) other
    have same := potentialsWithTablesStrong_aux_compare rival.fst (row.fst.pull next)
    exact same.imp (((row.snd.pull next).leQ rival.snd).conj
      (((row.snd.pull next).eqQ rival.snd).imp ((index.pull next).le other)))
  intro i
  simp only [potentialsWithTablesStrong_aux_kept,mem_filter,mem_univ,true_and,a,b,Fin.le_def]

private theorem potentialsWithTablesStrong_aux_encode {C : Ω → TraceTable ℕ}
    {f : Ω → Triple → WithTop ℤ}
    (data : SP E (fun i ↦ potentialsWithTablesStrong_aux_entries (C i)))
    (val : ∀ i ξ, ξ ∈ (C i).domain → ∃ a : ℤ,
      f i ξ = a ∧ (C i).cheapest ξ = ((a : ℚ) : WithTop ℚ)) :
    SP E (fun i ↦ SignedCycles.networkInput ((C i).size + 1) (C i).domain
      (potentialsWithTablesStrong_aux_order (C i)) (f i)) := by
  have keys := (potentialsWithTablesStrong_aux_mask data).orderedIndices
    (fun i ↦ potentialsWithTablesStrong_aux_card (C i))
  refine (data.len.add (Run.one E)).castQ.both (keys.len.vec fun D lift index ↦ ?_)
  let k := fun i : Steps (fun i ↦ (C i).domain.card) ↦
    (potentialsWithTablesStrong_aux_kept (C i.1)).orderEmbOfFin
      (potentialsWithTablesStrong_aux_card (C i.1)) i.2
  have key := (keys.pull lift).get (i := Sigma.snd) index
  have row := (data.pull lift).get (i := k) key
  refine row.congr fun i ↦ ?_
  let T := C i.1
  let j := k i
  have kept : j ∈ potentialsWithTablesStrong_aux_kept T := orderEmbOfFin_mem _ _ _
  have mem : (T.entry j).q ∈ T.domain := mem_image_of_mem _ (mem_univ j)
  have low : T.cheapest (T.entry j).q = ((T.entry j).c : WithTop ℚ) := by
    unfold TraceTable.cheapest
    apply le_antisymm
    · apply (Finset.inf_le (mem_univ j)).trans
      simp
    apply Finset.le_inf
    intro r _
    split
    · rename_i h
      exact WithTop.coe_le_coe.mpr (((mem_filter.mp kept).2 r h).1)
    exact le_top
  obtain ⟨a,eq,cost⟩ := val i.1 _ mem
  rw [low,WithTop.coe_eq_coe] at cost
  change Value.pair (.integerVector (T.entry j).q) (.rat (T.entry j).c) =
    .pair (.integerVector (T.entry j).q)
      (.rat (((f i.1 (T.entry j).q).untopD 0 : ℤ) : ℚ))
  rw [cost,eq]
  rfl

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

/-- Tabulate calls to one program on a computed array of inputs. Each
component is charged at its own dimension and width, including the cost
of selecting it from the array. -/
theorem potentialsWithTablesStrong_aux_batch {r : Ω → ℕ}
    {x : ∀ u, Fin (r u) → Value} {s : ∀ u, Fin (r u) → ℕ}
    {accept : ∀ u, Fin (r u) → Value → Prop}
    {q : Program} {d e : ℕ}
    (inputs : Act E (fun u ↦ .vec (r u) fun i ↦ start (x u i)))
    (size : ∀ u i, s u i ≤ (start (x u i)).words)
    (run : ∀ u i, StrongRun q d e (s u i) (x u i) (accept u i)) :
    ProgramBounds.ComputesProgram E fun u out ↦
      ∃ y : Fin (r u) → Value, out = .vec (r u) y ∧ ∀ i, accept u i (y i) := by
  have hn := indexBound inputs.len
  have time : Time (fun i : Steps r ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps r) :=
    ⟨fun i ↦ E.oracle i.1,fun i ↦ E.N i.1,fun i ↦ .pair (E.src i.1) (.idx i.2.val),
      fun i ↦ E.pre i.1,((E.words.pull Sigma.fst).add time).add (.const 1),
      (E.width.pull Sigma.fst).max (.const 0)⟩
  have hi : Act D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Act.arg D rfl
  have full : Act D (fun i ↦ .vec (r i.1) fun j ↦ start (x i.1 j)) := by
    obtain ⟨p,a,ha,ht,hw⟩ := inputs
    obtain ⟨_,src⟩ := hi.fst
    exact ⟨_,src.comp (q := p) ⟨fun i ↦ a i.1,fun i ↦ ha i.1,ht.pull Sigma.fst,hw.pull Sigma.fst⟩⟩
  have arg : Act D (fun i ↦ start (x i.1 i.2)) :=
    (full.pair hi.snd).reg .get .get
      (fun i ↦ by simp [WithLiterals.Prim.eval,i.2.isLt])
      (fun i ↦ by simp [Prim.eval,i.2.isLt])
  have bound : Time D.N (fun i ↦ s i.1 i.2) := (wordBound arg).mono fun i ↦ size _ _
  obtain ⟨p,a,exec,ht,hw⟩ := inputs.len
  obtain ⟨body,b,y,hb,calls,bt,bw,ok⟩ := ProgramBounds.call
    (E := D) (q := q) (d := d) (e := e) (P := fun i : Steps r ↦ accept i.1 i.2) arg bound (fun i ↦ run i.1 i.2)
  have sum := Small.sum (f := fun u i ↦ (b ⟨u,i⟩).time) bt hn
  have reg : Small E.N E.pre (fun u ↦ (Cost.many fun i ↦ b ⟨u,i⟩).bits) :=
    Small.sup (f := fun u i ↦ (b ⟨u,i⟩).bits) bw
  refine ⟨.tab (.code p) body,fun u ↦ (a u).join (.many fun i ↦ b ⟨u,i⟩),
    fun u ↦ .vec (r u) fun i ↦ y ⟨u,i⟩,
    fun u ↦ .tab (.code (exec u)) fun i ↦ hb ⟨u,i⟩,?_,
    (ht.add (sum.add ((hn.add (.const 1)).pow 2))).add (.const 1),
    hw.max reg,fun u ↦ ⟨_,rfl,fun i ↦ ok ⟨u,i⟩⟩⟩
  intro u
  simp [Cost.join,Cost.many,(Seed.Integral.noCalls (exec u)).1,calls]

/-- The second network is the one used for tensions. Its arc bounds
and its terminal values suffice for the subsequent substitution. -/
def potentialsWithTablesStrong_aux_rep (C : TraceTable ℕ) (out : Value) :=
  ∃ (ξ : Triple) (a : ℤ) (N M : SignedCycles.Network),
    M.Valid (C.size + 1) ∧
    potentialsWithTablesStrong_aux_realizes M.D M.terminal M.lower M.upper M.cost C a ∧
    out = .pair (.pair (.integerVector ξ) (.rat a)) (.pair N.output M.output)

theorem potentialsWithTablesStrong_aux_networks {n m t : Ω → ℕ}
    (P : ∀ u, Potentials (n u) (m u) (t u)) (input : Act E (fun u ↦ start (P u).systemInput))
    (tables : ∀ u j, OptionTable ((P u).C j)) (nonempty : ∀ u j, ((P u).C j).domain.Nonempty) :
    ProgramBounds.ComputesProgram E fun u out ↦
      ∃ y : Fin (t u) → Value, out = .vec (t u) y ∧
        ∀ j, potentialsWithTablesStrong_aux_rep ((P u).C j) (y j) := by
  obtain ⟨network,d,e,realize⟩ := potentialsWithTables_aux_network
  choose f val run using fun u j ↦ realize ((P u).C j) (tables u j) (nonempty u j)
  let x := fun u j ↦ SignedCycles.networkInput (((P u).C j).size + 1)
    ((P u).C j).domain (potentialsWithTablesStrong_aux_order ((P u).C j)) (f u j)
  have prep : Act E (fun u ↦ .vec (t u) fun j ↦ start (x u j)) := by
    refine mapAct input.fst input fun D src ↦ ?_
    have data := src.snd.snd.snd
    refine data.len.vec fun F l index ↦ (src.fst.pull l).both (Q := fun _ _ ↦ True) ?_
    have entry := (data.pull l).get (i := Sigma.snd) index
    exact potentialsWithTablesStrong_aux_encode (C := fun i : Steps t ↦ (P i.1).C i.2)
      (f := fun i ↦ f i.1 i.2) entry.snd (fun i ↦ val i.1 i.2)
  refine potentialsWithTablesStrong_aux_batch (q := network) (d := d) (e := e)
    (s := fun u j ↦ ((P u).C j).domain.card) prep ?_ ?_
  · intro u j
    simp only [start,x,SignedCycles.networkInput,Value.words]
    omega
  intro u j
  obtain ⟨cost,out,exec,calls,time,bits,ξ,a,N,M,ok,exactCost,eq⟩ :=
    run u j (potentialsWithTablesStrong_aux_order _)
  exact ⟨cost,out,exec,calls,time,bits,ξ,a,N,M,ok.2.2.2.2.1,exactCost,eq⟩

end TableInput

/-- The minimum stored at an allowed trace is exactly the cost of its
default option. Several options may tie. -/
private theorem potentialsWithTablesStrong_aux_minimum {P : Potentials n m t}
    {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    (hd : potentialsWithTables_aux_default P d) (j : Fin t) (i : Fin (P.C j).size) :
    (P.C j).cheapest ((P.C j).entry i).q =
      (((P.C j).entry (d j i)).c : WithTop ℚ) := by
  unfold TraceTable.cheapest
  apply le_antisymm
  · apply (Finset.inf_le (mem_univ (d j i))).trans
    simp only [(hd j i).1,↓reduceIte,le_refl]
  apply Finset.le_inf
  intro k _
  split
  · rename_i eq
    rw [WithTop.coe_le_coe,← (hd j i).2.2 k eq]
    exact (hd j k).2.1
  exact le_top

/-- The possible costs of a table after its private variables are eliminated. -/
private def potentialsWithTablesStrong_aux_prices (C : TraceTable ℕ) (y : Placement n)
    (fee : (Fin n → ℤ) → ℚ → Prop) : Prop :=
  ∀ x, (∀ b, fee x b → trace y x ∈ C.domain ∧ C.cheapest (trace y x) ≤ ↑b) ∧
    (trace y x ∈ C.domain → ∃ b, fee x b ∧ C.cheapest (trace y x) = ↑b)

theorem potentialsWithTablesStrong_aux_tariff {V E : Type} [Fintype E]
    {a : ℤ} {C : TraceTable ℕ} {D : ArcEndpoints V E} {terminal : Fin 3 → V}
    {l u c : E → ℤ} (y : Placement n)
    (realize : potentialsWithTablesStrong_aux_realizes D terminal l u c C a) :
    potentialsWithTablesStrong_aux_prices C y (fun x b ↦
      ∃ w, potentialsWithTablesStrong_aux_fixed D terminal l u y x w ∧
        b = ((c ⬝ᵥ w + a : ℤ) : ℚ)) := by
  intro x
  constructor
  · rintro b ⟨w,valid,rfl⟩
    exact (realize y x).1 w valid
  intro h
  obtain ⟨w,valid,eq⟩ := (realize y x).2 h
  exact ⟨_,⟨w,valid,rfl⟩,eq⟩

/-- Only the specified exceptions retain an option other than the cheapest.
Other tables charge the cost of the chosen extension, which need not be optimal. -/
def potentialsWithTablesStrong_aux_charges (P : Potentials n m t)
    (S : Finset (Fin t)) (z : P.Solution) (fee : Fin t → (Fin n → ℤ) → ℚ → Prop)
    (x : Fin n → ℤ) (p : Fin t → ℚ) : Prop :=
  intVec ℝ x ∈ P.bounds.Q ∧ ∀ j, if j ∈ S then
    trace (P.y j) x = ((P.C j).entry (z.2 j)).q ∧ p j = ((P.C j).entry (z.2 j)).c
    else fee j x (p j)

private theorem potentialsWithTablesStrong_aux_attain {P : Potentials n m t}
    {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    (hd : potentialsWithTables_aux_default P d) (z : P.Solution) (hz : P.Feasible z)
    (S : Finset (Fin t)) (all : potentialsWithTables_aux_exceptions P d z ⊆ S)
    (fee : Fin t → (Fin n → ℤ) → ℚ → Prop)
    (realize : ∀ j ∉ S, potentialsWithTablesStrong_aux_prices (P.C j) (P.y j) (fee j)) :
    potentialsWithTablesStrong_aux_charges P S z fee z.1
      (fun j ↦ ((P.C j).entry (z.2 j)).c) := by
  refine ⟨hz.1,fun j ↦ ?_⟩
  split
  · exact ⟨hz.2 j,rfl⟩
  rename_i outside
  have fixed : d j (z.2 j) = z.2 j := by
    by_contra diff
    exact outside (all (mem_filter.mpr ⟨mem_univ _,diff⟩))
  have mem : trace (P.y j) z.1 ∈ (P.C j).domain := by
    rw [hz.2 j]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨p,ok,eq⟩ := (realize j outside z.1).2 mem
  rw [hz.2 j,potentialsWithTablesStrong_aux_minimum hd,fixed,WithTop.coe_eq_coe] at eq
  change fee j z.1 ((P.C j).entry (z.2 j)).c
  rw [eq]
  exact ok

section Projection

variable {P : Potentials n m t} {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    {S : Finset (Fin t)} {z : P.Solution}

def potentialsWithTablesStrong_aux_choice (P : Potentials n m t)
    (d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size)
    (S : Finset (Fin t)) (z : P.Solution) (pick : (j : Fin t) → Triple → Fin (P.C j).size) :=
  ∀ j, (j ∈ S → ∀ ξ, pick j ξ = z.2 j) ∧
    (j ∉ S → ∀ i, pick j ((P.C j).entry i).q = d j i)

/-- Extend the option lookup to all integral vectors. The fallback on
forbidden traces fixes a total query without affecting feasible vectors. -/
theorem potentialsWithTablesStrong_aux_select
    (hd : potentialsWithTables_aux_default P d) (S : Finset (Fin t)) (z : P.Solution) :
    ∃ pick, potentialsWithTablesStrong_aux_choice P d S z pick := by
  have find (j : Fin t) (ξ : Triple) : ∃ i, ∀ k, ((P.C j).entry k).q = ξ → i = d j k := by
    by_cases h : ξ ∈ (P.C j).domain
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact ⟨d j k,fun i hi ↦ ((hd j k).2.2 i hi).symm⟩
    exact ⟨z.2 j,fun k hk ↦ (h (mem_image.mpr ⟨k,mem_univ _,hk⟩)).elim⟩
  choose pick lookup using find
  refine ⟨fun j ξ ↦ if j ∈ S then z.2 j else pick j ξ,fun j ↦ ⟨?_,?_⟩⟩
  · intro inside ξ
    simp only [inside,↓reduceIte]
  intro outside i
  simp only [outside,↓reduceIte]
  exact lookup j _ i rfl

def potentialsWithTablesStrong_aux_project (P : Potentials n m t)
    (pick : (j : Fin t) → Triple → Fin (P.C j).size) (x : Fin n → ℤ) : P.Solution :=
  (x,fun j ↦ pick j (trace (P.y j) x))

variable {pick : (j : Fin t) → Triple → Fin (P.C j).size}

private theorem potentialsWithTablesStrong_aux_recover
    (which : potentialsWithTablesStrong_aux_choice P d S z pick) (hz : P.Feasible z)
    (all : potentialsWithTables_aux_exceptions P d z ⊆ S) :
    potentialsWithTablesStrong_aux_project P pick z.1 = z := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  change pick j (trace (P.y j) z.1) = _
  by_cases h : j ∈ S
  · exact (which j).1 h _
  rw [hz.2 j,(which j).2 h]
  exact Classical.byContradiction fun ne ↦ h (all (mem_filter.mpr ⟨mem_univ _,ne⟩))

private theorem potentialsWithTablesStrong_aux_project_price
    (hd : potentialsWithTables_aux_default P d)
    (which : potentialsWithTablesStrong_aux_choice P d S z pick)
    {fee : Fin t → (Fin n → ℤ) → ℚ → Prop}
    (realize : ∀ j ∉ S, potentialsWithTablesStrong_aux_prices (P.C j) (P.y j) (fee j))
    {x : Fin n → ℤ} {p : Fin t → ℚ}
    (charged : potentialsWithTablesStrong_aux_charges P S z fee x p) :
    P.Feasible (potentialsWithTablesStrong_aux_project P pick x) ∧
    P.price (potentialsWithTablesStrong_aux_project P pick x) ≤
      IP.evaluate P.cost.val x + ∑ j, p j := by
  have one (j : Fin t) :
      let i := pick j (trace (P.y j) x)
      trace (P.y j) x = ((P.C j).entry i).q ∧ ((P.C j).entry i).c ≤ p j := by
    dsimp only
    have cost := charged.2 j
    split at cost
    · rename_i inside
      rw [(which j).1 inside]
      exact ⟨cost.1,cost.2.ge⟩
    rename_i outside
    obtain ⟨mem,le⟩ := (realize j outside x).1 _ cost
    obtain ⟨k,_,eq⟩ := mem_image.mp mem
    rw [← eq,potentialsWithTablesStrong_aux_minimum hd,WithTop.coe_le_coe] at le
    rw [← eq,(which j).2 outside]
    exact ⟨(hd j k).1.symm,le⟩
  exact ⟨⟨charged.1,fun j ↦ (one j).1⟩,add_le_add le_rfl (sum_le_sum fun j _ ↦ (one j).2)⟩

end Projection

theorem potentialsWithTables_aux_few (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ b : ℕ, ∀ {n m t : ℕ} (P : Potentials n m t)
      (d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size),
      potentialsWithTables_aux_default P d →
      ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
        ∀ ψ : P.Solution → G, P.labels ν ψ → ∀ z, P.Feasible z →
        ∃ y, P.Feasible y ∧ ψ y = ψ z ∧ P.price y ≤ P.price z ∧
          (potentialsWithTables_aux_exceptions P d y).card ≤ b := by
  obtain ⟨b,block⟩ := blockingPositiveSets g ν hg hν
  refine ⟨b,?_⟩
  intro n m t P d hd K _ _ order ψ label z hz
  let A := (j : Fin t) → Fin (P.C j).size
  let S := univ.filter fun a : A ↦
    P.Feasible (z.1,a) ∧ ψ (z.1,a) = ψ z ∧ P.price (z.1,a) ≤ P.price z
  let E := potentialsWithTables_aux_exceptions P d
  obtain ⟨a,ha,min⟩ := S.exists_min_image (fun a ↦ (E (z.1,a)).card)
    ⟨z.2,mem_filter.mpr ⟨mem_univ _,hz,rfl,le_rfl⟩⟩
  let y : P.Solution := (z.1,a)
  obtain ⟨feas,eq,cost⟩ := (mem_filter.mp ha).2
  refine ⟨y,feas,eq,cost,?_⟩
  let J := E y
  let switch (X : Finset J) : P.Solution :=
    (z.1,fun j ↦ if j ∈ X.image Subtype.val then d j (a j) else a j)
  have init : switch ∅ = y := by simp [switch,y]
  have localLabel : AritySum ν (fun i X ↦ i ∈ X) (fun X : Finset J ↦ ψ (switch X)) := by
    obtain ⟨γ,l,f,defn,read⟩ := label
    let φ : Fin (l+1) → Finset J → K := Fin.cons (fun _ ↦ IP.evaluate γ z.1)
      (fun j X ↦ f j (switch X))
    refine ⟨_,φ,?_,?_⟩
    · intro X
      have he := defn (switch X)
      rw [Pi.sub_apply] at he
      rw [Fin.sum_univ_succ]
      simpa [φ,switch,add_comm] using sub_eq_iff_eq_add.mp he
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨∅,by simp,fun _ _ _ ↦ rfl⟩
    | succ i =>
      obtain ⟨T,size,dep⟩ := read i
      let U := univ.filter fun j : J ↦ j.val ∈ T
      have bound : U.card ≤ T.card := card_le_card_of_injOn Subtype.val
        (fun _ hj ↦ (mem_filter.mp hj).2) (Subtype.val_injective.injOn)
      refine ⟨U,bound.trans size,?_⟩
      intro X Y same
      simp only [φ,Fin.cons_succ]
      apply dep
      intro j hj
      have he : j ∈ X.image Subtype.val ↔ j ∈ Y.image Subtype.val := by
        simp only [mem_image]
        exact exists_congr fun k ↦ and_congr_left fun hkj ↦
          eq_iff_iff.mp (same k (mem_filter.mpr ⟨mem_univ _,hkj.symm ▸ hj⟩))
      simp only [switch,he]
  have change (X : Finset J) (ne : X.Nonempty) : ψ (switch X) ≠ ψ (switch ∅) := by
    rw [init]
    intro same
    have valid : P.Feasible (switch X) := by
      refine ⟨feas.1,fun j ↦ (feas.2 j).trans ?_⟩
      simp only [switch]
      split
      · exact (hd j _).1.symm
      rfl
    have le : P.price (switch X) ≤ P.price y := by
      refine add_le_add le_rfl (sum_le_sum fun j _ ↦ ?_)
      simp only [switch,y]
      split
      · exact (hd j _).2.1
      exact le_rfl
    have lower := min (switch X).2 (mem_filter.mpr ⟨mem_univ _,valid,same.trans eq,le.trans cost⟩)
    have proper : E (switch X) ⊂ J := by
      have off (j) (hj : j ∈ X.image Subtype.val) : j ∉ E (switch X) := by
        intro h
        have bad := (mem_filter.mp h).2
        simp only [switch,hj,↓reduceIte] at bad
        exact bad ((hd j (a j)).2.2 _ (hd j (a j)).1)
      refine ⟨?_,?_⟩
      · intro j hj
        have untouched : j ∉ X.image Subtype.val := fun h ↦ off j h hj
        have he := (mem_filter.mp hj).2
        simp only [switch,untouched,↓reduceIte] at he
        exact mem_filter.mpr ⟨mem_univ _,he⟩
      · obtain ⟨j,hj⟩ := ne
        exact fun h ↦ off j (mem_image_of_mem _ hj) (h j.property)
    exact (card_lt_card proper).not_ge lower
  simpa [J,E] using (block order _ localLabel).2 change

/-- Pull back a query along a branch projection. The original potentials
occupy the coordinates e. Each restored table entry is determined by at
most three two-sided readings. -/
private theorem potentialsWithTables_aux_pull {N M : ℕ} {G : Type} [AddCommGroup G]
    (P : Potentials n m t) (R : Readings N M) (e : Fin n ↪ Fin N)
    (decode : (Fin N → ℤ) → P.Solution) (coords : ∀ x i, (decode x).1 i = x (e i))
    (locality : ∀ j, ∃ U : Finset {i // (R.lower i).isSome}, U.card ≤ 3 ∧
      ∀ x y, (∀ i ∈ U, (R.A *ᵥ x) i = (R.A *ᵥ y) i) → (decode x).2 j = (decode y).2 j)
    {ψ : P.Solution → G} (label : P.labels ν ψ) : R.labels (3*ν) (ψ ∘ decode) := by
  obtain ⟨γ,l,f,eq,terms⟩ := label
  let δ : Fin N → G := fun j ↦ ∑ i, if e i = j then γ i else 0
  have lin (x) : IP.evaluate δ x = IP.evaluate γ (decode x).1 := by
    simp only [δ,IP.evaluate,Finset.smul_sum,smul_ite,smul_zero,coords]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by simp
  refine ⟨δ,l,fun j ↦ f j ∘ decode,?_,?_⟩
  · intro x
    simpa only [Pi.sub_apply,Function.comp_apply,lin] using eq (decode x)
  choose U small determines using locality
  intro j
  obtain ⟨J,size,dep⟩ := terms j
  refine ⟨J.biUnion U,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ J, (U i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ J, 3 := sum_le_sum fun i _ ↦ small i
      _ = 3 * J.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ size
  intro x y agree
  apply dep
  intro i hi
  have h := determines i x y fun a ha ↦ agree a (mem_biUnion.mpr ⟨i,hi,ha⟩)
  exact congrArg (fun j ↦ (((P.C i).entry j).q,j.val)) h

/-- A branch covering z supplies its cheapest extension and a list from
Theorem 15.4. Every listed projection is retained. Maximizing the extended
profit against this extension can only decrease the projected price. -/
def potentialsWithTables_aux_branch (P : Potentials n m t) (g ν : ℕ)
    (xs : List P.Solution) (z : P.Solution) : Prop :=
  ∃ (N M : ℕ) (R : Readings N M) (c : Fin N → ℤ) (e : Fin n ↪ Fin N)
    (decode : (Fin N → ℤ) → P.Solution) (ys : List (Fin N → ℤ)) (u : Fin N → ℤ),
    (∀ x i, (decode x).1 i = x (e i)) ∧
    (∀ j, ∃ U : Finset {i // (R.lower i).isSome}, U.card ≤ 3 ∧
      ∀ x y, (∀ i ∈ U, (R.A *ᵥ x) i = (R.A *ᵥ y) i) → (decode x).2 j = (decode y).2 j) ∧
    intVec ℝ u ∈ R.Q ∧ decode u = z ∧
    (∀ y ∈ ys, decode y ∈ xs ∧ (c ⬝ᵥ u ≤ c ⬝ᵥ y → P.price (decode y) ≤ P.price z)) ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ ψ : (Fin N → ℤ) → G, R.labels (3*ν) ψ →
        ListsMaxima ys (fun x ↦ intVec ℝ x ∈ R.Q) (c ⬝ᵥ ·) ψ

/-- A branch keeps the original coordinates, three readings per trace
on copies of the terminals, and the arc differences of the private networks.
The profit is the negated cost after clearing denominators. -/
structure potentialsWithTablesStrong_aux_expansion {N M : ℕ}
    (P : Potentials n m t) (S : Finset (Fin t)) (z : P.Solution)
    (R : Readings N M) (c : Fin N → ℤ) (e : Fin n ↪ Fin N)
    (fee : Fin t → (Fin n → ℤ) → ℚ → Prop)
    (bill : (Fin N → ℤ) → Fin t → ℚ) : Prop where
  traceRows : ∀ j i, ∃ a : {a // (R.lower a).isSome}, ∀ x : Fin N → ℤ,
      intVec ℝ x ∈ R.Q → trace (P.y j) (x ∘ e) i = (R.A *ᵥ x) a
  costs : ∀ j ∉ S, potentialsWithTablesStrong_aux_prices (P.C j) (P.y j) (fee j)
  forward : ∀ x, intVec ℝ x ∈ R.Q →
    potentialsWithTablesStrong_aux_charges P S z fee (x ∘ e) (bill x)
  backward : ∀ x p, potentialsWithTablesStrong_aux_charges P S z fee x p →
    ∃ u, intVec ℝ u ∈ R.Q ∧ u ∘ e = x ∧ bill u = p
  score : ∃ a b : ℚ, 0 < b ∧ ∀ x, intVec ℝ x ∈ R.Q →
    ((c ⬝ᵥ x : ℤ) : ℚ) = a - b * (IP.evaluate P.cost.val (x ∘ e) + ∑ j, bill x j)

private theorem potentialsWithTablesStrong_aux_locality {N M : ℕ}
    (P : Potentials n m t) (R : Readings N M) (e : Fin n ↪ Fin N)
    (rows : ∀ j i, ∃ a : {a // (R.lower a).isSome}, ∀ x : Fin N → ℤ,
      intVec ℝ x ∈ R.Q → trace (P.y j) (x ∘ e) i = (R.A *ᵥ x) a)
    (pick : (j : Fin t) → Triple → Fin (P.C j).size) :
    ∃ f : (Fin N → ℤ) → P.Solution, (∀ x i, (f x).1 i = x (e i)) ∧
      (∀ j, ∃ U : Finset {a // (R.lower a).isSome}, U.card ≤ 3 ∧
        ∀ x y, (∀ a ∈ U, (R.A *ᵥ x) a = (R.A *ᵥ y) a) → (f x).2 j = (f y).2 j) ∧
      ∀ x, intVec ℝ x ∈ R.Q → f x = potentialsWithTablesStrong_aux_project P pick (x ∘ e) := by
  choose row eq using rows
  refine ⟨fun x ↦ (x ∘ e,fun j ↦ pick j fun i ↦ (R.A *ᵥ x) (row j i)),fun _ _ ↦ rfl,?_,?_⟩
  · intro j
    refine ⟨univ.image (row j),card_image_le.trans (by simp),fun x y agree ↦ ?_⟩
    exact congrArg (pick j) (funext fun i ↦ agree (row j i) (mem_image_of_mem _ (mem_univ _)))
  intro x hx
  exact Prod.ext rfl (funext fun j ↦ congrArg (pick j) (funext fun i ↦ (eq j i x hx).symm))

private theorem potentialsWithTablesStrong_aux_certify {N M : ℕ}
    {P : Potentials n m t} {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    {S : Finset (Fin t)} {z : P.Solution} {R : Readings N M} {c : Fin N → ℤ} {e : Fin n ↪ Fin N}
    {fee : Fin t → (Fin n → ℤ) → ℚ → Prop} {bill : (Fin N → ℤ) → Fin t → ℚ}
    {pick : (j : Fin t) → Triple → Fin (P.C j).size}
    (hd : potentialsWithTables_aux_default P d)
    (which : potentialsWithTablesStrong_aux_choice P d S z pick)
    (expansion : potentialsWithTablesStrong_aux_expansion P S z R c e fee bill)
    (ys : List (Fin N → ℤ)) (valid : ∀ y ∈ ys, intVec ℝ y ∈ R.Q)
    (optimal : ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ ψ : (Fin N → ℤ) → G, R.labels (3*ν) ψ →
        ListsMaxima ys (fun x ↦ intVec ℝ x ∈ R.Q) (c ⬝ᵥ ·) ψ) :
    let decode := fun y ↦ potentialsWithTablesStrong_aux_project P pick (y ∘ e)
    (∀ y ∈ ys, P.Feasible (decode y)) ∧
      (∀ w, P.Feasible w → potentialsWithTables_aux_exceptions P d w ⊆ S →
        (∀ j ∈ S, z.2 j = w.2 j) →
        ∀ xs, (∀ y ∈ ys, decode y ∈ xs) → potentialsWithTables_aux_branch P g ν xs w) := by
  intro decode
  have project (y) (hy : y ∈ ys) := potentialsWithTablesStrong_aux_project_price hd
    which expansion.costs (expansion.forward y (valid y hy))
  refine ⟨fun y h ↦ (project y h).1,?_⟩
  intro w hw all same xs retain
  have fits := potentialsWithTablesStrong_aux_attain hd w hw S all fee expansion.costs
  have paidAt : potentialsWithTablesStrong_aux_charges P S z fee w.1
      (fun j ↦ ((P.C j).entry (w.2 j)).c) := by
    refine ⟨fits.1,fun j ↦ ?_⟩
    have ok := fits.2 j
    by_cases h : j ∈ S
    · rw [same j h]
      exact ok
    simpa only [h,↓reduceIte] using ok
  obtain ⟨u,hu,old,paid⟩ := expansion.backward _ _ paidAt
  obtain ⟨f,coords,locality,eqf⟩ := potentialsWithTablesStrong_aux_locality P R e expansion.traceRows pick
  refine ⟨N,M,R,c,e,f,ys,u,coords,locality,hu,?_,?_,optimal⟩
  · rw [eqf u hu,old]
    apply potentialsWithTablesStrong_aux_recover _ hw all
    exact fun j ↦ ⟨fun h ξ ↦ ((which j).1 h ξ).trans (same j h),(which j).2⟩
  intro y hy
  rw [eqf y (valid y hy)]
  refine ⟨retain y hy,fun le ↦ (project y hy).2.trans ?_⟩
  obtain ⟨a,b,pos,eq⟩ := expansion.score
  have h : ((c ⬝ᵥ u : ℤ) : ℚ) ≤ ((c ⬝ᵥ y : ℤ) : ℚ) := by exact_mod_cast le
  rw [eq u hu,eq y (valid y hy),old,paid] at h
  unfold Potentials.price
  apply le_of_mul_le_mul_left _ pos
  linarith only [h]

/-- Repeating a trace bound once per option when forming the rows keeps
the size of every nonconstant trace range below the number of rows. -/
private theorem potentialsWithTablesStrong_aux_total {N M : ℕ} (R : Readings N M)
    (width : ∀ i l, R.lower i = some l → R.upper i - l ≤ (M : ℤ)) :
    R.Ξ ≤ (N + M + 2)^2 := by
  calc
    _ ≤ ∑ _i : Fin M, M := by
      apply sum_le_sum
      intro i _
      cases eq : R.lower i with
      | none => simp
      | some l =>
        have bound := width i l eq
        simp only [Option.getD_some]
        omega
    _ = M * M := by simp
    _ ≤ _ := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- Run the two-variable listing algorithm on a single branch. The
projection of the returned array works for every label simultaneously. -/
theorem potentialsWithTablesStrong_aux_run (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (program : Program) (r b : ℕ), ∀ {n m t N M : ℕ}
      (P : Potentials n m t) (d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size)
      (S : Finset (Fin t)) (z : P.Solution) (R : Readings N M) (c : Fin N → ℤ)
      (e : Fin n ↪ Fin N) (pick : (j : Fin t) → Triple → Fin (P.C j).size)
      (fee : Fin t → (Fin n → ℤ) → ℚ → Prop) (bill : (Fin N → ℤ) → Fin t → ℚ),
      potentialsWithTables_aux_default P d →
      potentialsWithTablesStrong_aux_choice P d S z pick →
      potentialsWithTablesStrong_aux_expansion P S z R c e fee bill →
      ComponentPacking (linkGraph P.bounds.A P.y) q →
      (∃ (D : Fin t → Set (Fin N)) (s : Fin t → Fin N → ℤˣ),
        (∀ x, x ∉ Set.range e → ∀ i j, x ∈ D i → x ∈ D j → i = j) ∧
        (∀ j v, e v ∈ D j → some (v,s j (e v)) ∈ Set.range (P.y j)) ∧
        ∀ a x y, (linkGraph R.A Fin.elim0).Joins a x y →
          (∃ b v w, e v = x ∧ e w = y ∧ (linkGraph P.bounds.A P.y).Joins b v w ∧
            (linkGraph P.bounds.A P.y).σ b = (linkGraph R.A Fin.elim0).σ a) ∨
          ∃ j, x ∈ D j ∧ y ∈ D j ∧ (linkGraph R.A Fin.elim0).σ a = s j x * s j y) →
      Bornology.IsBounded R.Q →
      (∀ i l, R.lower i = some l → R.upper i - l ≤ (M : ℤ)) →
      StrongRun program r b (N + M) (.pair R.systemInput (.integerVector c)) fun out ↦
        let decode := fun y ↦ potentialsWithTablesStrong_aux_project P pick (y ∘ e)
        ∃ ys : List (Fin N → ℤ), out = .ofList .integerVector ys ∧
          (∀ y ∈ ys, P.Feasible (decode y)) ∧
            (∀ w, P.Feasible w → potentialsWithTables_aux_exceptions P d w ⊆ S →
              (∀ j ∈ S, z.2 j = w.2 j) →
              ∀ xs, (∀ y ∈ ys, decode y ∈ xs) → potentialsWithTables_aux_branch P g ν xs w) := by
  obtain ⟨program,r,b,run⟩ := potentialsWithTables_aux_pairs q g ν 2 hg hν
  refine ⟨program,r,b,?_⟩
  rintro n m t N M P d S z R c e pick fee bill hd which expansion packed
    ⟨D,s,own,ends,links⟩ bounded width
  have lifted := potentialsWithTablesStrong_aux_sites P R e D s packed own ends links
  obtain ⟨cost,out,exec,calls,time,bits,ys,eq,valid,best⟩ := run R c bounded lifted
    (potentialsWithTablesStrong_aux_total R width)
  exact ⟨cost,out,exec,calls,time,bits,ys,eq,
    potentialsWithTablesStrong_aux_certify hd which expansion ys valid best⟩

theorem potentialsWithTables_aux_restore {G : Type} [AddCommGroup G] [Fintype G]
    (P : Potentials n m t) (xs : List P.Solution) (z : P.Solution)
    (branch : potentialsWithTables_aux_branch P g ν xs z)
    (order : Fintype.card G ≤ g) {ψ : P.Solution → G} (label : P.labels ν ψ) :
    ∃ y ∈ xs, ψ y = ψ z ∧ P.price y ≤ P.price z := by
  obtain ⟨N,M,R,c,e,decode,ys,u,coords,loc,feas,eq,retain,best⟩ := branch
  have lab := potentialsWithTables_aux_pull P R e decode coords loc label
  have hit : (ψ ∘ decode) u = ψ z := congrArg ψ eq
  obtain ⟨y,hy,same,optimal⟩ := best order _ lab (ψ z) ⟨u,feas,hit⟩
  exact ⟨_,(retain y hy).1,same,(retain y hy).2 (optimal u feas hit)⟩

end potentialsWithTables_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end
