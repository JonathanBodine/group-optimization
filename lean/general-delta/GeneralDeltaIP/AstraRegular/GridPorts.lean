import GeneralDeltaIP.AstraRegular.GridGates

/-! # Weighted readings on a complete bipartite graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} [Fintype E] {k : ℕ}

abbrev Board (k : ℕ) := Fin k × Fin k

def Fits (common : Bool) (a b : Bits 𝕜 (Board k)) : Prop :=
  (∀ i, Mode common (fun j ↦ a (i,j))) ∧ (∀ j, Mode common (fun i ↦ b (i,j)))

/-- Two labels per edge, each joining its own endpoint to a free coordinate.
All assignments satisfying the local sum or equality conditions lift. -/
def HasCode (U : Space 𝕜 E) (k : ℕ) (common : Bool) : Prop :=
  ∃ (r p q : Board k → E) (A B L R : Board k → 𝕜ˣ),
    (∀ x ∈ U, ∃ a b, Fits common a b ∧ ∀ z,
      x (p z) = ↑(A z) * a z + ↑(L z) * x (r z) ∧
      x (q z) = ↑(B z) * b z + ↑(R z) * x (r z)) ∧
    (∀ a b u : Bits 𝕜 (Board k), Fits common a b → ∃ x ∈ U, ∀ z,
      x (r z) = u z ∧ x (p z) = ↑(A z) * a z + ↑(L z) * u z ∧
      x (q z) = ↑(B z) * b z + ↑(R z) * u z)

def ForceCode (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space 𝕜 E) (common : Bool), OmitBoth n V ∧ HasCode V k common

def CodeDensity (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n a k : ℕ, Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (common : Bool),
    OmitBoth n U → HasCode U k common → k * k ≤ a * (2*k)

end

section

variable {E : Type} [Fintype E] {k : ℕ}

abbrev Ends (k : ℕ) := Fin k ⊕ Fin k

def edge (v : Ends k) (t : Fin k) : Board k := Sum.elim (fun i ↦ (i,t)) (fun j ↦ (t,j)) v

/-- Disjoint circuits indexed by vertices and by edges. Each incidence
label reads the weighted sum of one allowed coordinate on each incident circuit. -/
structure Ports (U : Space 𝕜 E) (common : Bool) (C : Ends k → Set E) (D : Board k → Set E)
    (K : Ends k → Set E) (L : Board k → Set E) (p : Ends k → Fin k → E)
    (r : Board k → E) (e : Ends k → Fin k → E) : Prop where
  inj : Injective (Sum.elim C D)
  dir : Direct U (Set.range (Sum.elim C D))
  normal : Normal U (Set.range (Sum.elim C D))
  left : ∀ v t, p v t ∈ C v
  right : ∀ z, r z ∈ D z
  mode : ∀ v (x : Bits 𝕜 E), Allows (C v) (K v) x → Mode common (x ∘ p v)
  read : ∀ v t, ∃ a b : 𝕜ˣ, ∀ x ∈ U, Allows (C v) (K v) x → Allows (D (edge v t)) (L (edge v t)) x →
    x (e v t) = ↑a * x (p v t) + ↑b * x (r (edge v t))
  realize : ∀ v (y : Bits 𝕜 (Fin k)), Mode common y → ∃ x : Bits 𝕜 E, Allows (C v) (K v) x ∧ ∀ t, x (p v t) = y t
  free : ∀ z (b : 𝕜), ∃ x : Bits 𝕜 E, Allows (D z) (L z) x ∧ x (r z) = b

def PortSelection (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ b : ℕ, 1 ≤ b ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A B : Set (Set E)),
      Bipartite U A B → A.ncard = 2 * (2*k) → B.ncard = b →
      ∃ (common : Bool) (C : Ends k → Set E), ∃ D K L p r e, Ports U common C D K L p r e

def PortProjection (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] {k : ℕ} (U : Space 𝕜 E) (common : Bool) (C : Ends k → Set E)
    D K L p r e, Ports U common C D K L p r e → ∃ J : Set E, HasCode (center U J) k common

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B : Set (Set E)} {k : ℕ}

theorem Bipartite.sums (bic : Bipartite U A B) (C : Set E) (c : C ∈ A) (D : Set E)
    (d : D ∈ B) : ∃ (e : E) (S T : Bits 𝕜 E), splits C S ∧ splits D T ∧
      ∀ x ∈ U, x e = response (x * S) C + response (x * T) D := by
  obtain ⟨e,_,S,T,s,t,dep⟩ := bic.pairs C c D d
  exact ⟨e,S,T,s,t,dep⟩

theorem edge_injective (v : Ends k) : Injective (edge v) := by
  cases v with
  | inl i => exact fun _ _ eq ↦ congrArg Prod.snd eq
  | inr j => exact fun _ _ eq ↦ congrArg Prod.fst eq

theorem name_set {T I : Type} [Fintype T] [Fintype I] (P : Set T)
    (cnt : P.ncard = Fintype.card I) : ∃ f : I → T, Injective f ∧ ∀ i, f i ∈ P := by
  let g : P ≃ I := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,cnt])
  exact ⟨fun i ↦ (g.symm i).val,Subtype.val_injective.comp g.symm.injective,
    fun i ↦ (g.symm i).property⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B : Set (Set E)} {k : ℕ}

theorem Bipartite.indexed (bic : Bipartite U A B) {C : Ends k → Set E} {D : Board k → Set E}
    (cl : Injective C) (dr : Injective D) (ca : ∀ v, C v ∈ A) (db : ∀ z, D z ∈ B) :
    Injective (Sum.elim C D) ∧ Direct U (Set.range (Sum.elim C D)) := by
  have diff (v z) : C v ≠ D z :=
    fun eq ↦ Set.disjoint_left.mp bic.sep (ca v) (eq.symm ▸ db z)
  constructor
  · rintro (v|z) (w|t) eq
    · exact congrArg Sum.inl (cl eq)
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    exact congrArg Sum.inr (dr eq)
  apply bic.direct.subset
  rintro _ ⟨v|z,rfl⟩
  · exact .inl (ca v)
  exact .inr (db z)

theorem portSelection_of_gates [Fintype 𝕜] (thin : BothSides 𝕜) (left : LeftGate 𝕜) (right : RightGate 𝕜) :
    PortSelection 𝕜 := by
  intro k hk
  obtain ⟨b,hb,sel⟩ := thin (2*k) (k*k) (by omega) (by nlinarith)
  refine ⟨b,hb,?_⟩
  intro E _ U A B bic ha h
  obtain ⟨C₀,c₀⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨i,_⟩ := bic.direct.nonempty _ (Or.inl c₀)
  let _ : Nonempty E := ⟨i⟩
  choose! e M N ms ns sums using bic.sums
  obtain ⟨F,fa,Q,qb,hf,hq,u,uni⟩ := sel A B M ha h ms
  obtain ⟨C,cl,cf⟩ := name_set (I := Ends k) F (by simp [Ends,hf,two_mul])
  obtain ⟨D,dr,dq⟩ := name_set (I := Board k) Q (by simp [Board,hq])
  have ca (v) := fa (cf v)
  have db (z) := qb (dq z)
  have row (v : Ends k) := left (C v) (M (C v)) Q u (D ∘ edge v)
    (uni _ (cf v)) (dr.comp (edge_injective v)) (fun t ↦ dq _)
  choose K p gate using row
  have col (z : Board k) := right (D z) (N (C (.inl z.1)) (D z)) (N (C (.inr z.2)) (D z))
    (ns _ (ca _) _ (db z)) (ns _ (ca _) _ (db z))
  choose L sub r spot a b pair free using col
  obtain ⟨inj,direct⟩ := bic.indexed cl dr ca db
  refine ⟨u,C,D,K,L,p,r,fun v t ↦ e (C v) (D (edge v t)),inj,direct,?_,
    fun v t ↦ (gate v).inside ((gate v).spot t),fun z ↦ sub z (spot z),
    fun v ↦ (gate v).mode,?_,fun v ↦ (gate v).realize,free⟩
  · rintro _ ⟨v|z,rfl⟩
    · exact bic.normal _ (.inl (ca v))
    exact bic.normal _ (.inr (db z))
  intro v t
  obtain ⟨u,eval⟩ := (gate v).eval t
  cases v with
  | inl i =>
    refine ⟨u,a (i,t),?_⟩
    intro x hx cv d
    exact (sums _ (ca (.inl i)) _ (db (i,t)) x hx).trans (congrArg₂ (· + ·)
      (eval x cv) (pair (i,t) x d).1)
  | inr j =>
    refine ⟨u,b (t,j),?_⟩
    intro x hx cv d
    exact (sums _ (ca (.inr j)) _ (db (t,j)) x hx).trans (congrArg₂ (· + ·)
      (eval x cv) (pair (t,j) x d).2)

end

section

theorem portProjection : PortProjection 𝕜 := by
  intro E _ k U common C D K L p r e ports
  obtain ⟨J,allowed,patch⟩ :=
    patching U (Sum.elim C D) (Sum.elim K L) ports.inj ports.dir ports.normal
  choose a' b' test using ports.read
  have read (x : Bits 𝕜 E) (hx : x ∈ center U J) (v : Ends k) (t : Fin k) :
      x (e v t) = ↑(a' v t) * x (p v t) + ↑(b' v t) * x (r (edge v t)) :=
    test v t x hx.1 (allowed x hx (.inl v)) (allowed x hx (.inr (edge v t)))
  refine ⟨J,r,fun z ↦ e (.inl z.1) z.2,fun z ↦ e (.inr z.2) z.1,
    fun z ↦ a' (.inl z.1) z.2,fun z ↦ a' (.inr z.2) z.1,
    fun z ↦ b' (.inl z.1) z.2,fun z ↦ b' (.inr z.2) z.1,?_,?_⟩
  · intro x hx
    refine ⟨fun z ↦ x (p (.inl z.1) z.2),fun z ↦ x (p (.inr z.2) z.1),⟨?_,?_⟩,?_⟩
    · exact fun i ↦ ports.mode (.inl i) x (allowed x hx (.inl (.inl i)))
    · exact fun j ↦ ports.mode (.inr j) x (allowed x hx (.inl (.inr j)))
    rintro ⟨i,j⟩
    exact ⟨read x hx (.inl i) j,read x hx (.inr j) i⟩
  intro a b u fits
  let endpoint : Ends k → Bits 𝕜 (Fin k) :=
    Sum.elim (fun i j ↦ a (i,j)) (fun j i ↦ b (i,j))
  have mode (v : Ends k) : Mode common (endpoint v) := by
    cases v with
    | inl i => exact fits.1 i
    | inr j => exact fits.2 j
  choose left okLeft value using fun v ↦ ports.realize v (endpoint v) (mode v)
  choose right okRight bit using fun z ↦ ports.free z (u z)
  have ok (i : Ends k ⊕ Board k) :
      Allows (Sum.elim C D i) (Sum.elim K L i) (Sum.elim left right i) := by
    cases i with
    | inl v => exact okLeft v
    | inr z => exact okRight z
  obtain ⟨x,hx,same⟩ := patch (Sum.elim left right) ok
  have free (z : Board k) : x (r z) = u z :=
    (same (.inr z) _ (ports.right z)).trans (bit z)
  have eval (v : Ends k) (t : Fin k) : x (e v t) =
      ↑(a' v t) * endpoint v t + ↑(b' v t) * u (edge v t) := by
    have val : x (p v t) = endpoint v t :=
      (same (.inl v) _ (ports.left v t)).trans (value v t)
    rw [read x hx,val,free]
  refine ⟨x,hx,?_⟩
  rintro ⟨i,j⟩
  exact ⟨free (i,j),eval (.inl i) j,eval (.inr j) i⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
