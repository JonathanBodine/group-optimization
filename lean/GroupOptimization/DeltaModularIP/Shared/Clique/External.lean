import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation
import GroupOptimization.DeltaModularIP.Shared.Clique.Visible
import GroupOptimization.DeltaModularIP.Shared.Routing.RouteContract
import GroupOptimization.DeltaModularIP.Shared.Signed.Shared

/-! # Placing the interior, ordinary boundary and chosen spokes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}

abbrev Poles {Y : Set M} {k : ℕ} (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (m : ℕ) :=
  S ⊕ F ⊕ Fin m

def upper (T : E → Set M) (I : Set E) {H : Type} (q : H → E) (i : E) : Set M :=
  if i ∈ I ∪ Set.range q then ∅ else T i

structure Layout (X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) (D : Set M) (I : Set E) (S : Set (M ⊕ E))
    (F : Set (Hub Y k)) (j₀ : F → E) (r₀ : Poles S F m → M)
    (L₀ : Poles S F m → Set (M ⊕ E)) : Prop where
  inside : ∀ i ∈ I, sees X t f R i ⊆ D
  live : ∀ i ∉ I, (sees X t f R i).Nonempty
  border : ∀ i ∉ I, ∀ v ∈ sees X t f R i, v ∈ D → Sum.inl v ∈ S
  boundary : ∀ s : S, s.val = Sum.inl (r₀ (.inl s))
  frequent : ∀ i ∉ I, ∀ h, Spoke X t f g R Y i h → h ∈ F
  selected : ∀ h : F, j₀ h ∉ I ∧ Spoke X t f g R Y (j₀ h) h.val ∧
    r₀ (.inr (.inl h)) ∈ sees X t f R (j₀ h)
  separate : Injective j₀
  full : Full (stars (upper (sees X t f R) I j₀)) L₀
  root : ∀ i, Sum.inl (r₀ i) ∈ L₀ i
  ordinary : ∀ i, r₀ i ∈ R
  spare : ∀ i : Fin m, r₀ (.inr (.inr i)) ∉ D

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A large complement for every proposed parent -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

def combined (t : E → E) (I : Set E) (e : E) : Option E :=
  if t e ∈ I then none else some (t e)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Reading an endpoint in the cell of a specified label -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function Binary Block
open scoped Classical

theorem pastingIndependent :
    open Finset Matrix Module Cap Saturation in
    open Signed in
    ∀ {E : Type} (X H : Space E) (t : E → E) (I : Set E), Independent X t →
      let J := t ⁻¹' I
      Independent (center H Jᶜ ⊔ center X J) (combined t I) := by
  intro E X H t I split J T u hu
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
  let S := combined t I ⁻¹' T
  have same : S.indicator x = if none ∈ T then x else 0 := by
    funext e
    by_cases he : t e ∈ I
    · by_cases h : none ∈ T <;> simp [Set.indicator,S,combined,he,h]
    have zero := (Wing.mem_center_iff.mp hx).2 e (show e ∈ Jᶜ from he)
    by_cases h : none ∈ T <;> simp [Set.indicator,zero,h]
  have left : S.indicator x ∈ center H Jᶜ := by
    rw [same]
    split_ifs
    · exact hx
    · exact Submodule.zero_mem _
  have right : S.indicator z ∈ center X J := by
    refine Wing.mem_center_iff.mpr ⟨split {i | (if i ∈ I then none else some i) ∈ T} z hz.1,?_⟩
    intro e he
    simp [Set.indicator,(Wing.mem_center_iff.mp hz).2 e he]
  exact Submodule.mem_sup.mpr ⟨_,left,_,right,(Set.indicator_add S x z).symm⟩

variable {E M : Type} [Fintype E] [Fintype M] {n k : ℕ} {U X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {P : Set E} {q : Edge n → E} {p : M → M} {r : Fin n → M}
    {L : Fin n → Set (M ⊕ E)}

/-- Restricting the witness to the label's cell discards only pins,
so the first endpoint still has a nonzero reading after collapse. -/
theorem Folded.first_contact (folded : Folded U X t f g R Y P q p r L) (e : Edge n) :
    ∃ v ∈ sees X t f R (t (q e)), Sum.inl v ∈ L e.val.1 := by
  obtain ⟨x,hx,supp,eq⟩ := folded.labels.pair e
  let D := t ⁻¹' {t (q e)}
  let y := D.indicator x
  have hy : y ∈ X := folded.visible.pieces.1 {t (q e)} x hx
  have sub : support (x-y) ⊆ P := by
    intro j hj
    have out : j ∉ D := fun h ↦ hj (sub_eq_zero.mpr (Set.indicator_of_mem h x).symm)
    have nz : x j ≠ 0 := fun h ↦ hj (sub_eq_zero.mpr (h.trans (Set.indicator_of_notMem out x).symm))
    exact (supp nz).resolve_left (fun h ↦ out (h.symm ▸ (show q e ∈ D from rfl)))
  have pins := folded.labels.pins _ (X.sub_mem hx hy) sub
  rw [map_sub,map_sub,sub_eq_zero] at pins
  have hit : collapse p (f y) (p (r e.val.1)) ≠ 0 := by
    rw [← pins,eq,collapse_pair]
    exact mem_pair.mpr (.inl ⟨rfl,folded.labels.distinct.ne e.property.ne⟩)
  rw [collapse_apply] at hit
  obtain ⟨v,hv,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  have pv : p v = p (r e.val.1) := Set.mem_toFinset.mp hv
  have vr := (folded.visible.live y hy nz).resolve_right (folded.away _ _ pv)
  obtain ⟨j,hj,bd⟩ := folded.visible.pieces.1.boundary_witness hy nz
  have inside : j ∈ D := by
    by_contra out
    exact hj (Set.indicator_of_notMem out x)
  rw [show t j = t (q e) from inside] at bd
  exact ⟨v,⟨bd,vr⟩,(folded.ordinary _ _).mpr ⟨vr,pv⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Large edge rank outside every combined parent -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Binary Function
open scoped Classical

/-- Among the surviving indices take a star based at the least one. -/
private theorem rank_of_first {n N a b : ℕ} (ι : Fin n ↪o Fin N) (T : Set (Edge N))
    (bad : Set (Fin n)) (small : bad.ncard ≤ a+3) (large : limit b + a + 6 ≤ n)
    (keep : ∀ e : Edge n, e.val.1 ∉ bad → onEdges ι e ∈ T) :
    b+2 < edgeRank T := by
  have total := Set.ncard_add_ncard_compl bad
  rw [Nat.card_fin] at total
  obtain ⟨A,sub,size⟩ := Set.exists_subset_card_eq (show limit b + 2 ≤ badᶜ.ncard by omega)
  have h : A.toFinset.card = limit b + 2 := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
  let s := A.toFinset.orderEmbOfFin h
  have good : s 0 ∉ bad := sub (Set.mem_toFinset.mp (A.toFinset.orderEmbOfFin_mem h 0))
  let edge (j : Fin (limit b + 1)) : Edge n := ⟨(s 0,s j.succ),s.strictMono (Fin.succ_pos j)⟩
  let star (j : Fin (limit b + 1)) : T := ⟨onEdges ι (edge j),keep _ good⟩
  have inj : Injective star := by
    intro i j eq
    exact Fin.succ_injective _ (s.injective (ι.injective
      (congrArg (fun z : T ↦ z.val.val.2) eq)))
  have many := Nat.card_le_card_of_injective star inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at many
  by_contra! low
  have few : T.ncard ≤ limit b :=
    (countEdges N T).trans (Nat.pow_le_pow_right (by decide : 0 < 2) low)
  omega

theorem parentRanks :
    open Finset Matrix Module Cap Saturation in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {n N k b a m : ℕ}
      (U X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (P : Set E)
      (q : Edge N → E) (ι : Fin n ↪o Fin N) (p : M → M) (r : Fin n → M)
      (L : Fin n → Set (M ⊕ E)) (D : Set M) (I : Set E) (S : Set (M ⊕ E))
      (F : Set (Hub Y k)) (j₀ : F → E) (r₀ : Poles S F m → M)
      (L₀ : Poles S F m → Set (M ⊕ E)),
      Folded U X t f g R Y P (q ∘ onEdges ι) p r L →
      Layout X t f g R Y D I S F j₀ r₀ L₀ →
      {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}.ncard ≤ a → limit b + a + 6 ≤ n →
      ∀ c, b+2 < edgeRank (q ⁻¹' (combined t I ⁻¹' {c}))ᶜ := by
  intro E M _ _ n N k b a m U X t f g R Y P q ι p r L D I S F j₀ r₀ L₀ folded layout small large c
  cases c with
  | none =>
    apply rank_of_first ι _ {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}
      (small.trans (Nat.le_add_right a 3)) large
    intro e good hit
    change combined t I ((q ∘ onEdges ι) e) = none at hit
    simp [combined] at hit
    obtain ⟨v,hv,mem⟩ := folded.first_contact e
    exact good ⟨v,⟨hv.2,layout.inside _ hit hv⟩,mem⟩
  | some i =>
    let B : Set (M ⊕ E) := Sum.inl '' sees X t f R i
    have bound : B.ncard ≤ 3 := le_trans Set.ncard_image_le (folded.visible.small i)
    apply rank_of_first ι _ {j | ¬ Disjoint (L j) B}
      ((Signed.touched L folded.full.2.1 B).trans (bound.trans (Nat.le_add_left 3 a))) large
    intro e good hit
    change combined t I ((q ∘ onEdges ι) e) = some i at hit
    have eq : t ((q ∘ onEdges ι) e) = i := by
      unfold combined at hit
      split_ifs at hit
      exact Option.some.inj hit
    obtain ⟨v,hv,mem⟩ := folded.first_contact e
    rw [eq] at hv
    exact good (Set.not_disjoint_iff.mpr ⟨_,mem,v,hv,rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Terminal potentials and their interior projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

variable [Fintype M]

def price (h : Hub Y k) (p : Bits M) (u : Bits (Fin k)) :=
  h.1 ⬝ᵥ (fun y ↦ p y.val) + h.2 ⬝ᵥ u

def scores (r₀ : Poles S F m → M) (p : Bits M) (u : Bits (Fin k)) :
    Bits (Poles S F m)
  | .inl s => p (r₀ (.inl s))
  | .inr (.inl h) => price h.val p u
  | .inr (.inr j) => p (r₀ (.inr (.inr j)))

/-- Forget the unprotected exterior coordinates of the routed space.
The interior and all terminal readings have exactly their old joint range. -/
def Retains [Fintype E] (X : Space E) (J : Set E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (r₀ : Poles S F m → M) (H : Relations.Rel E (Poles S F m)) :=
  ∀ (x : Bits E) (z : Bits (Poles S F m)),
    (∃ w ∈ H, Set.EqOn (phys E _ w) x J ∧ marks E _ w = z) ↔
    ∃ p u, Traced (center X Jᶜ) f g x p u ∧ scores r₀ p u = z

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Releasing the chosen physical columns, one folded component at a time -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

structure Placed (X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) (I : Set E) (S : Set (M ⊕ E))
    (F : Set (Hub Y k)) (j₀ : F → E) (r₀ : Poles S F m → M)
    (r₁ : E → M) (i : E) (J : Set E) (slot : M → E) (aux : E) : Prop where
  inside : J ⊆ t ⁻¹' {i}
  clear : i ∈ I → J = ∅
  indep : ∀ x ∈ privateSpace X t i, support x ⊆ J → x = 0
  link : ∀ v ∈ upper (sees X t f R) I j₀ i, v ≠ r₁ i →
    slot v ∈ t ⁻¹' {i} ∧ ∃ x ∈ privateSpace X t i, support x ⊆ insert (slot v) J ∧
      x (slot v) = 1 ∧ f x = pair (r₁ i) v ∧ g x = 0
  spoke : ∀ h : F, j₀ h = i →
    aux ∈ t ⁻¹' {i} ∧ ∃ x ∈ privateSpace X t i, support x ⊆ insert aux J ∧
      x aux = 1 ∧ hub Y f g x = h.val ∧ Single R (r₀ (.inr (.inl h))) (f x)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Localizing traces to components and the interior -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

/-- Only the interior public coordinates and the hub coordinates contribute
to readings of interior words. -/
theorem Visible.transfer (vis : Visible X t f g R Y)
    (inside : ∀ i ∈ I, sees X t f R i ⊆ D) {x : Bits E} {p q : Bits M} {u : Bits (Fin k)}
    (hy : Set.EqOn p q Y) (hd : Set.EqOn p q (D ∩ R))
    (tr : Traced (center X (t ⁻¹' I)ᶜ) f g x p u) :
    Traced (center X (t ⁻¹' I)ᶜ) f g x q u := by
  intro z hz
  rw [tr _ hz]
  apply congrArg (· + g z ⬝ᵥ u)
  refine Pasting.dot_eq (I := support (f z)) Set.Subset.rfl ?_
  intro v hv
  rcases vis.live z hz.1 hv with vr | vy
  · obtain ⟨e,he,hit⟩ := vis.pieces.1.boundary_witness hz.1 (show f z v ≠ 0 from hv)
    exact hd ⟨inside _ ((Pair.mem_onSet.mp hz).2 he) ⟨hit,vr⟩,vr⟩
  exact hy vy

namespace ExternalRead

omit [Fintype E] [Fintype M] in
theorem localize (ind : Independent X t) {z : Bits E}
    (elem : Pair.Elementary (center X (t ⁻¹' I)) z) :
    ∃ i ∉ I, Pair.Elementary (privateSpace X t i) z := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  have out : t e ∉ I := fun h ↦ he (congrFun (LinearMap.mem_ker.mp elem.1.2) ⟨e,h⟩)
  have whole : Pair.Elementary X z := by
    rw [← compl_compl (t ⁻¹' I)] at elem
    exact Pair.elementary_of_onSet (S := (t ⁻¹' I)ᶜ) elem
  let D := t ⁻¹' {t e}
  have nz : D.indicator z ≠ 0 :=
    fun eq ↦ he ((Set.indicator_of_mem (show e ∈ D from rfl) z).symm.trans (congrFun eq e))
  have sub : support (D.indicator z) ⊆ support z := by
    intro a ha
    have ad : a ∈ D := Set.support_indicator_subset ha
    exact fun zero ↦ ha ((Set.indicator_of_mem ad z).trans zero)
  have le := whole.2.2 _ (ind {t e} z whole.1) nz sub
  exact ⟨_,out,Pair.mem_onSet.mpr ⟨whole.1,le.trans Set.support_indicator_subset⟩,
    whole.2.1,fun y hy ↦ whole.2.2 y hy.1⟩

theorem of_elementary {x : Bits E} {p : Bits M} {u : Bits (Fin k)}
    (test : ∀ y, Pair.Elementary X y → y ⬝ᵥ x = f y ⬝ᵥ p + g y ⬝ᵥ u) :
    Traced X f g x p u := by
  let h : Bits E →ₗ[ZMod 2] ZMod 2 := dotProductBilin (ZMod 2) (ZMod 2) x -
    ((dotProductBilin (ZMod 2) (ZMod 2) p).comp f + (dotProductBilin (ZMod 2) (ZMod 2) u).comp g)
  have iff (z : Bits E) : z ∈ LinearMap.ker h ↔ z ⬝ᵥ x = f z ⬝ᵥ p + g z ⬝ᵥ u := by
    change x ⬝ᵥ z - (p ⬝ᵥ f z + u ⬝ᵥ g z) = 0 ↔ _
    rw [sub_eq_zero,dotProduct_comm x,dotProduct_comm p,dotProduct_comm u]
  have le := (span_elementary X).trans (Submodule.span_le.mpr fun z hz ↦ (iff z).mpr (test z hz))
  exact fun z hz ↦ (iff z).mp (le hz)

end ExternalRead

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Terminal scores and ordinary exterior contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

namespace ExternalRead

omit [Fintype E] in
theorem visible_price (vis : Visible X t f g R Y) {y : Bits E} (hy : y ∈ X)
    (p : Bits M) (u : Bits (Fin k)) :
    f y ⬝ᵥ p + g y ⬝ᵥ u = R.indicator (f y) ⬝ᵥ p + price (hub Y f g y) p u := by
  have sum : (fun z : Y ↦ f y z.val) ⬝ᵥ (fun z ↦ p z.val) =
      Y.indicator (f y) ⬝ᵥ p := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro j out
      rw [Set.indicator_of_notMem (show j ∉ Y from fun hj ↦ out ⟨⟨j,hj⟩,rfl⟩),zero_mul]
    intro j
    rw [Set.indicator_of_mem j.property]
  have parts : f y = R.indicator (f y) + Y.indicator (f y) := by
    funext j
    by_cases hj : j ∈ R
    · simp [hj,Set.disjoint_left.mp vis.apart hj]
    by_cases h : j ∈ Y
    · simp [hj,h]
    have off : f y j = 0 := by_contra fun nz ↦ h ((vis.live _ hy nz).resolve_left hj)
    simp [hj,h,off]
  unfold price hub
  rw [← add_assoc,sum]
  conv_lhs => lhs; rw [parts,add_dotProduct]

omit [Fintype E] in
theorem price_add (a b : Hub Y k) (p : Bits M) (u : Bits (Fin k)) :
    price (a+b) p u = price a p u + price b p u := by
  simp only [price,Prod.fst_add,Prod.snd_add,add_dotProduct]
  ac_rfl

/-- Interior coordinates, hubs and ordinary terminal representatives are fixed. -/
def fixed (r₀ : Poles S F m → M) (D : Set M) : Set M :=
  Y ∪ D ∪ {v | ∃ j, ∀ p u, scores r₀ p u j = p v}

def Good (r₀ : Poles S F m → M) (D : Set M) (a : Poles S F m ⊕ M) : Prop :=
  ∀ v, a = .inr v → v ∉ fixed r₀ D

omit [Fintype E] in
theorem terminal (j : Poles S F m) : Good r₀ D (.inl j) := by
  intro _ eq
  cases eq

omit [Fintype E] in
theorem ordinary (vis : Visible X t f g R Y) (lay : Layout X t f g R Y D I S F j₀ r₀ L₀)
    {i : E} (out : i ∉ I) {v : M} (hv : v ∈ sees X t f R i) :
    ∃ a, Good r₀ D a ∧ ∀ p u, Sum.elim (scores r₀ p u) p a = p v := by
  by_cases rep : ∃ j, ∀ p u, scores r₀ p u j = p v
  · obtain ⟨j,hj⟩ := rep
    exact ⟨.inl j,terminal j,hj⟩
  refine ⟨.inr v,?_,fun _ _ ↦ rfl⟩
  rintro w eq
  obtain rfl := Sum.inr.inj eq
  rintro ((hy | hd) | ex)
  · exact Set.disjoint_left.mp vis.apart hv.2 hy
  · let s : S := ⟨_,lay.border _ out v hv hd⟩
    have eqv : v = r₀ (.inl s) := Sum.inl.inj (lay.boundary s)
    exact rep ⟨.inl s,fun p _ ↦ congrArg p eqv.symm⟩
  exact rep ex

end ExternalRead

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Reading an exterior elementary word by its two endpoints -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

namespace ExternalRead

theorem endpoints (vis : Visible X t f g R Y) (lay : Layout X t f g R Y D I S F j₀ r₀ L₀)
    (pos : 0 < m) (y : Bits E) :
    ∃ a c, Pair.Elementary (center X (t ⁻¹' I)) y → Good r₀ D a ∧ Good r₀ D c ∧
      ∀ p u, f y ⬝ᵥ p + g y ⬝ᵥ u =
        Sum.elim (scores r₀ p u) p a + Sum.elim (scores r₀ p u) p c := by
  let j : Poles S F m := .inr (.inr ⟨0,pos⟩)
  by_cases elem : Pair.Elementary (center X (t ⁻¹' I)) y
  · obtain ⟨i,out,e⟩ := localize vis.pieces.1 elem
    have seen (v : M) (hv : v ∈ R) (nz : f y v ≠ 0) : v ∈ sees X t f R i :=
      ⟨⟨_,⟨y,e.1,rfl⟩,nz⟩,hv⟩
    by_cases first : ∃ v ∈ R, f y v ≠ 0
    · obtain ⟨v,hv,nv⟩ := first
      obtain ⟨a,ga,pa⟩ := ordinary vis lay out (seen v hv nv)
      by_cases second : ∃ w ∈ R, v ≠ w ∧ f y w ≠ 0
      · obtain ⟨w,hw,ne,nw⟩ := second
        obtain ⟨c,gc,pc⟩ := ordinary vis lay out (seen w hw nw)
        obtain ⟨eq,zero⟩ := vis.pair i y e v hv w hw ne nv nw
        refine ⟨a,c,fun _ ↦ ⟨ga,gc,fun p u ↦ ?_⟩⟩
        rw [pa,pc,eq,zero,zero_dotProduct,add_zero,pair,add_dotProduct,
          single_dotProduct,single_dotProduct,one_mul,one_mul]
      have one : Single R v (f y) := by
        refine ⟨hv,funext fun w ↦ ?_⟩
        by_cases same : w = v
        · subst w
          simp [hv,(show f y v = 1 from (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nv)]
        rw [Pi.single_eq_of_ne same]
        by_cases hw : w ∈ R
        · rw [Set.indicator_of_mem hw]
          exact by_contra fun nw ↦ second ⟨w,hw,Ne.symm same,nw⟩
        exact Set.indicator_of_notMem hw _
      have spoke : Spoke X t f g R Y i (hub Y f g y) := ⟨y,e,rfl,v,one⟩
      let h : F := ⟨_,lay.frequent i out _ spoke⟩
      refine ⟨a,.inl (.inr (.inl h)),fun _ ↦ ⟨ga,terminal _,fun p u ↦ ?_⟩⟩
      rw [pa,visible_price vis e.1.1,one.2,single_dotProduct,one_mul]
      rfl
    have zero : R.indicator (f y) = 0 := by
      funext v
      by_cases hv : v ∈ R
      · rw [Set.indicator_of_mem hv]
        exact by_contra fun nv ↦ first ⟨v,hv,nv⟩
      exact Set.indicator_of_notMem hv _
    rcases hubOnly _ _ _ _ _ _ vis i (lay.live i out) y e zero with off | ⟨a,b,ha,hb,eq⟩
    · refine ⟨.inl j,.inl j,fun _ ↦ ⟨terminal _,terminal _,fun p u ↦ ?_⟩⟩
      rw [visible_price vis e.1.1,zero,zero_dotProduct,zero_add,off,CharTwo.add_self_eq_zero]
      simp [price]
    let l : F := ⟨a,lay.frequent i out _ ha⟩
    let r : F := ⟨b,lay.frequent i out _ hb⟩
    refine ⟨.inl (.inr (.inl l)),.inl (.inr (.inl r)),
      fun _ ↦ ⟨terminal _,terminal _,fun p u ↦ ?_⟩⟩
    rw [visible_price vis e.1.1,zero,zero_dotProduct,zero_add,eq,price_add]
    rfl
  exact ⟨.inl j,.inl j,fun e ↦ (elem e).elim⟩

end ExternalRead

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Free exterior coordinates with the interior and terminal scores fixed -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

namespace ExternalRead

omit [Fintype E] in
theorem same_scores {p q : Bits M} (u : Bits (Fin k))
    (agree : Set.EqOn p q (fixed r₀ D)) : scores r₀ q u = scores r₀ p u := by
  funext j
  rcases j with s | h | i
  · exact (agree (show r₀ (.inl s) ∈ fixed r₀ D from .inr ⟨.inl s,fun _ _ ↦ rfl⟩)).symm
  · have eq : (fun v : Y ↦ q v.val) = fun v ↦ p v.val :=
      funext fun v ↦ (agree (.inl (.inl v.property))).symm
    change price h.val q u = price h.val p u
    unfold price
    rw [eq]
  exact (agree (show r₀ (.inr (.inr i)) ∈ fixed r₀ D from
    .inr ⟨.inr (.inr i),fun _ _ ↦ rfl⟩)).symm

omit [Fintype E] in
theorem Good.read {a : Poles S F m ⊕ M} (ok : Good r₀ D a) {q v : Bits M}
    (eq : Set.EqOn v q (fixed r₀ D)ᶜ) (z : Bits (Poles S F m)) :
    Sum.elim z q a = Sum.elim z v a := by
  cases a with
  | inl => rfl
  | inr w => exact (eq (ok w rfl)).symm

end ExternalRead

theorem externalRead :
    open Matrix Module Binary Cap Saturation in
    open Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      0 < m → let J := t ⁻¹' I
      ∃ a c : Bits E → Poles S F m ⊕ M,
        (∀ x p u, Traced (center X J) f g x p u → Checks (center X J) a c x (scores r₀ p u) p) ∧
        ∀ (p : Bits M) (u : Bits (Fin k)) (v : Bits M), ∃ q : Bits M,
          scores r₀ q u = scores r₀ p u ∧
          (∀ x, Traced (center X Jᶜ) f g x p u → Traced (center X Jᶜ) f g x q u) ∧
          (∀ x, Traced (center X J) f g x q u ↔ Checks (center X J) a c x (scores r₀ p u) v) := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis lay pos
  let J := t ⁻¹' I
  choose a c test using ExternalRead.endpoints vis lay pos
  refine ⟨a,c,?_,?_⟩
  · intro x p u tr y hy
    exact (tr y hy.1).trans ((test y hy).2.2 p u)
  intro p u v
  let q : Bits M := fun w ↦ if w ∈ ExternalRead.fixed r₀ D then p w else v w
  have agree : Set.EqOn p q (ExternalRead.fixed r₀ D) :=
    fun _ hw ↦ (ite_eq_left hw).symm
  have fresh : Set.EqOn v q (ExternalRead.fixed r₀ D)ᶜ :=
    fun _ hw ↦ (ite_eq_right hw).symm
  have same := ExternalRead.same_scores u agree
  refine ⟨q,same,fun _ ↦ vis.transfer lay.inside
    (fun _ h ↦ agree (.inl (.inl h))) (fun _ h ↦ agree (.inl (.inr h.1))),?_⟩
  have read (y) (hy : Pair.Elementary (center X J) y) :
      f y ⬝ᵥ q + g y ⬝ᵥ u = Sum.elim (scores r₀ p u) v (a y) +
        Sum.elim (scores r₀ p u) v (c y) := by
    obtain ⟨ga,gc,eq⟩ := test y hy
    rw [eq,same,ga.read fresh,gc.read fresh]
  intro x
  exact ⟨fun tr y hy ↦ (tr y hy.1).trans (read y hy),
    fun checks ↦ ExternalRead.of_elementary fun y hy ↦ (checks y hy).trans (read y hy).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Splitting and splicing the physical readings of a trace -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Matrix Binary Block Function
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] {k : ℕ} {X U : Space E}
    {J : Set E} {t : E → C} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {x y : Bits E} {p : Bits M} {u : Bits (Fin k)}

theorem Traced.congr (h : Traced (center X Jᶜ) f g x p u) (eq : Set.EqOn x y J) :
    Traced (center X Jᶜ) f g y p u := by
  intro z hz
  rw [← Pasting.dot_eq (Pair.mem_onSet.mp hz).2 eq]
  exact h _ hz

theorem Traced.congr_outside (h : Traced (center X J) f g x p u) (eq : Set.EqOn x y Jᶜ) :
    Traced (center X J) f g y p u := by
  rw [← compl_compl J] at h ⊢
  exact h.congr eq

theorem Independent.traced_iff (split : Independent X t) (I : Set C) :
    Traced X f g x p u ↔ Traced (center X (t ⁻¹' I)ᶜ) f g x p u ∧
      Traced (center X (t ⁻¹' I)) f g x p u := by
  let J := t ⁻¹' I
  constructor
  · exact fun h ↦ ⟨fun z hz ↦ h z hz.1,fun z hz ↦ h z hz.1⟩
  rintro ⟨inside,outside⟩ z hz
  have left : J.indicator z ∈ center X Jᶜ :=
    Wing.mem_center_iff.mpr ⟨split _ _ hz,fun _ he ↦ Set.indicator_of_notMem he z⟩
  have right : Jᶜ.indicator z ∈ center X J :=
    Wing.mem_center_iff.mpr ⟨split Iᶜ _ hz,fun e he ↦
      Set.indicator_of_notMem (show e ∉ Jᶜ from fun hn ↦ hn he) z⟩
  have sum : z = J.indicator z + Jᶜ.indicator z := by
    funext e
    by_cases h : e ∈ J <;> simp [h]
  rw [sum,add_dotProduct,inside _ left,outside _ right,map_add,map_add,
    add_dotProduct,add_dotProduct]
  ac_rfl

theorem Independent.splice (split : Independent X t) (I : Set C)
    (inside : Traced (center X (t ⁻¹' I)ᶜ) f g x p u)
    (outside : Traced (center X (t ⁻¹' I)) f g y p u) :
    Traced X f g ((t ⁻¹' I).piecewise x y) p u := by
  apply (split.traced_iff I).mpr
  exact ⟨inside.congr (fun _ h ↦ (Set.piecewise_eq_of_mem _ _ _ h).symm),
    outside.congr_outside (fun _ h ↦ (Set.piecewise_eq_of_notMem _ _ _ h).symm)⟩

omit [Fintype E] in
private theorem empty_indep (X : Space E) : ∀ z ∈ X, support z ⊆ (∅ : Set E) → z = 0 := by
  intro z _ sub
  exact funext fun i ↦ by_contra fun ne ↦ (sub (show i ∈ support z from ne)).elim

theorem mem_iff_traced (dualEq : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g) :
    x ∈ U ↔ ∃ p u, Traced X f g x p u := by
  constructor
  · intro hx
    apply (tracePins U X ∅ f g dualEq (empty_indep X)).1 x
    exact Wing.mem_center_iff.mpr ⟨hx,fun _ h ↦ h.elim⟩
  rintro ⟨p,u,h⟩
  rw [← dual_dual U,dualEq]
  apply mem_dual.mpr
  rintro z ⟨⟨hz,hf⟩,hg⟩
  rw [h z hz,LinearMap.mem_ker.mp hf,LinearMap.mem_ker.mp hg,zero_dotProduct,zero_dotProduct,zero_add]

theorem exists_traced (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (p : Bits M) (u : Bits (Fin k)) :
    ∃ x, Traced X f g x p u := by
  obtain ⟨x,_,hx⟩ := (tracePins _ X ∅ f g (dual_dual _) (empty_indep X)).2 p u
  exact ⟨x,hx⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Independent spare prices and matching both sides of the seam -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Binary Block Function Module
open scoped Classical

theorem poleRank :
    open Finset Matrix Cap Saturation in
    open Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      ∀ H, Retains X (t ⁻¹' I) f g r₀ H →
        m ≤ finrank (ZMod 2) (H.map (marks E _)) := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ _ layout H retain
  let a : Fin m → Poles S F m := fun i ↦ .inr (.inr i)
  have inj : Injective (r₀ ∘ a) := by
    intro i j eq
    have same : a i = a j := by
      by_contra ne
      have atj := layout.root (a j)
      rw [← show r₀ (a i) = r₀ (a j) from eq] at atj
      exact Set.disjoint_left.mp (layout.full.2.1 ne) (layout.root (a i)) atj
    exact Sum.inr.inj (Sum.inr.inj same)
  let read : Bits (Poles S F m) →ₗ[ZMod 2] Bits (Fin m) :=
    { toFun := fun v ↦ v ∘ a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have top : (H.map (marks E _)).map read = ⊤ := by
    apply top_unique
    intro v _
    let p := extend (r₀ ∘ a) v 0
    obtain ⟨x,hx⟩ := exists_traced (center X (t ⁻¹' I)ᶜ) f g p 0
    obtain ⟨z,hz,_,eq⟩ := (retain x (scores r₀ p 0)).mpr ⟨p,0,hx,rfl⟩
    exact ⟨_,⟨z,hz,eq⟩,funext fun i ↦ inj.extend_apply v 0 i⟩
  have bound := Submodule.finrank_map_le read (H.map (marks E _))
  rw [top,finrank_top,finrank_pi,Fintype.card_fin] at bound
  exact bound

theorem makeSeam_of_external (ex : (
    open Finset Matrix Cap Saturation in
    open Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      0 < m → let J := t ⁻¹' I
      ∃ a c : Bits E → Poles S F m ⊕ M,
        (∀ x p u, Traced (center X J) f g x p u → Checks (center X J) a c x (scores r₀ p u) p) ∧
        ∀ (p : Bits M) (u : Bits (Fin k)) (v : Bits M), ∃ q : Bits M,
          scores r₀ q u = scores r₀ p u ∧
          (∀ x, Traced (center X Jᶜ) f g x p u → Traced (center X Jᶜ) f g x q u) ∧
          (∀ x, Traced (center X J) f g x q u ↔ Checks (center X J) a c x (scores r₀ p u) v))) :
    open Finset Matrix Cap Saturation in
    open Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      0 < m → ∀ U H, dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
      Retains X (t ⁻¹' I) f g r₀ H →
      ∃ a c : Bits E → Poles S F m ⊕ M, Seam U (t ⁻¹' I) (center X (t ⁻¹' I)) a c H := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis layout pos U H dualEq retain
  let J := t ⁻¹' I
  obtain ⟨a,c,check,adjust⟩ := ex X t f g R Y D I S F j₀ r₀ L₀ vis layout pos
  have split := vis.pieces.1
  refine ⟨a,c,?_,?_,?_⟩
  · intro z hz e he
    exact fun h ↦ he ((Wing.mem_center_iff.mp hz).2 _ h)
  · intro x
    rw [mem_iff_traced dualEq]
    constructor
    · rintro ⟨p,u,tr⟩
      obtain ⟨inside,outside⟩ := (split.traced_iff I).mp tr
      obtain ⟨z,hz,same,eq⟩ := (retain x (scores r₀ p u)).mpr ⟨p,u,inside,rfl⟩
      exact ⟨z,hz,p,same,eq.symm ▸ check _ _ _ outside⟩
    rintro ⟨z,hz,v,same,tests⟩
    obtain ⟨p,u,inside,eq⟩ := (retain x (marks E _ z)).mp ⟨z,hz,same,rfl⟩
    obtain ⟨q,_,keep,outside⟩ := adjust p u v
    rw [← eq] at tests
    exact ⟨q,u,(split.traced_iff I).mpr ⟨keep x inside,(outside x).mpr tests⟩⟩
  intro z hz v
  obtain ⟨p,u,_,eq⟩ := (retain (phys E _ z) (marks E _ z)).mp ⟨z,hz,Set.eqOn_refl _ _,rfl⟩
  obtain ⟨q,_,_,outside⟩ := adjust p u v
  obtain ⟨x,hx⟩ := exists_traced (center X J) f g q u
  let y := J.piecewise (phys E _ z) x
  have tr : Traced (center X J) f g y q u :=
    hx.congr_outside (fun _ he ↦ (Set.piecewise_eq_of_notMem _ _ _ he).symm)
  refine ⟨y,fun _ he ↦ (Set.piecewise_eq_of_mem _ _ _ he).symm,?_⟩
  rw [← eq]
  exact (outside y).mp tr

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Releasing one elementary word or a full three-contact section -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Placement

open Function Relations
open scoped Classical

variable {E M : Type} {k : ℕ} {X : Space E} {t : E → E} {i : E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {r : M} {x : Bits E}

theorem pin (elem : Pair.Elementary (privateSpace X t i) x) :
    ∃ J ⊆ t ⁻¹' {i}, ∃ e ∈ t ⁻¹' {i}, support x ⊆ insert e J ∧ x e = 1 ∧
      ∀ y ∈ privateSpace X t i, support y ⊆ J → y = 0 := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  have live : e ∈ support x := he
  have sub : support x ⊆ t ⁻¹' {i} := (Pair.mem_onSet.mp elem.1).2
  have one : x e = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ he
  refine ⟨support x \ {e},Set.sdiff_subset.trans sub,e,sub live,?_,one,?_⟩
  · intro j hj
    by_cases eq : j = e
    · exact .inl eq
    exact .inr ⟨hj,eq⟩
  intro y hy small
  by_contra nz
  have back := elem.2.2 _ hy nz (small.trans Set.sdiff_subset)
  exact (small (back live)).2 rfl

theorem empty (x : Bits E) (sub : support x ⊆ ∅) : x = 0 :=
  funext fun j ↦ by_contra fun nz ↦ sub (show j ∈ support x from nz)

variable [Fintype E] [Fintype M]

theorem links (vis : Visible X t f g R Y) (hr : r ∈ sees X t f R i) :
    ∃ J ⊆ t ⁻¹' {i}, ∃ slot : M → E,
      (∀ y ∈ privateSpace X t i, support y ⊆ J → y = 0) ∧
      ∀ v ∈ sees X t f R i, v ≠ r →
        slot v ∈ t ⁻¹' {i} ∧ ∃ x ∈ privateSpace X t i, support x ⊆ insert (slot v) J ∧
          x (slot v) = 1 ∧ f x = pair r v ∧ g x = 0 := by
  by_cases active : ∃ u ∈ sees X t f R i, u ≠ r
  case neg =>
    exact ⟨∅,Set.empty_subset _,fun _ ↦ i,fun x _ ↦ empty x,
      fun v hv ne ↦ (active ⟨v,hv,ne⟩).elim⟩
  obtain ⟨u,hu,ne⟩ := active
  obtain ⟨w,elem,eq,zero⟩ := allTraversals X t f g R Y vis i r hr u hu ne.symm
  by_cases many : 3 ≤ (sees X t f R i).ncard
  case neg =>
    have pairSub : ({r,u} : Set M) ⊆ sees X t f R i :=
      Set.insert_subset hr (Set.singleton_subset_iff.mpr hu)
    have same := Set.eq_of_subset_of_ncard_le pairSub (by rw [Set.ncard_pair ne.symm]; omega)
    obtain ⟨J,sub,e,he,small,one,ind⟩ := pin elem
    refine ⟨J,sub,fun _ ↦ e,ind,?_⟩
    intro v hv diff
    have id : v = u := (same.symm.subset hv).resolve_left diff
    subst v
    exact ⟨he,w,elem.1,small,one,eq,zero⟩
  let U := privateSpace X t i
  have same : sees X t f R i = contacts U f := by
    refine Set.inter_eq_self_of_subset_left ?_
    rintro v ⟨_,⟨y,hy,rfl⟩,nz⟩
    exact (vis.three i many y hy).1 nz
  have even : ∀ y ∈ U, ∑ v, f y v = 0 := fun y hy ↦ vis.even y hy.1
  have size := vis.small i
  rw [same] at size
  have comp := Spokes.component vis hr
  obtain ⟨rank,_,pairs⟩ := contactPairs X _ comp f even size
  have nz : f w ≠ 0 := by
    rw [eq]
    exact fun h ↦ (mem_pair.mpr (Or.inl ⟨rfl,ne.symm⟩)) (congrFun h r)
  obtain ⟨D,sub,sectioned⟩ := findSection X _ comp f rank w elem nz
  have gain : SectionGain U (t ⁻¹' {i}) D f g 0 :=
    ⟨sub,sectioned.equal,sectioned.faithful,sectioned.slot,
      fun x hx ↦ (vis.three i many x hx.1).2⟩
  have rule : LabelRule U f r := by
    refine ⟨fun _ ↦ hr.1,even,?_⟩
    intro v hv diff
    obtain ⟨x,hx,fx⟩ := pairs r hr.1 v hv diff.symm
    exact ⟨x,hx.1,fx⟩
  let _ : Nonempty E := ⟨i⟩
  obtain ⟨J,slot,ok⟩ := release U _ D f g r 0 rule gain
  refine ⟨J,ok.inside,slot,ok.indep,?_⟩
  intro v hv diff
  obtain ⟨inside,_,x,hx,small,one,value,off⟩ := ok.link v hv.1 diff
  exact ⟨inside,x,hx,small,one,value,off⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Placement

/-! # Placing a cell in the interior, on a spoke, or in the exterior -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

theorem placeCell :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      ∀ (r₁ : E → M), RootChoice (upper (sees X t f R) I j₀) r₁ →
      ∀ i, ∃ J slot aux, Placed X t f g R Y I S F j₀ r₀ r₁ i J slot aux := by
  intro E M _ _ k m X t f g R Y D I S F j r L vis layout roots root i
  by_cases inside : i ∈ I
  · refine ⟨∅,fun _ ↦ i,i,Set.empty_subset _,fun _ ↦ rfl,
      fun x _ ↦ Placement.empty x,?_,?_⟩
    · intro v hv
      simp [upper,inside] at hv
    intro h eq
    exact ((layout.selected h).1 (eq.symm ▸ inside)).elim
  by_cases selected : i ∈ Set.range j
  · obtain ⟨h,rfl⟩ := selected
    obtain ⟨_,spoke,mem⟩ := layout.selected h
    obtain ⟨x,elem,hubEq,single⟩ := (moveSpoke X t f g R Y vis _ _ spoke).2.2 _ mem
    obtain ⟨J,sub,e,he,small,one,ind⟩ := Placement.pin elem
    refine ⟨J,fun _ ↦ e,e,sub,fun hit ↦ (inside hit).elim,ind,?_,?_⟩
    · intro v hv
      simp [upper] at hv
    intro h' same
    obtain rfl := layout.separate same
    exact ⟨he,x,elem.1,small,one,hubEq,single⟩
  have eq : upper (sees X t f R) I j i = sees X t f R i :=
    ite_eq_right (fun h ↦ h.elim inside selected)
  have hr := root i
  rw [eq] at hr
  obtain ⟨J,sub,slot,ind,links⟩ := Placement.links vis (hr (layout.live i inside))
  refine ⟨J,slot,i,sub,fun hit ↦ (inside hit).elim,ind,?_,
    fun h same ↦ (selected ⟨h,same⟩).elim⟩
  rw [eq]
  exact links

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Contracting the centers of a full star model -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Signed

namespace PoleWires

open ArmPattern (base)

variable {M E V : Type} {T : E → Set M} {L : V → Set (M ⊕ E)}
    {r : V → M} {b : E → M}

theorem unique {G : Net (M ⊕ E)} (full : Full G L)
    {j k : V} {x : M ⊕ E} (hx : x ∈ L j) (hy : x ∈ L k) : j = k := by
  by_contra ne
  exact Set.disjoint_left.mp (full.2.1 ne) hx hy

theorem roots [Nonempty M] (full : Full (stars T) L)
    (root : ∀ j, Sum.inl (r j) ∈ L j) (i : E) :
    ∃ v, ((T i).Nonempty → v ∈ T i) ∧ ∀ j, Sum.inr i ∈ L j → Sum.inl v ∈ L j := by
  by_cases used : ∃ j, Sum.inr i ∈ L j
  · obtain ⟨j,hit⟩ := used
    obtain ⟨_,_,sub,path⟩ := full.2.2.1 j _ hit _ (root j)
    obtain ⟨v,hv,mem⟩ := Interior.contact path Sum.inr_ne_inl
    exact ⟨v,fun _ ↦ hv,fun _ h ↦ unique full hit h ▸ sub mem⟩
  have vac (v : M) : ∀ j, Sum.inr i ∈ L j → Sum.inl v ∈ L j :=
    fun j h ↦ (used ⟨j,h⟩).elim
  by_cases live : (T i).Nonempty
  · exact ⟨live.choose,fun _ ↦ live.choose_spec,vac _⟩
  exact ⟨Classical.arbitrary M,fun h ↦ (live h).elim,vac _⟩

def Internal (T : E → Set M) (b : E → M) (L : V → Set (M ⊕ E)) :=
  {z : Wire T b | ∃ j, Sum.inl z.source ∈ L j ∧ Sum.inl z.target ∈ L j}

theorem wire {x y : M ⊕ E} {a : ZMod 2} (adj : (stars T).adj x y a)
    (ne : base b x ≠ base b y) :
    ∃ z : Wire T b, (z.source = base b x ∧ z.target = base b y) ∨
      (z.target = base b x ∧ z.source = base b y) := by
  rcases x with v|i <;> rcases y with w|j
  · exact False.elim adj
  · exact ⟨⟨(j,v),adj.1,ne⟩,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(i,w),adj.1,ne.symm⟩,.inl ⟨rfl,rfl⟩⟩
  exact False.elim adj

theorem along (inside : ∀ j, ∀ x ∈ L j, Sum.inl (base b x) ∈ L j)
    {p : Bits M} (same : ∀ z ∈ Internal T b L, p z.source = p z.target)
    {j : V} {x y : M ⊕ E} {a : ZMod 2} {S : Set (M ⊕ E)}
    {d : ℕ} {c : Cost (M ⊕ E)}
    (path : Trip (stars T) c x y a S d) (sub : S ⊆ L j) : p (base b x) = p (base b y) := by
  induction path with
  | nil => rfl
  | @step x u y _ _ _ _ adj _ tail ih =>
    obtain ⟨hx,rest⟩ := Set.insert_subset_iff.mp sub
    refine Eq.trans ?_ (ih rest)
    by_cases eq : base b x = base b u
    · rw [eq]
    have ax := inside j x hx
    have au := inside j u (rest tail.left)
    obtain ⟨z,⟨l,r⟩|⟨l,r⟩⟩ := wire adj eq
    · have h := same z ⟨j,l.symm ▸ ax,r.symm ▸ au⟩
      rwa [l,r] at h
    have h := same z ⟨j,r.symm ▸ au,l.symm ▸ ax⟩
    rw [l,r] at h
    exact h.symm

theorem crossing (full : Full (stars T) L)
    (inside : ∀ j, ∀ x ∈ L j, Sum.inl (base b x) ∈ L j) (e : Arc V) :
    ∃ z : Wire T b, Between Wire.source Wire.target
      (Sum.inl ⁻¹' L e.val.1) (Sum.inl ⁻¹' L e.val.2) z := by
  obtain ⟨_,x,hx,y,hy,adj⟩ := full.2.2.2 _ _ e.property
  have ax := inside _ x hx
  have ay := inside _ y hy
  have ne : base b x ≠ base b y := by
    intro eq
    rw [eq] at ax
    exact e.property (unique full ax ay)
  obtain ⟨z,⟨l,r⟩|⟨l,r⟩⟩ := wire adj ne
  · exact ⟨z,.inl ⟨l.symm ▸ ax,r.symm ▸ ay⟩⟩
  exact ⟨z,.inr ⟨l.symm ▸ ax,r.symm ▸ ay⟩⟩

end PoleWires

open PoleWires in
/-- The private center of each used star is contracted to a neighbor.
Only the ordinary endpoints of wires are needed afterwards. -/
theorem modelWires :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {M E V : Type} [Nonempty M] (T : E → Set M)
      (L : V → Set (M ⊕ E)) (r : V → M),
      Full (stars T) L → (∀ j, Sum.inl (r j) ∈ L j) →
      ∃ b : E → M, RootChoice T b ∧
        ∃ (J : Set (Wire T b)) (c : Arc V → Wire T b),
          (∀ p : Bits M, (∀ z ∈ J, p z.source = p z.target) ↔
            ∀ j x, Sum.inl x ∈ L j → p x = p (r j)) ∧
          ∀ p : Bits M, (∀ z ∈ J, p z.source = p z.target) →
            ∀ e, p (c e).source + p (c e).target = p (r e.val.1) + p (r e.val.2) := by
  intro M E V _ T L r full root
  choose b spec using roots full root
  have inside : ∀ j, ∀ x ∈ L j, Sum.inl (ArmPattern.base b x) ∈ L j := by
    rintro j (v|i) mem
    · exact mem
    exact (spec i).2 j mem
  choose c cross using crossing full inside
  have constant (p : Bits M) (same : ∀ z ∈ Internal T b L, p z.source = p z.target)
      (j : V) (x : M) (hx : Sum.inl x ∈ L j) : p x = p (r j) := by
    obtain ⟨_,_,sub,path⟩ := full.2.2.1 j _ hx _ (root j)
    exact along inside same path sub
  refine ⟨b,fun i ↦ (spec i).1,Internal T b L,c,fun p ↦ ⟨constant p,?_⟩,?_⟩
  · rintro h z ⟨j,hx,hy⟩
    exact (h j _ hx).trans (h j _ hy).symm
  intro p same e
  have eq := constant p same
  rcases cross e with ⟨l,r⟩|⟨l,r⟩
  · exact congrArg₂ (· + ·) (eq _ _ l) (eq _ _ r)
  rw [add_comm]
  exact congrArg₂ (· + ·) (eq _ _ l) (eq _ _ r)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Joint rows of physical coordinates and terminal readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Physical

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

variable [Fintype M]

theorem scores_add (r₀ : Poles S F m → M) (p q : Bits M) (u v : Bits (Fin k)) :
    scores r₀ (p+q) (u+v) = scores r₀ p u + scores r₀ q v := by
  funext i
  rcases i with _ | (h | _) <;> try rfl
  change h.val.1 ⬝ᵥ ((fun y : Y ↦ p y.val) + (fun y : Y ↦ q y.val)) +
    h.val.2 ⬝ᵥ (u+v) = price h.val p u + price h.val q v
  rw [dotProduct_add,dotProduct_add,add_add_add_comm]
  rfl

theorem scores_zero (r₀ : Poles S F m → M) : scores r₀ 0 0 = 0 := by
  funext j
  rcases j with _ | (_ | _) <;> simp [scores,price,dotProduct]

variable [Fintype E]

def rows (U X : Space E) (P : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (r₀ : Poles S F m → M) :
    Relations.Rel E (Poles S F m) where
  carrier := {w | phys E _ w ∈ center U P ∧
    ∃ p u, Traced X f g (phys E _ w) p u ∧ scores r₀ p u = marks E _ w}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,map_zero]
    exact ⟨Submodule.zero_mem _,0,0,fun _ _ ↦ by simp,scores_zero r₀⟩
  add_mem' := by
    rintro x y ⟨hx,p,u,tr,eq⟩ ⟨hy,q,v,tr',eq'⟩
    refine ⟨by rw [map_add]; exact Submodule.add_mem _ hx hy,p+q,u+v,?_,?_⟩
    · intro w hw
      rw [map_add,dotProduct_add,tr w hw,tr' w hw,dotProduct_add,dotProduct_add,
        add_add_add_comm]
    rw [map_add,scores_add,eq,eq']
  smul_mem' := by
    rintro a x ⟨hx,p,u,tr,eq⟩
    rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · simp only [zero_smul,Set.mem_ofPred_eq,map_zero]
      exact ⟨Submodule.zero_mem _,0,0,fun _ _ ↦ by simp,scores_zero r₀⟩
    rw [one_smul]
    exact ⟨hx,p,u,tr,eq⟩

theorem columns (dualEq : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (P : Set E) (r₀ : Poles S F m → M) :
    (rows U X P f g r₀).map (phys E _) = center U P := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact hw.1
  intro x hx
  obtain ⟨p,u,tr⟩ := (mem_iff_traced dualEq).mp hx.1
  exact ⟨Sum.elim x (scores r₀ p u),⟨hx,p,u,tr,rfl⟩,rfl⟩

theorem constant (U : Space E) (P : Set E) (vis : Visible X t f g R Y)
    (lay : Layout X t f g R Y D I S F j₀ r₀ L₀) :
    Sum.elim (0 : Bits E) (1 : Bits (Poles S F m)) ∈ rows U X P f g r₀ := by
  refine ⟨Submodule.zero_mem _,1,0,?_,?_⟩
  · change Traced X f g 0 1 0
    intro w hw
    simpa [dotProduct] using (vis.even w hw).symm
  change scores r₀ 1 0 = 1
  funext j
  rcases j with _ | (h | _) <;> try rfl
  have odd := (moveSpoke X t f g R Y vis (j₀ h) h.val (lay.selected h).2.1).2.1
  simpa [scores,price,dotProduct] using odd

end GroupOptimization.DeltaModularIP.Shared.Clique.Physical

end

/-! # Pinned internal wires and selected spokes enforce the terminal readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Physical

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

variable [Fintype E] [Fintype M]

/-- Wire pins make all ordinary vertices of a branch agree. Each spoke
pin then identifies one of the branches with its hub reading. -/
theorem realize (vis : Visible X t f g R Y)
    (lay : Layout X t f g R Y D I S F j₀ r₀ L₀)
    (large : 5 ≤ m) (dualEq : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (wires : (
    ∀ {M E V : Type} [Nonempty M] (T : E → Set M)
      (L : V → Set (M ⊕ E)) (r : V → M),
      Full (stars T) L → (∀ j, Sum.inl (r j) ∈ L j) →
      ∃ b : E → M, RootChoice T b ∧
        ∃ (J : Set (Wire T b)) (c : Arc V → Wire T b),
          (∀ p : Bits M, (∀ z ∈ J, p z.source = p z.target) ↔
            ∀ j x, Sum.inl x ∈ L j → p x = p (r j)) ∧
          ∀ p : Bits M, (∀ z ∈ J, p z.source = p z.target) →
            ∀ e, p (c e).source + p (c e).target = p (r e.val.1) + p (r e.val.2))) (choose : (
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      5 ≤ m → ∀ p u, ∃ p' : Bits M,
        Set.EqOn p p' Y ∧ Set.EqOn p p' (D ∩ R) ∧
        scores r₀ p' u = scores r₀ p u ∧
        ∀ j x, Sum.inl x ∈ L₀ j → p' x = scores r₀ p u j)) (release : (
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      ∀ (r₁ : E → M), RootChoice (upper (sees X t f R) I j₀) r₁ →
      ∃ (J : Set E) (q : Wire (upper (sees X t f R) I j₀) r₁ → E) (a : F → E),
        Disjoint (J ∪ Set.range q ∪ Set.range a) (t ⁻¹' I) ∧
        (∀ x ∈ X, support x ⊆ J → x = 0) ∧
        ∀ x p u, Traced X f g x p u → (∀ e ∈ J, x e = 0) →
          (∀ z, x (q z) = p z.source + p z.target) ∧
          ∀ h, x (a h) = p (r₀ (.inr (.inl h))) + price h.val p u)) :
    ∃ (P : Set E) (c : Arc (Poles S F m) → E),
      Potentials (center U P) (rows U X P f g r₀) c ∧
        Retains X (t ⁻¹' I) f g r₀ (rows U X P f g r₀) := by
  have : Nonempty M := ⟨r₀ (.inr (.inr ⟨0,by omega⟩))⟩
  obtain ⟨r₁,root,W,c,internal,crossing⟩ := wires _ _ _ lay.full lay.root
  obtain ⟨J,q,a,dis,ind,columnsEq⟩ := release X t f g R Y D I S F j₀ r₀ L₀ vis lay r₁ root
  let P := J ∪ q '' W ∪ Set.range a
  have left : J ⊆ P := fun _ h ↦ .inl (.inl h)
  have out : Disjoint P (t ⁻¹' I) := dis.mono_left
    (Set.union_subset_union (Set.union_subset_union (Set.Subset.refl _) (Set.image_subset_range _ _))
      (Set.Subset.refl _))
  refine ⟨P,q ∘ c,⟨columns dualEq P r₀,constant U P vis lay,?_⟩,?_⟩
  · rintro w ⟨hw,p,u,tr,eq⟩ e
    have zero := (Wing.mem_center_iff.mp hw).2
    obtain ⟨links,spokes⟩ := columnsEq _ p u tr (fun i hi ↦ zero i (left hi))
    have same : ∀ z ∈ W, p z.source = p z.target := by
      intro z hz
      have val := (links z).symm.trans (zero _ (.inl (.inr ⟨z,hz,rfl⟩)))
      exact add_right_cancel (val.trans (CharTwo.add_self_eq_zero _).symm)
    have read (i) : p (r₀ i) = w (.inr i) := by
      apply Eq.trans _ (congrFun eq i)
      rcases i with _ | (h | _) <;> try rfl
      have val := (spokes h).symm.trans (zero _ (.inr ⟨h,rfl⟩))
      exact add_right_cancel (val.trans (CharTwo.add_self_eq_zero _).symm)
    exact (links (c e)).trans ((crossing p same e).trans (congrArg₂ (· + ·) (read _) (read _)))
  intro x z
  constructor
  · rintro ⟨w,⟨_,p,u,tr,eq⟩,agree,rfl⟩
    exact ⟨p,u,((vis.pieces.1.traced_iff I).mp tr).1.congr agree,eq⟩
  rintro ⟨p,u,tr,rfl⟩
  obtain ⟨p',hy,hd,keep,branch⟩ := choose X t f g R Y D I S F j₀ r₀ L₀ vis lay large p u
  obtain ⟨y,mem,ty⟩ := (tracePins U X J f g dualEq ind).2 p' u
  have zero := (Wing.mem_center_iff.mp mem).2
  obtain ⟨links,spokes⟩ := columnsEq _ _ _ ty zero
  have same := (internal p').mpr fun j v hv ↦
    (branch j v hv).trans (branch j _ (lay.root j)).symm
  have vanish : ∀ i ∈ P, y i = 0 := by
    rintro i ((hi|⟨z,hz,rfl⟩)|⟨h,rfl⟩)
    · exact zero i hi
    · rw [links,same z hz,CharTwo.add_self_eq_zero]
    rw [spokes,branch _ _ (lay.root _),← keep]
    exact CharTwo.add_self_eq_zero (price h.val p' u)
  let w := (t ⁻¹' I).piecewise x y
  have tw : Traced X f g w p' u := vis.pieces.1.splice I (vis.transfer lay.inside hy hd tr)
    ((vis.pieces.1.traced_iff I).mp ty).2
  have hw : w ∈ center U P := by
    refine Wing.mem_center_iff.mpr ⟨(mem_iff_traced dualEq).mpr ⟨p',u,tw⟩,?_⟩
    intro e he
    exact (Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.mp out he)).trans (vanish e he)
  exact ⟨Sum.elim w (scores r₀ p u),⟨hw,p',u,tw,keep⟩,fun _ h ↦
    Set.piecewise_eq_of_mem _ _ _ h,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Physical

end

/-! # Incidence graphs on the outside of a cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Placing

open Signed Routing
open scoped Classical

variable {M E J K : Type} {T : E → Set M} {A B : Set (M ⊕ E)} {R : Set M}
    {q : K → E} {L : J → Set (M ⊕ E)}

def interior (T : E → Set M) (A : Set (M ⊕ E)) :=
  {i | Sum.inr i ∈ A ∨ ¬ (T i).Nonempty}

theorem adjacent (T : E → Set M) (i : E) :
    near (stars T) (.inr i) ⊆ Sum.inl '' T i := by
  rintro (v|j) ⟨_,adj⟩
  · exact ⟨v,adj.1,rfl⟩
  exact False.elim adj

theorem regular [Fintype M] [Fintype E] (small : ∀ i, (T i).ncard ≤ 3)
    (sub : ∀ i, T i ⊆ R) : Ordinary (stars T) (Sum.inl '' R) := by
  rintro (u|i) out
  · have empty : near (stars T) (.inl u) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro (v|j) ⟨_,adj⟩
      · exact False.elim adj
      exact out ⟨u,sub j adj.1,rfl⟩
    simp [empty]
  exact ⟨(Set.ncard_le_ncard (adjacent T i)).trans (le_trans Set.ncard_image_le (small i)),
    (adjacent T i).trans (Set.image_mono (sub i))⟩

theorem inside (cut : Cut (stars T) A B) (sep : A ∩ B ⊆ Sum.inl '' R) :
    ∀ i ∈ interior T A, T i ⊆ Sum.inl ⁻¹' A := by
  rintro i (here|empty) u hu
  · have off : Sum.inr i ∉ B := by
      intro hit
      obtain ⟨_,_,bad⟩ := sep ⟨here,hit⟩
      contradiction
    exact cut.edge (b := 0) (x := Sum.inr i) (y := Sum.inl u) ⟨hu,trivial⟩ here off
  exact (empty ⟨u,hu⟩).elim

theorem border (cut : Cut (stars T) A B) (i : E) (out : i ∉ interior T A)
    (v : M) (hv : v ∈ T i) (mem : Sum.inl v ∈ A) : Sum.inl v ∈ A ∩ B := by
  refine ⟨mem,?_⟩
  by_contra off
  exact out (.inl (cut.edge (b := 0) (x := Sum.inl v) (y := Sum.inr i) ⟨hv,trivial⟩ mem off))

theorem transfer (cut : Cut (stars T) A B) (sep : A ∩ B ⊆ Sum.inl '' R)
    (full : Full (outside (stars T) A) L)
    (avoid : ∀ i, Disjoint (L i) (Set.range fun k ↦ Sum.inr (q k))) :
    Full (stars (upper T (interior T A) q)) L := by
  have arm (i v u) (mem : Sum.inr i ∈ L u) (hit : v ∈ T i)
      (out : ¬ (Sum.inr i ∈ A ∧ Sum.inl v ∈ A)) :
      v ∈ upper T (interior T A) q i := by
    have off : i ∉ interior T A ∪ Set.range q := by
      rintro (h|⟨k,rfl⟩)
      · exact out ⟨h.resolve_right (fun n ↦ n ⟨v,hit⟩),inside cut sep i h hit⟩
      exact Set.disjoint_left.mp (avoid u) mem ⟨k,rfl⟩
    rwa [upper,ite_eq_right off]
  have edge : ∀ i j, ∀ x ∈ L i, ∀ y ∈ L j, ∀ a, (outside (stars T) A).adj x y a →
      (stars (upper T (interior T A) q)).adj x y a := by
    rintro i j (u|s) hx (v|t) hy a ⟨adj,out⟩
    · exact False.elim adj
    · exact ⟨arm t u j hy adj.1 (fun h ↦ out h.symm),trivial⟩
    · exact ⟨arm s v i hx adj.1 out,trivial⟩
    exact False.elim adj
  refine ⟨full.1,full.2.1,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨b,S,sub,path⟩ := full.2.2.1 i x hx y hy
    exact ⟨b,S,sub,path.transfer (fun u hu v hv ↦ edge i i u (sub hu) v (sub hv))⟩
  intro i j ne
  obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
  exact ⟨a,x,hx,y,hy,edge i j x hx y hy a adj⟩

theorem incident (full : Full (stars (upper T (interior T A) q)) L)
    (i j : J) (ne : i ≠ j) (v : M) (mem : Sum.inl v ∈ L i) :
    ∃ c ∉ interior T A, v ∈ T c := by
  obtain ⟨a,x,hx,y,_,adj⟩ := full.2.2.2 i j ne
  have hit : ∃ z b, (stars (upper T (interior T A) q)).adj (.inl v) z b := by
    obtain ⟨_,_,_,path⟩ := full.2.2.1 i _ mem x hx
    unfold Signed.Path at path
    generalize (0 : ℕ) = d at path
    cases path with
    | nil => exact ⟨y,a,adj⟩
    | step edge => exact ⟨_,_,edge⟩
  obtain ⟨u|c,_,edge⟩ := hit
  · exact False.elim edge
  have hv : v ∈ upper T (interior T A) q c := edge.1
  unfold upper at hv
  split at hv
  · contradiction
  next h => exact ⟨c,fun hi ↦ h (.inl hi),hv⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Placing

/-! # Choosing ordinary roots for the three kinds of reserved branches -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Placing

open Signed Routing Function
open scoped Classical

variable {M E K : Type} [Fintype E] [Fintype M] {T : E → Set M} {A B : Set (M ⊕ E)}
    {R : Set M} {q : K → E} {m : ℕ}

theorem roots (many : 5 ≤ m) (cut : Cut (stars T) A B) (sep : A ∩ B ⊆ Sum.inl '' R)
    (small : ∀ i, (T i).ncard ≤ 3) (sub : ∀ i, T i ⊆ R)
    (res : Reserved (outside (stars T) A) (A ∩ B) (fun k ↦ Sum.inr (q k)) m) :
    ∃ (r : (↥(A ∩ B) ⊕ K ⊕ Fin m) → M) (L : (↥(A ∩ B) ⊕ K ⊕ Fin m) → Set (M ⊕ E)),
      Full (stars (upper T (interior T A) q)) L ∧
      (∀ i, Sum.inl (r i) ∈ L i) ∧ (∀ i, r i ∈ R) ∧
      (∀ s : ↥(A ∩ B), s.val = Sum.inl (r (.inl s))) ∧
      (∀ k, r (.inr (.inl k)) ∈ T (q k)) ∧
      ∀ i : Fin m, Sum.inl (r (.inr (.inr i))) ∉ A := by
  obtain ⟨L,full,avoid,boundary,neighbor⟩ := res
  have fit := transfer cut sep full avoid
  choose a amem aval using fun s : ↥(A ∩ B) ↦ sep s.property
  have marked (k : K) : ∃ v ∈ T (q k), Sum.inl v ∈ L (.inr (.inl k)) := by
    obtain ⟨v|c,hv,_,edge,_⟩ := neighbor k
    · exact ⟨v,edge.1,hv⟩
    exact False.elim edge
  choose b bmem bval using marked
  let spare : Fin m → ↥(A ∩ B) ⊕ K ⊕ Fin m := fun i ↦ .inr (.inr i)
  have inj : Injective spare := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
  have main : Full (stars (upper T (interior T A) q)) (L ∘ spare) :=
    ⟨fun i ↦ fit.1 _,fun _ _ ne ↦ fit.2.1 (inj.ne ne),fun i ↦ fit.2.2.1 _,
      fun _ _ ne ↦ fit.2.2.2 _ _ (inj.ne ne)⟩
  have low (c : E) : (upper T (interior T A) q c).ncard ≤ 3 := by
    unfold upper
    split
    · simp
    exact small c
  choose u umem using touchesOrdinary _ _ low many main
  have live (i : Fin m) : ∃ c ∉ interior T A, u i ∈ T c := by
    let j : Fin m := ⟨0,by omega⟩
    let l : Fin m := ⟨1,by omega⟩
    by_cases h : i = j
    · exact incident main i l (by rw [h]; simp [j,l]) _ (umem i)
    exact incident main i j h _ (umem i)
  refine ⟨Sum.elim a (Sum.elim b u),L,fit,?_,?_,fun s ↦ (aval s).symm,bmem,?_⟩
  · rintro (s|k|i)
    · exact (aval s).symm ▸ boundary s
    · exact bval k
    exact umem i
  · rintro (s|k|i)
    · exact amem s
    · exact sub _ (bmem k)
    obtain ⟨c,_,hc⟩ := live i
    exact sub c hc
  intro i hit
  obtain ⟨c,off,hc⟩ := live i
  let s : ↥(A ∩ B) := ⟨Sum.inl (u i),border cut c off _ hc hit⟩
  exact Set.disjoint_left.mp (fit.2.1 (show Sum.inl s ≠ spare i from Sum.inl_ne_inr))
    (boundary s) (umem i)

end GroupOptimization.DeltaModularIP.Shared.Clique.Placing

/-! # Routing the ordinary boundary and selected spoke types -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Signed Routing Relations Placing Function
open scoped Classical

theorem arrange :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ d m : ℕ, 5 ≤ m → ∃ N : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {k n : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (L : Fin n → Set (M ⊕ E)),
      Fintype.card (Hub Y k) ≤ d → N ≤ n → Visible X t f g R Y →
      Full (stars (sees X t f R)) L →
      ∃ (D : Set M) (I : Set E) (S : Set (M ⊕ E)) (F : Set (Hub Y k))
        (j₀ : F → E) (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
        {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}.ncard ≤ Routing.markerBound d ∧
        Layout X t f g R Y D I S F j₀ r₀ L₀ := by
  intro d m many
  obtain ⟨N,route⟩ := markRouting d m
  refine ⟨N,?_⟩
  intro E M _ _ k n X t f g R Y L size big vis full
  let T := sees X t f R
  let tag (h : Hub Y k) (v : M ⊕ E) := ∃ i, v = Sum.inr i ∧ Spoke X t f g R Y i h
  have sub (i : E) : T i ⊆ R := Set.inter_subset_right
  have markers : Markers (stars T) (Sum.inl '' R) tag := by
    rintro h _ ⟨i,rfl,spoke⟩
    have small := (moveSpoke X t f g R Y vis i h spoke).1
    exact ⟨by simp,(Set.ncard_le_ncard (adjacent T i)).trans (le_trans Set.ncard_image_le small)⟩
  obtain ⟨A,B,F,q,cut,sep,_,hits,all,chosen,inj,res⟩ :=
    route _ L _ tag size (by simpa using big) full (regular vis.small sub) markers
  choose j eq spoke using fun h : F ↦ (chosen h).1
  have equal : q = fun h ↦ Sum.inr (j h) := funext eq
  rw [equal] at res
  obtain ⟨r,L₀,model,root,ordinary,boundary,contact,spare⟩ :=
    roots many cut sep vis.small sub res
  let D := Sum.inl ⁻¹' A
  refine ⟨D,interior T A,A ∩ B,F,j,r,L₀,?_,inside cut sep,?_,border cut,boundary,?_,?_,?_,
    model,root,ordinary,spare⟩
  · refine le_trans (Set.ncard_le_ncard ?_) hits
    rintro i ⟨x,⟨_,hx⟩,inL⟩
    exact Set.not_disjoint_iff.mpr ⟨_,inL,hx⟩
  · intro i out
    exact not_not.mp (fun empty ↦ out (.inr empty))
  · intro i out h sp
    exact all h (.inr i) ⟨i,rfl,sp⟩ (fun hit ↦ out (.inl hit))
  · intro h
    refine ⟨?_,spoke h,contact h⟩
    rintro (inside|empty)
    · exact (chosen h).2 ((eq h).symm ▸ inside)
    exact empty ⟨_,contact h⟩
  intro a b same
  exact inj (by rw [eq,eq,same])

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Combining independent pins and reading a single spoke -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Placement

open Relations Block Matrix Function
open scoped Classical

variable {E M : Type} {X : Space E} {t : E → E} {J : E → Set E}

theorem together (split : Independent X t)
    (indep : ∀ i, ∀ x ∈ privateSpace X t i, support x ⊆ J i → x = 0)
    (x : Bits E) (hx : x ∈ X) (sub : support x ⊆ {e | e ∈ J (t e)}) : x = 0 := by
  funext e
  let S := t ⁻¹' {t e}
  have mem : S.indicator x ∈ privateSpace X t (t e) :=
    Wing.mem_center_iff.mpr ⟨split {t e} x hx,fun _ hi ↦ Set.indicator_of_notMem hi x⟩
  have small : support (S.indicator x) ⊆ J (t e) := by
    intro v hv
    have inside : v ∈ S := Set.support_indicator_subset hv
    have nz : x v ≠ 0 := fun zero ↦ hv ((Set.indicator_of_mem inside x).trans zero)
    have eq : t v = t e := inside
    exact eq ▸ (show v ∈ J (t v) from sub nz)
  have zero := indep _ _ mem small
  exact (Set.indicator_of_mem (show e ∈ S from rfl) x).symm.trans (congrFun zero e)

theorem evaluate [Fintype E] {x w : Bits E} {D : Set E} {e : E}
    (zero : ∀ j ∈ D, x j = 0) (sub : support w ⊆ insert e D) (one : w e = 1) :
    x e = w ⬝ᵥ x := by
  symm
  rw [dotProduct,Finset.sum_eq_single_of_mem e (Finset.mem_univ _),one,one_mul]
  intro j _ ne
  by_cases off : w j = 0
  · rw [off,zero_mul]
  rw [zero j ((sub off).resolve_left ne),mul_zero]

variable [Fintype M] {k : ℕ} {R Y : Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {w : Bits E} {v : M}

theorem spoke_price (vis : Visible X t f g R Y) (hw : w ∈ X) (one : Single R v (f w))
    (p : Bits M) (u : Bits (Fin k)) :
    f w ⬝ᵥ p + g w ⬝ᵥ u = p v + price (hub Y f g w) p u := by
  have sum : (fun y : Y ↦ f w y.val) ⬝ᵥ (fun y ↦ p y.val) =
      Y.indicator (f w) ⬝ᵥ p := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro j out
      rw [Set.indicator_of_notMem (show j ∉ Y from fun hj ↦ out ⟨⟨j,hj⟩,rfl⟩),zero_mul]
    intro j
    rw [Set.indicator_of_mem j.property]
  have parts : f w = Pi.single v 1 + Y.indicator (f w) := by
    rw [← one.2]
    funext j
    by_cases hj : j ∈ R
    · simp [hj,Set.disjoint_left.mp vis.apart hj]
    by_cases hy : j ∈ Y
    · simp [hj,hy]
    have off : f w j = 0 := by_contra fun nz ↦ hy ((vis.live _ hw nz).resolve_left hj)
    simp [hj,hy,off]
  unfold price hub
  rw [← add_assoc,sum]
  conv_lhs => lhs; rw [parts,add_dotProduct,single_dotProduct,one_mul]

end GroupOptimization.DeltaModularIP.Shared.Clique.Placement

/-! # Releasing the exterior wires and spoke labels simultaneously -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Matrix Function
open scoped Classical

theorem releasePoles :
    open Finset Module Binary Cap Saturation in
    open Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      ∀ (r₁ : E → M), RootChoice (upper (sees X t f R) I j₀) r₁ →
      ∃ (J : Set E) (q : Wire (upper (sees X t f R) I j₀) r₁ → E) (a : F → E),
        Disjoint (J ∪ Set.range q ∪ Set.range a) (t ⁻¹' I) ∧
        (∀ x ∈ X, support x ⊆ J → x = 0) ∧
        ∀ x p u, Traced X f g x p u → (∀ e ∈ J, x e = 0) →
          (∀ z, x (q z) = p z.source + p z.target) ∧
          ∀ h, x (a h) = p (r₀ (.inr (.inl h))) + price h.val p u := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis layout r₁ roots
  choose J slot aux placed using
    placeCell X t f g R Y D I S F j₀ r₀ L₀ vis layout r₁ roots
  let P := {e | e ∈ J (t e)}
  let T := upper (sees X t f R) I j₀
  let q (z : Wire T r₁) := slot z.val.1 z.target
  let a (h : F) := aux (j₀ h)
  have sub (i) : J i ⊆ P := by
    intro e he
    change e ∈ J (t e)
    rwa [show t e = i from (placed i).inside he]
  refine ⟨P,q,a,Set.disjoint_left.mpr ?_,Placement.together vis.pieces.1
    (fun i ↦ (placed i).indep),?_⟩
  · rintro e ((he|⟨z,rfl⟩)|⟨h,rfl⟩) (hi : t _ ∈ I)
    · change e ∈ J (t e) at he
      rw [(placed (t e)).clear hi] at he
      exact he
    · have eq : t (q z) = z.val.1 :=
        ((placed z.val.1).link z.target z.property.1 z.property.2).1
      rw [eq] at hi
      have mem := z.property.1
      simp [upper,hi] at mem
    · have eq : t (a h) = j₀ h := ((placed (j₀ h)).spoke h rfl).1
      exact (layout.selected h).1 (eq ▸ hi)
  intro x p u tr zero
  have off (i) : ∀ e ∈ J i, x e = 0 := fun e he ↦ zero _ (sub i he)
  constructor
  · intro z
    obtain ⟨_,w,hw,small,one,fw,gw⟩ := (placed z.val.1).link z.target z.property.1 z.property.2
    exact (Placement.evaluate (off _) small one).trans ((tr w hw.1).trans
      (by rw [fw,gw,zero_dotProduct,add_zero,ScalarChoices.pair_dot]; rfl))
  intro h
  obtain ⟨_,w,hw,small,one,hubEq,single⟩ := (placed (j₀ h)).spoke h rfl
  exact (Placement.evaluate (off _) small one).trans ((tr w hw.1).trans
    (by rw [Placement.spoke_price vis hw.1 single,hubEq]))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Preserving the protected readings while setting the branch prices -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Signed
open scoped Classical

namespace PoleWires

variable {E M : Type} {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {q : F → E} {r : Poles S F m → M} {L : Poles S F m → Set (M ⊕ E)}

theorem ordinary (h : Layout X t f g R Y D I S F q r L) (hm : 5 ≤ m)
    {j : Poles S F m} {x : M} (hx : Sum.inl x ∈ L j) :
    x ∈ R ∧ (x ∈ D → ∃ s : S, j = .inl s ∧ x = r (.inl s)) := by
  have other : ∃ i : Poles S F m, j ≠ i := by
    let i : Poles S F m := .inr (.inr ⟨0,by omega⟩)
    let l : Poles S F m := .inr (.inr ⟨1,by omega⟩)
    have ne : i ≠ l := by simp [i,l]
    by_cases eq : j = i
    · exact ⟨l,eq.symm ▸ ne⟩
    exact ⟨i,eq⟩
  obtain ⟨i,ne⟩ := other
  have int : I = Placing.interior (sees X t f R) (Sum.inr '' I) := by
    ext c
    refine ⟨fun hc ↦ .inl ⟨c,hc,rfl⟩,?_⟩
    rintro (⟨d,hd,eq⟩|empty)
    · exact Sum.inr.inj eq ▸ hd
    by_contra out
    exact empty (h.live c out)
  have full := h.full
  rw [int] at full
  have hit := Placing.incident full j i ne x hx
  rw [← int] at hit
  obtain ⟨c,hc,mem⟩ := hit
  refine ⟨mem.2,fun hd ↦ ?_⟩
  let s : S := ⟨Sum.inl x,h.border c hc x mem hd⟩
  have eq : x = r (.inl s) := Sum.inl.inj (h.boundary s)
  refine ⟨s,unique h.full hx ?_,eq⟩
  rw [eq]
  exact h.root _

end PoleWires

theorem setPrices :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      5 ≤ m → ∀ p u, ∃ p' : Bits M,
        Set.EqOn p p' Y ∧ Set.EqOn p p' (D ∩ R) ∧
        scores r₀ p' u = scores r₀ p u ∧
        ∀ j x, Sum.inl x ∈ L₀ j → p' x = scores r₀ p u j := by
  intro E M _ _ k m X t f g R Y D I S F q r L vis h hm p u
  let p' : Bits M := fun x ↦ if hx : ∃ j, Sum.inl x ∈ L j then
    scores r p u hx.choose else p x
  have branch (j) (x) (hx : Sum.inl x ∈ L j) : p' x = scores r p u j := by
    have used : ∃ j, Sum.inl x ∈ L j := ⟨j,hx⟩
    unfold p'
    rw [dite_eq_left used,PoleWires.unique h.full used.choose_spec hx]
  have keep : Set.EqOn p p' Y := by
    intro x hy
    have unused : ¬ ∃ j, Sum.inl x ∈ L j := by
      rintro ⟨j,hx⟩
      exact Set.disjoint_left.mp vis.apart (PoleWires.ordinary h hm hx).1 hy
    unfold p'
    rw [dite_eq_right unused]
  refine ⟨p',keep,?_,?_,branch⟩
  · intro x hx
    by_cases used : ∃ j, Sum.inl x ∈ L j
    · obtain ⟨j,hj⟩ := used
      obtain ⟨s,rfl,eq⟩ := (PoleWires.ordinary h hm hj).2 hx.1
      rw [branch _ _ hj,eq]
      rfl
    unfold p'
    rw [dite_eq_right used]
  funext j
  rcases j with s|h'|i
  · exact branch _ _ (h.root (.inl s))
  · have eq : (fun y : Y ↦ p' y.val) = (fun y : Y ↦ p y.val) :=
      funext fun y ↦ (keep y.property).symm
    change price h'.val p' u = price h'.val p u
    unfold price
    rw [eq]
  exact branch _ _ (h.root (.inr (.inr i)))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Physical realization of the terminal clique and the exterior equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem physicalPoles :
    open Relations Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      5 ≤ m → ∀ U, dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
      ∃ (P : Set E) (H : Relations.Rel E (Poles S F m)) (q : Arc (Poles S F m) → E),
        Potentials (center U P) H q ∧ Retains X (t ⁻¹' I) f g r₀ H := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis lay large U dualEq
  obtain ⟨P,q,h⟩ := Physical.realize vis lay large dualEq modelWires setPrices releasePoles
  exact ⟨P,_,q,h⟩

theorem makeSeam :
    open Relations Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      0 < m → ∀ U H, dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
      Retains X (t ⁻¹' I) f g r₀ H →
      ∃ a c : Bits E → Poles S F m ⊕ M, Seam U (t ⁻¹' I) (center X (t ⁻¹' I)) a c H := makeSeam_of_external externalRead

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Choosing a common balanced region by deleting ordinary vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Signed

namespace RegionSelection

variable {M C : Type} {T : C → Set M} {R Y : Set M} {S : Set (M ⊕ C)}
  {x y : M ⊕ C} {w : Cost (M ⊕ C)} {a : ZMod 2} {d : ℕ}

theorem keep (sub : ∀ i, T i ⊆ R) (adj : (stars T).adj x y a)
    (hy : y ∈ retained (Y ∩ R)) : y ∈ retained Y := by
  rintro ⟨v,hv,rfl⟩
  cases x with
  | inl => exact False.elim adj
  | inr i => exact hy ⟨v,⟨hv,sub i adj.1⟩,rfl⟩

/-- Returning isolated ordinary vertices cannot extend a path from the region. -/
theorem restore (sub : ∀ i, T i ⊆ R) (path : Trip (stars T) w x y a S d)
    (start : x ∈ retained Y) (safe : S ⊆ retained (Y ∩ R)) : S ⊆ retained Y := by
  induction path with
  | nil => exact Set.singleton_subset_iff.mpr start
  | step edge _ tail ih =>
    have rest := (Set.insert_subset_iff.mp safe).2
    exact Set.insert_subset start (ih (keep sub edge (rest tail.left)) rest)

end RegionSelection

theorem chooseRegion :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ k t s : ℕ, 1 ≤ k → ∃ n : ℕ, 5 ≤ n ∧
      ∀ {M C : Type} [Fintype M] [Fintype C] (T : C → Set M) (R : Set M)
        (H : Fin k → Net (M ⊕ C)) (L : Fin n → Set (M ⊕ C)),
      (∀ i, (T i).ncard ≤ 3) → (∀ i, T i ⊆ R) → (∀ β, Parallel (stars T) (H β)) →
      Full (stars T) L → (∀ β, ¬ Extra (H β) t) →
      ∃ (Y : Set M) (B : Set (M ⊕ C)) (a : Fin s ↪o Fin n),
        Y ⊆ R ∧ Y.ncard ≤ 3*(k*(8*t)) ∧ B ⊆ retained Y ∧ Closed (stars T) (retained Y) B ∧
        (∀ β, ∃ p, Balanced (H β) B p) ∧ (∀ i, L (a i) ⊆ retained Y) ∧
        Full (stars T) (fun i ↦ L (a i) ∩ B) := by
  intro k t s pos
  obtain ⟨n,select⟩ := shared k t (s + 3*(k*(8*t))) pos
  refine ⟨n+5,by omega,?_⟩
  intro M C _ _ T R H L small sub parallel full no
  let e := Fin.castLEEmb (Nat.le_add_right n 5)
  have part : Full (stars T) (L ∘ e) :=
    ⟨fun i ↦ full.1 _,fun _ _ ne ↦ full.2.1 (e.injective.ne ne),fun i ↦ full.2.2.1 _,
      fun _ _ ne ↦ full.2.2.2 _ _ (e.injective.ne ne)⟩
  obtain ⟨X,cost,B,inside,closed,balanced,many⟩ := select _ H _ parallel part no
  obtain ⟨Y,size,trim⟩ := dropCenters T X B small inside closed
  have bound := size.trans (Nat.mul_le_mul_left 3 cost)
  have removed : (retained (C := C) Y)ᶜ.ncard ≤ 3*(k*(8*t)) := by
    rw [retained,compl_compl]
    exact le_trans Set.ncard_image_le bound
  have enough : s + (retained (C := C) Y)ᶜ.ncard ≤ {i | (L i ∩ B).Nonempty}.ncard :=
    (Nat.add_le_add_left removed _).trans (many.trans
      (Set.ncard_le_ncard_of_injOn e (fun _ h ↦ h) e.injective.injOn))
  obtain ⟨a,safe,model⟩ := keepBranches _ L _ B full trim enough
  have larger : retained (C := C) Y ⊆ retained (Y ∩ R) :=
    fun _ hx ⟨v,hv,eq⟩ ↦ hx ⟨v,hv.1,eq⟩
  refine ⟨Y ∩ R,B ∩ retained Y,a,Set.inter_subset_right,
    (Set.ncard_le_ncard Set.inter_subset_left).trans bound,Set.inter_subset_right.trans larger,
    ?_,?_,fun i ↦ (safe i).trans larger,model⟩
  · intro x hx y hy b S path keep
    exact trim x hx y hy b S path (RegionSelection.restore sub path hx.2 keep)
  intro β
  obtain ⟨p,bal⟩ := balanced β
  exact ⟨p,fun u hu v hv ↦ bal u hu.1 v hv.1⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Selecting a subregion in which all folded through gains vanish -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Signed Elimination
open scoped Classical

theorem eliminateThrough_of_exclusion (no : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ D k : ℕ, 2 ≤ D → ∃ s : ℕ, 1 ≤ s ∧
      ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
        (U A W : Space E) (Q : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (R O : Set M) (β : Fin k),
      WithCap D U → SplitDisplay U Q l tag A W f g → Cleared A tag f g R →
      Disjoint R O → SeparateEnds (boundary A tag f) R O →
      ¬ Extra (arms (inners (boundary A tag f) R) (ThroughBit A tag f g R O β)) s)) (stable : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
      (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y R' Y' : Set M),
      (∀ i, (boundary A tag f i).ncard ≤ 3) → Cleared A tag f g R →
      R' ⊆ R → Y ⊆ Y' → (∀ i, ∀ u ∈ R', ∀ v ∈ R', u ≠ v → ∀ x,
        Pair.Elementary (privateSpace (fold A f (R ∪ Y)ᶜ) tag i) x → f x = pair u v →
          g x = 0) → NoThroughGain A tag f g R' Y')) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ s : ℕ, 5 ≤ s → ∃ n : ℕ, 5 ≤ n ∧
      ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
        (U A W : Space E) (Q P : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (q : Edge n → E) (p : M → M) (r : Fin n → M) (Y : Set M) (B : Set (M ⊕ E)),
      WithCap D U → SplitDisplay U Q l tag A W f g → Region A P tag f q p r Y B →
      Cleared A tag f g (publicPart B) →
      ∃ (Z : Set M) (B' : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (v : Fin s → M),
        Z ⊆ publicPart B ∧ Z.ncard ≤ z ∧ B' ⊆ B ∧
        Region A P tag f (q ∘ onEdges a) p v (Y ∪ Z) B' ∧
        NoThroughGain A tag f g (publicPart B') (Y ∪ Z) := by
  intro d k hd hk
  obtain ⟨t,_,exclude⟩ := no d k hd
  refine ⟨3*(k*(8*t)),?_⟩
  intro s hs
  obtain ⟨n,hn,select⟩ := chooseRegion k t s hk
  refine ⟨n,hn,?_⟩
  intro E M _ _ _ _ l U A W Q P tag f g q p r Y B cap disp reg clear
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let T := boundary A tag f
  let J := inners T R
  let H (β : Fin k) := arms J (ThroughBit A tag f g R O β)
  have dis : Disjoint R O := Set.disjoint_left.mpr fun _ hx off ↦ off (.inl hx)
  have unique := outsideUnique T Y B reg.inside reg.closed
  have none (β) : ¬ Extra (H β) t :=
    exclude U A W Q tag f g R O β cap disp clear dis unique
  have parallel (β) : Parallel (stars J) (H β) :=
    stars_parallel (fun _ _ _ ↦ ⟨0,.inl rfl⟩)
  have small (i) : (J i).ncard ≤ 3 :=
    (Set.ncard_le_ncard ((inner_sub T R i).trans Set.inter_subset_left)).trans
      (disp.boundary_small i)
  obtain ⟨L,full,sub,align⟩ := reg.model
  let K := fun i ↦ L i ∩ trimPart T B
  have model : Full (stars J) K := innerModel T Y B L reg.inside reg.closed full sub
    (fun i ↦ ⟨r i,(align i _).mpr ⟨reg.reps i,rfl⟩⟩)
  obtain ⟨Z,D,a,zr,size,inside,closed,bal,safe,cut⟩ := select J R H K small
    (fun i ↦ (inner_sub T R i).trans Set.inter_subset_right) parallel model none
  let B' := trimPart T B ∩ D
  have back : B' ⊆ B := fun _ hit ↦ hit.1.1
  have kept : B' ⊆ retained (Y ∪ Z) := by
    rintro v hv ⟨x,hy|hz,rfl⟩
    · exact reg.inside (back hv) ⟨x,hy,rfl⟩
    exact inside hv.2 ⟨x,hz,rfl⟩
  have cl := nestedClosure T Y Z B D reg.inside reg.closed closed
  have away (i : Fin s) (x : M) (eq : p x = p (r (a i))) : x ∉ Y ∪ Z := by
    rintro (hy|hz)
    · exact reg.away _ _ eq hy
    have old := (align (a i) x).mpr ⟨zr hz,eq⟩
    exact safe i ⟨old,zr hz,trivial⟩ ⟨x,hz,rfl⟩
  have ordinary (i : Fin s) (x : M) :
      Sum.inl x ∈ K (a i) ∩ D ↔ x ∈ publicPart B' ∧ p x = p (r (a i)) := by
    constructor
    · rintro ⟨⟨hx,trim⟩,mem⟩
      exact ⟨⟨trim,mem⟩,((align _ _).mp hx).2⟩
    rintro ⟨⟨trim,mem⟩,eq⟩
    exact ⟨⟨(align _ _).mpr ⟨trim.1,eq⟩,trim⟩,mem⟩
  obtain ⟨v,region⟩ := region_of_model (reg.classes.reselect a (r ∘ a) (fun _ ↦ rfl))
    disp.boundary_small hs kept cl away (old_full cut) (fun _ _ h ↦ ⟨h.1.2,h.2⟩) ordinary
  refine ⟨Z,B',a,v,zr,size,back,region,?_⟩
  have shrink : publicPart B' ⊆ R := fun _ h ↦ back h
  apply stable A tag f g R Y _ _ disp.boundary_small clear shrink Set.subset_union_left
  intro i u hu w hw ne x elem eq
  exact vanish inside closed bal (shrink hu) (shrink hw) hu.2 hw.2 ne elem eq

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Simultaneous balance on a prescribed number of pin classes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem balancedRegion :
    open Relations Block Signed in
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
      ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
        (U A W : Space E) (q : Edge n → E) (P : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
      N ≤ n → WithCap D U → Specified U q P → SplitDisplay U (Set.range q) l tag A W f g →
      ∃ (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
        (d : Reading M k), Y.ncard ≤ z ∧ Region A P tag f (q ∘ onEdges a) p r Y B ∧
        SplitDisplay U (Set.range q) l tag A W f (g + d.comp f) ∧
        Cleared A tag f (g + d.comp f) (publicPart B) := balancedRegion_of_selection chooseRegion

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A bounded second deletion suffices in the original display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem cleanRegion_of_eliminate (elim : (
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ s : ℕ, 5 ≤ s → ∃ n : ℕ, 5 ≤ n ∧
      ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
        (U A W : Space E) (Q P : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (q : Edge n → E) (p : M → M) (r : Fin n → M) (Y : Set M) (B : Set (M ⊕ E)),
      WithCap D U → SplitDisplay U Q l tag A W f g → Region A P tag f q p r Y B →
      Cleared A tag f g (publicPart B) →
      ∃ (Z : Set M) (B' : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (v : Fin s → M),
        Z ⊆ publicPart B ∧ Z.ncard ≤ z ∧ B' ⊆ B ∧
        Region A P tag f (q ∘ onEdges a) p v (Y ∪ Z) B' ∧
        NoThroughGain A tag f g (publicPart B') (Y ∪ Z))) :
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
      ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
        (U A W : Space E) (q : Edge n → E) (P : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
      N ≤ n → WithCap D U → Specified U q P → SplitDisplay U (Set.range q) l tag A W f g →
      ∃ (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
        (d : Reading M k), Y.ncard ≤ z ∧ Region A P tag f (q ∘ onEdges a) p r Y B ∧
        SplitDisplay U (Set.range q) l tag A W f (g + d.comp f) ∧
        Cleared A tag f (g + d.comp f) (publicPart B) ∧
        NoThroughGain A tag f (g + d.comp f) (publicPart B) Y := by
  intro D k hd hk
  obtain ⟨z,first⟩ := balancedRegion D k hd hk
  obtain ⟨w,second⟩ := elim D k hd hk
  refine ⟨z+w,?_⟩
  intro l s hs
  obtain ⟨m,hm,pick⟩ := second s hs
  obtain ⟨N,start⟩ := first l m hm
  refine ⟨N,?_⟩
  intro E M _ _ n U A W q P tag f g hn cap spec disp
  obtain ⟨Y,B,a,p,r,d,limit,region,split,clear⟩ := start U A W q P tag f g hn cap spec disp
  let _ : Nonempty E := ⟨q (onEdges a ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩)⟩
  let _ : Nonempty M := ⟨r ⟨0,by omega⟩⟩
  obtain ⟨Z,C,b,v,_,size,sub,reg,clean⟩ :=
    pick U A W _ P tag f _ _ p r Y B cap split region clear
  exact ⟨Y ∪ Z,C,b.trans a,p,v,d,(Set.ncard_union_le _ _).trans (Nat.add_le_add limit size),
    reg,split,clear.mono (Set.preimage_mono sub),clean⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The retained region has no nonzero through gain after folding -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem eliminateThrough :
    open Relations Block Signed in
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ s : ℕ, 5 ≤ s → ∃ n : ℕ, 5 ≤ n ∧
      ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
        (U A W : Space E) (Q P : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (q : Edge n → E) (p : M → M) (r : Fin n → M) (Y : Set M) (B : Set (M ⊕ E)),
      WithCap D U → SplitDisplay U Q l tag A W f g → Region A P tag f q p r Y B →
      Cleared A tag f g (publicPart B) →
      ∃ (Z : Set M) (B' : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (v : Fin s → M),
        Z ⊆ publicPart B ∧ Z.ncard ≤ z ∧ B' ⊆ B ∧
        Region A P tag f (q ∘ onEdges a) p v (Y ∪ Z) B' ∧
        NoThroughGain A tag f g (publicPart B') (Y ∪ Z) :=
  eliminateThrough_of_exclusion throughExclusion stableThrough

theorem cleanRegion :
    open Relations Block Signed in
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
      ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
        (U A W : Space E) (q : Edge n → E) (P : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
      N ≤ n → WithCap D U → Specified U q P → SplitDisplay U (Set.range q) l tag A W f g →
      ∃ (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
        (d : Reading M k), Y.ncard ≤ z ∧ Region A P tag f (q ∘ onEdges a) p r Y B ∧
        SplitDisplay U (Set.range q) l tag A W f (g + d.comp f) ∧
        Cleared A tag f (g + d.comp f) (publicPart B) ∧
        NoThroughGain A tag f (g + d.comp f) (publicPart B) Y := cleanRegion_of_eliminate eliminateThrough

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Folding a clean region with a specified subclique -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Binary Signed
open scoped Classical

theorem folding :
    open Finset Matrix Module Function Cap Saturation in
    open Block in
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
      ∀ {E : Type} [Fintype E] {n : ℕ} (U : Space E) (q : Edge n → E) (P : Set E),
      N ≤ n → WithCap D U → Specified U q P → Display U (Set.range q) k l →
      ∃ (M : Type) (_ : Fintype M) (X : Space E) (t : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (R Y : Set M) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
        (L : Fin s → Set (M ⊕ E)), Y.ncard ≤ z ∧ Folded U X t f g R Y P (q ∘ onEdges a) p r L := by
  intro D k hd hk
  obtain ⟨z,clean⟩ := cleanRegion D k hd hk
  refine ⟨z,?_⟩
  intro l s hs
  obtain ⟨N,select⟩ := clean l s hs
  refine ⟨N,?_⟩
  intro E _ n U q P big cap spec display
  obtain ⟨M,finite,tag,A,W,f,g,split⟩ := splitCost U _ k l display
  obtain ⟨Y,B,a,p,r,d,size,region,disp,clear,through⟩ :=
    select U A W q P tag f g big cap spec split
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let X := fold A f O
  let T := boundary A tag f
  let h := g + d.comp f
  obtain ⟨t,pieces⟩ : ∃ t, Pieces X t := splitComponents X
  have focus := foldFocus A tag t f Y B disp.cells.1 pieces region.inside region.closed
  have dis : Disjoint R Y :=
    Set.disjoint_left.mpr fun x hx hy ↦ region.inside hx ⟨x,hy,rfl⟩
  have vis := visibleComponents U A W _ tag t f h R Y disp dis clear through pieces focus
  have off : Disjoint R O := Set.disjoint_left.mpr fun _ hx out ↦ out (.inl hx)
  have rep := oldCenters U A W _ tag t f h R O disp off pieces focus
  obtain ⟨L,full,sub,align⟩ := region.model
  let K := fun i ↦ L i ∩ trimPart T B
  have roots (i) : Sum.inl (r i) ∈ L i := (align _ _).mpr ⟨region.reps i,rfl⟩
  have inner := innerModel T Y B L region.inside region.closed full sub
    (fun i ↦ ⟨_,roots i⟩)
  obtain ⟨J,model,ordinary⟩ := transferBranches _ _ K rep inner
    (fun i ↦ ⟨r i,roots i,region.reps i,trivial⟩)
  have duality : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker h := by
    rw [show X = fold A f O from rfl,FoldList.kernels,← disp.visible]
    exact disp.extra
  have labels := foldWitness A P tag f _ p r O region.classes
    (fun i ↦ Set.disjoint_left.mp off (region.reps i))
  refine ⟨M,finite,X,t,f,h,R,Y,a,p,r,J,size,duality,vis,labels,region.away,region.reps,model,?_⟩
  intro i x
  rw [ordinary]
  exact ⟨fun hit ↦ (align i x).mp hit.1,fun pair ↦ ⟨(align i x).mpr pair,pair.1,trivial⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Combining the clique reductions at the original repair budget -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

private theorem hub_count {M : Type} [Fintype M] {Y : Set M} {z : ℕ}
    (k : ℕ) (small : Y.ncard ≤ z) : Fintype.card (Hub Y k) ≤ 2^z * 2^k := by
  rw [← Nat.card_eq_fintype_card,Hub,Nat.card_prod,Relations.Bits,Nat.card_fun,Nat.card_fun,
    Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card,Nat.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)

theorem recover_of_poles (physical : (
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      5 ≤ m → ∀ U, dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
      ∃ (P : Set E) (H : Relations.Rel E (Poles S F m)) (q : Arc (Poles S F m) → E),
        Potentials (center U P) H q ∧ Retains X (t ⁻¹' I) f g r₀ H)) (seam : (
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      0 < m → ∀ U H, dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
      Retains X (t ⁻¹' I) f g r₀ H →
      ∃ a c : Bits E → Poles S F m ⊕ M, Seam U (t ⁻¹' I) (center X (t ⁻¹' I)) a c H))
    (rank : (
    ∀ {E M : Type} [Fintype E] [Fintype M] {k m : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y D : Set M) (I : Set E)
      (S : Set (M ⊕ E)) (F : Set (Hub Y k)) (j₀ : F → E)
      (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Visible X t f g R Y → Layout X t f g R Y D I S F j₀ r₀ L₀ →
      ∀ H, Retains X (t ⁻¹' I) f g r₀ H →
        m ≤ finrank (ZMod 2) (H.map (marks E _)))) (parents : (
    ∀ {E M : Type} [Fintype E] [Fintype M] {n N k b a m : ℕ}
      (U X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (P : Set E)
      (q : Edge N → E) (ι : Fin n ↪o Fin N) (p : M → M) (r : Fin n → M)
      (L : Fin n → Set (M ⊕ E)) (D : Set M) (I : Set E) (S : Set (M ⊕ E))
      (F : Set (Hub Y k)) (j₀ : F → E) (r₀ : Poles S F m → M)
      (L₀ : Poles S F m → Set (M ⊕ E)),
      Folded U X t f g R Y P (q ∘ onEdges ι) p r L →
      Layout X t f g R Y D I S F j₀ r₀ L₀ →
      {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}.ncard ≤ a → limit b + a + 6 ≤ n →
      ∀ c, b+2 < edgeRank (q ⁻¹' (combined t I ⁻¹' {c}))ᶜ)) (paste : (
    ∀ {E : Type} (X H : Space E) (t : E → E) (I : Set E), Independent X t →
      let J := t ⁻¹' I
      Independent (center H Jᶜ ⊔ center X J) (combined t I)))
    (place : (
    ∀ d m : ℕ, 5 ≤ m → ∃ N : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {k n : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (L : Fin n → Set (M ⊕ E)),
      Fintype.card (Hub Y k) ≤ d → N ≤ n → Visible X t f g R Y →
      Full (stars (sees X t f R)) L →
      ∃ (D : Set M) (I : Set E) (S : Set (M ⊕ E)) (F : Set (Hub Y k))
        (j₀ : F → E) (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
        {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}.ncard ≤ Routing.markerBound d ∧
        Layout X t f g R Y D I S F j₀ r₀ L₀)) : Recover := by
  intro D b hd repair
  let k := b+1
  obtain ⟨z,foldingAt⟩ := folding D k hd (Nat.le_add_left _ _)
  let d := 2^z * 2^k
  let m := b+5
  have many : 5 ≤ m := Nat.le_add_left _ _
  obtain ⟨s₀,layout⟩ := place d m many
  let s := s₀ + limit b + Routing.markerBound d + 6
  obtain ⟨N,foldAt⟩ := foldingAt (limit b) s (by unfold s; omega)
  refine ⟨N,?_⟩
  intro E _ U n q P large cap spec disp
  obtain ⟨M,im,X,t,f,g,R,Y,ι,p,r,L,small,model⟩ := foldAt U q P large cap spec disp
  obtain ⟨D',I,S,F,j₀,r₀,L₀,few,lay⟩ := layout X t f g R Y L (hub_count k small)
    (by unfold s; omega) model.visible model.full
  obtain ⟨P',H,q',pot,keep⟩ :=
    physical X t f g R Y D' I S F j₀ r₀ L₀ model.visible lay many U model.duality
  have dim := rank X t f g R Y D' I S F j₀ r₀ L₀ model.visible lay H keep
  obtain ⟨H',sub,cost,_,rep,keyed⟩ :=
    terminalRepair D b repair _ H q' (pinCap U D P' cap) pot
      (le_trans (show b+4 ≤ m by unfold m; omega) dim)
  obtain ⟨a,c,join⟩ := seam X t f g R Y D' I S F j₀ r₀ L₀ model.visible lay
    (by omega) U H model.duality keep
  let J := t ⁻¹' I
  obtain ⟨W,h,le,dist,eq,map⟩ :=
    pasteRepair U J (center X J) a c H H' rep join sub keyed cost
  refine ⟨Option E,Poles S F m ⊕ M,inferInstance,inferInstance,combined t I,
    center (insideWords H') Jᶜ ⊔ center X J,W,h,le,dist,eq,?_,
    paste X (insideWords H') t I model.visible.pieces.1,map,?_⟩
  · simp only [Poles,Fintype.card_sum,Fintype.card_fin]
    omega
  exact parents U X t f g R Y P q ι p r L D' I S F j₀ r₀ L₀ model lay few
    (by unfold s; omega)

end GroupOptimization.DeltaModularIP.Shared.Clique

end
