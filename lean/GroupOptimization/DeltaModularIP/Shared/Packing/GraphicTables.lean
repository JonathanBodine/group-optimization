import GroupOptimization.DeltaModularIP.Shared.Gain.WireQuotient
import GroupOptimization.DeltaModularIP.Shared.Packing.MatrixPorts
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowCompression
import GroupOptimization.GroupConstrainedIP.Lemmas.TUAlgorithm

/-!
# Generating private corrections by paired midpoint lifts

Fix a lift at twice the trace. Pair it with each private lift and
split their sum into two lifts at the desired trace. Both have the
prescribed value by comparison with the reverse motion. Subtracting
the pair obtained with the zero private lift cancels the fixed label.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Gain

/-- On the reversible box every lift has the quoted value. -/
theorem Motion.forced_value {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}
    (M : Motion A m J) (quiet : A.Quiet) {t : Transfer} (mem : t ∈ M.space)
    (box : Box (2 * J + 2) t) {u : Fin A.n → ℤ} (hu : A.Lift u) (tr : u ∘ A.σ = t) :
    A.value u = (M.price t).2 := by
  have tag : A.Attains t (A.label u) (A.value u) := ⟨u, hu, tr, rfl, rfl⟩
  have rev := M.linear (-t) (M.space.neg_mem mem) (fun i ↦ by simpa using box i)
  have eq := (tag.opposite rev quiet).2
  rw [map_neg, Prod.snd_neg] at eq
  omega

theorem armCorrection :
    ∀ {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ} (M : Motion A m J),
      A.Quiet → ∀ t ∈ M.space, Box (J + 1) t →
        let X := {a : G | A.Attains t a (M.price t).2}
        A.privateGroup ≤ AddSubgroup.closure {x | ∃ u ∈ X, ∃ v ∈ X, x = u - v} := by
  intro G _ A m J M quiet t mem box
  have small : Box (2 * J + 2) t := fun i ↦ (box i).trans (by omega)
  have twice : Box (2 * J + 2) (t + t) := by
    intro i
    rw [Pi.add_apply]
    have hi := box i
    exact (abs_add_le _ _).trans (by omega)
  obtain ⟨u, hu, tr, _, _⟩ := M.linear (t + t) (M.space.add_mem mem mem) twice
  unfold Arm.privateGroup
  apply paired_labels (b := A.label u)
  · exact ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, rfl, map_zero _⟩
  · rintro _ ⟨v, hv, zero, rfl⟩
    have read : u ∘ A.σ + v ∘ A.σ = (2 : ℤ) • t := by rw [tr, zero, add_zero, two_smul]
    obtain ⟨x, y, hx, hy, total, tx, ty, _⟩ :=
      Gain.ArmRounding.midpoint armRounding A.σ A.tu A.full hu hv read
    refine ⟨A.label x, ⟨x, hx, tx, rfl, M.forced_value quiet mem small hx tx⟩,
      A.label y, ⟨y, hy, ty, rfl, M.forced_value quiet mem small hy ty⟩, ?_⟩
    rw [← map_add, total, map_add]

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Passing from a binary side to a table of transfers

On an ordinary side a label is recorded in the quotient. On a
reserved side only the linear high motions are advertised.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}
  (M : Motion A m J) (H : AddSubgroup G) (exc : Prop)

def quote : Transfer →+ Tag (G ⧸ H) :=
  ((QuotientAddGroup.mk' H).comp ((AddMonoidHom.fst G ℤ).comp M.price)).prod
    ((AddMonoidHom.snd G ℤ).comp M.price)

def Choice (t : Transfer) (a : Tag (G ⧸ H)) : Prop :=
  Tiny t ∧ (∃ x, A.Attains t x a.2 ∧ (QuotientAddGroup.mk' H) x = a.1) ∧
    (exc → t ∈ M.space ∧ a = quote M H t)

theorem pure_choice {t : Transfer} (mem : t ∈ M.space) (tiny : Tiny t) :
    Choice M H exc t (quote M H t) :=
  ⟨tiny, ⟨_, M.linear t mem (fun i ↦ (tiny i).trans (by omega)), rfl⟩, fun _ ↦ ⟨mem,rfl⟩⟩

theorem private_zero {x : G} (hx : x ∈ H) : (QuotientAddGroup.mk' H) x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).mpr hx

theorem private_add {x y z : G} (h : x+y-z ∈ H) :
    QuotientAddGroup.mk' H z = QuotientAddGroup.mk' H x + QuotientAddGroup.mk' H y := by
  have zero := private_zero H h
  rw [map_sub, map_add] at zero
  exact (sub_eq_zero.mp zero).symm

variable (quiet : A.Quiet) (ordinary : ¬exc → A.privateGroup ≤ H)

include quiet ordinary in
theorem zero_only (a) (h : Choice M H exc 0 a) : a = 0 := by
  by_cases ex : exc
  · simpa using (h.2.2 ex).2
  obtain ⟨x,⟨u,hu,zero,lab,val⟩,he⟩ := h.2.1
  apply Prod.ext
  · rw [← he, ← lab]
    exact private_zero H ((ordinary ex) (hu.positive.private_label zero))
  · exact val.symm.trans (quiet u hu.positive zero)

include quiet ordinary in
theorem combine {s t a b} (ha : Choice M H exc s a) (hb : Choice M H exc t b)
    (small : Tiny (s+t)) : Choice M H exc (s+t) (a+b) := by
  by_cases ex : exc
  · obtain ⟨hs,rfl⟩ := ha.2.2 ex
    obtain ⟨ht,rfl⟩ := hb.2.2 ex
    rw [← map_add]
    exact pure_choice M H exc (M.space.add_mem hs ht) small
  obtain ⟨x,hx,px⟩ := ha.2.1
  obtain ⟨y,hy,py⟩ := hb.2.1
  obtain ⟨z,hz,h⟩ := hx.add_tiny hy quiet small
  refine ⟨small, ⟨z, hz, ?_⟩, fun e ↦ (ex e).elim⟩
  rw [private_add H (ordinary ex h), px, py]
  rfl

include quiet in
theorem finite_choice [Fintype G] (t : Transfer) :
    Set.Finite {a | Choice M H exc t a} := by
  let S := {a | Choice M H exc t a}
  have ex (a : S) : ∃ u, A.Lift u ∧ u ∘ A.σ = t ∧ A.value u = a.val.2 := by
    obtain ⟨_,⟨u,hu,eq,_,val⟩,_⟩ := a.property.2.1
    exact ⟨u,hu,eq,val⟩
  choose u hu eq val using ex
  let f : S → (G ⧸ H) × (↥A.F → Bool) :=
    fun a ↦ (a.val.1, fun i ↦ decide (u a i.val = 1))
  change Finite S
  apply Finite.of_injective f
  intro a b e
  have he (i) (hi : i ∈ A.F) : u a i = u b i := by
    have same := congrFun (congrArg Prod.snd e) ⟨i,hi⟩
    simp [f] at same
    have := (hu a).bits i hi
    have := (hu b).bits i hi
    omega
  have pos : A.Positive (u a - u b) := by
    refine ⟨by rw [mulVec_sub, (hu a).ker, (hu b).ker, sub_self], ?_, ?_⟩
    · intro i hi
      simp [he i hi]
    · intro i hi
      simp [(hu a).pins i hi, (hu b).pins i hi]
  have vz := quiet _ pos (by
    change u a ∘ A.σ - u b ∘ A.σ = 0
    rw [eq, eq, sub_self])
  rw [map_sub, val, val] at vz
  have first := congrArg Prod.fst e
  exact Subtype.ext (Prod.ext first (sub_eq_zero.mp vz))

def table [Fintype G] (quiet : A.Quiet) (ordinary : ¬exc → A.privateGroup ≤ H) :
    TransferTable (G ⧸ H) where
  allow := Choice M H exc
  high := M.space
  price := quote M H
  zero := by simpa using pure_choice M H exc (M.space.zero_mem) (by simp [Tiny])
  trivial := zero_only M H exc quiet ordinary
  small := fun _ _ h ↦ h.1
  balanced := by
    rintro t a ⟨_,⟨_,⟨x,hx,rfl,_⟩,_⟩,_⟩
    exact A.balance x hx.ker
  add := fun _ _ _ _ ↦ combine M H exc quiet ordinary
  pure := fun _ ↦ pure_choice M H exc
  finite := finite_choice M H exc quiet

end GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

end

/-! # Realizing requests and reading unreserved tags -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}
  (M : Motion A m J) (H : AddSubgroup G) (exc : Prop)
variable [Fintype G] (quiet : A.Quiet) (ordinary : ¬exc → A.privateGroup ≤ H)

theorem request {t a} (h : (table M H exc quiet ordinary).Request J t a) :
    ∃ x, A.Attains t x a.2 ∧ QuotientAddGroup.mk' H x = a.1 ∧
      (exc → t ∈ M.space ∧ Box (J+1) t ∧ a.2 = (M.price t).2) := by
  obtain ⟨s,u,b,choice,mem,box,rfl,rfl⟩ := h
  change Choice M H exc s b at choice
  change u ∈ M.space at mem
  by_cases e : exc
  · obtain ⟨hs,rfl⟩ := choice.2.2 e
    have le : Box (J+1) (s+u) := by
      intro i
      have hu := box i
      have hi := choice.1 i
      exact (abs_add_le _ _).trans (by omega)
    have total := M.space.add_mem hs mem
    change ∃ x, A.Attains (s+u) x (quote M H s + quote M H u).2 ∧ _
    simp only [show (table M H exc quiet ordinary).price = quote M H by rfl, ← map_add]
    exact ⟨_, M.linear _ total (fun i ↦ (le i).trans (by omega)), rfl, fun _ ↦ ⟨total, le, rfl⟩⟩
  obtain ⟨x,hx,px⟩ := choice.2.1
  obtain ⟨y,hy,hh⟩ := M.mixed _ _ _ choice.1 hx _ mem box
  refine ⟨y,hy,?_,fun e' ↦ (e e').elim⟩
  have key := private_zero H (ordinary e hh)
  rw [map_sub, map_add, px] at key
  exact sub_eq_zero.mp key

theorem retain {t a v} (tag : A.Attains t a v) (tiny : Tiny t)
    (keep : exc → t ∈ M.space) :
    ∃ b, (table M H exc quiet ordinary).allow t b ∧ b.2 = v := by
  by_cases e : exc
  · obtain ⟨u, hu, tr, lab, val⟩ := tag
    exact ⟨_, pure_choice M H exc (keep e) tiny,
      (M.forced_value quiet (keep e) (fun i ↦ (tiny i).trans (by omega)) hu tr).symm.trans val⟩
  exact ⟨(QuotientAddGroup.mk' H a, v), ⟨tiny, ⟨a,tag,rfl⟩, fun h ↦ (e h).elim⟩, rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

end

/-!
# A marked item on a private side of a gate

Pair a crossing with a zero-value solution of the opposite trace.
Splitting their sum along the gate preserves nonnegativity on the
original coordinates. Some summand is marked, and so is at least
one atom of its conformal decomposition.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Crossing

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R L S : Finset (Fin n)}
  {u v w : Fin n → ℤ}

/-- A conformal atom retains the mark and respects original capacities. -/
theorem marked_item (work : D.Work R u) (mark : ¬ (D.p : ℤ) ∣ D.val u) :
    ∃ x, D.Item R x ∧ ∀ a, 0 ≤ x a ∧ x a ≤ u (D.π a) := by
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization D.E D.tu u work.ker
  have marked : ∃ i, ¬ (D.p : ℤ) ∣ D.val (f i) := by
    have val : D.val u = ∑ i, D.val (f i) := by
      unfold Arena.val
      rw [← dotProduct_sum]
      congr 1
      funext a
      simp only [Finset.sum_apply, Function.comp_apply, total]
    by_contra! all
    exact mark (val.symm ▸ dvd_sum fun i _ ↦ all i)
  obtain ⟨i, hi⟩ := marked
  have onR : On R (f i) := by
    intro a ha
    have fit := box i a
    simp [work.on a ha] at fit
    exact le_antisymm fit.2 fit.1
  have fit (a) : 0 ≤ f i (D.π a) ∧ f i (D.π a) ≤ u (D.π a) := by
    simpa only [min_eq_left (work.pos a), max_eq_right (work.pos a)] using box i (D.π a)
  exact ⟨f i ∘ D.π, ⟨f i, ⟨(atoms i).ker, onR, fun a ↦ (fit a).1⟩, atoms i, hi, rfl⟩, fit⟩

private theorem side_item (work : D.Work R u) (apart : Disjoint L S)
    (ker : D.E *ᵥ v = 0) (left : On L v) (right : On S w) (sum : v + w = u)
    (mark : ¬ (D.p : ℤ) ∣ D.val v) :
    ∃ x, D.Item (R ∩ L) x ∧ ∀ a, 0 ≤ x a ∧ x a ≤ u (D.π a) := by
  have same (a) (ha : a ∈ L) : v a = u a := by
    simpa [right a (disjoint_left.mp apart ha)] using congrFun sum a
  have inside : On (R ∩ L) v := by
    intro a ha
    by_cases h : a ∈ L
    · exact (same a h).trans (work.on a fun hr ↦ ha (mem_inter.mpr ⟨hr, h⟩))
    exact left a h
  have fit (a) : 0 ≤ v (D.π a) ∧ v (D.π a) ≤ u (D.π a) := by
    by_cases h : D.π a ∈ L
    · rw [same _ h]
      exact ⟨work.pos a, le_rfl⟩
    rw [left _ h]
    exact ⟨le_rfl, work.pos a⟩
  obtain ⟨x, item, le⟩ := marked_item (D := D) ⟨ker, inside, fun a ↦ (fit a).1⟩ mark
  exact ⟨x, item, fun a ↦ ⟨(le a).1, (le a).2.trans (fit a).2⟩⟩

/-- Pairing opposite traces produces a witness on one of the two shores. -/
theorem pair (g : D.Gate) {t : Transfer} (hu : D.Work R u) (hv : D.Work R v)
    (mark : ¬ (D.p : ℤ) ∣ D.val u) (zero : D.val v = 0)
    (ht : u ∘ g.σ = t) (hop : v ∘ g.σ = -t) :
    ∃ x, (D.Item (R ∩ g.L) x ∨ D.Item (R ∩ g.R) x) ∧
      ∀ a, 0 ≤ x a ∧ x a ≤ u (D.π a) + v (D.π a) := by
  have work : D.Work R (u + v) :=
    ⟨by rw [mulVec_add, hu.ker, hv.ker, add_zero],
      fun a h ↦ by simp [hu.on a h, hv.on a h], fun a ↦ add_nonneg (hu.pos a) (hv.pos a)⟩
  have trace : (u + v) ∘ g.σ = 0 := by
    change u ∘ g.σ + v ∘ g.σ = 0
    rw [ht, hop, add_neg_cancel]
  obtain ⟨z, y, kz, ky, left, right, sum⟩ := g.split _ work.ker trace
  by_cases hz : (D.p : ℤ) ∣ D.val z
  · have hy : ¬ (D.p : ℤ) ∣ D.val y := by
      intro hy
      apply mark
      have add (x y) : D.val (x + y) = D.val x + D.val y :=
        dotProduct_add _ (x ∘ D.π) (y ∘ D.π)
      simpa only [← add z y, sum, add u v, zero, add_zero] using dvd_add hz hy
    obtain ⟨x, item, le⟩ := side_item work g.apart.symm ky right left
      ((add_comm y z).trans sum) hy
    exact ⟨x, Or.inr item, le⟩
  obtain ⟨x, item, le⟩ := side_item work g.apart kz left right sum hz
  exact ⟨x, Or.inl item, le⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.Crossing

/-!
# Bounding a family crossing the same gate

The product packing estimate bounds either the given fractional family
or the integral supply of opposite traces. In the latter case the supply
estimate gives the claimed bound on the fractional family.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain

theorem crossingBound_of_opposite : (
    open Matrix in
    ∀ {N n e d C k : ℕ} (D : Arena N n e) (R B : Finset (Fin n)),
      0 < d → D.Center d C → D.Seal R B → D.Cap R k →
      ∀ (σ : Fin 3 → Fin n) (t : Transfer), D.Balanced σ → Root t →
      ∀ {I : Type} [Fintype I] (f : I → Fin n → ℤ) (w : I → ℝ),
        (∀ i, D.Work R (f i)) → (∀ i, f i ∘ σ = t) → (∀ i, 0 ≤ w i) →
        (∀ a, ∑ i, w i * (f i (D.π a) : ℝ) ≤ 1) →
        ∃ (m : ℕ) (g : Fin m → Fin n → ℤ),
          (∀ i, D.Work R (g i) ∧ Atom D.E (g i) ∧ g i ∘ σ = -t ∧ D.val (g i) = 0) ∧
          (∀ a, ∑ i, g i (D.π a) ≤ 1) ∧
          (∑ i, w i) ≤ (d : ℝ) * (((B.card : ℝ) + 2) * (C + 1) + k + m)) → (
    open Matrix in
    ∀ {N n e d C k b : ℕ} (D : Arena N n e) (R B : Finset (Fin n)),
      0 < d → D.Center d C → D.Seal R B → D.Cap R k →
      ∀ (g : D.Gate) (t : Transfer), Root t →
        Packed (D.Item (R ∩ g.L)) b → Packed (D.Item (R ∩ g.R)) b →
        Packed (D.Through R g.σ t) (d * ((B.card + 2) * (C + 1) + k + 4*b))) := by
  intro supply N n e d C k b D R B hd center sealedR cap g t root left right I _ f w
    through hw load
  choose u work _ mark proj trace using through
  have load' (a) : ∑ i, w i * (u i (D.π a) : ℝ) ≤ 1 := by
    simpa only [← proj, Function.comp_apply] using load a
  obtain ⟨m, v, good, disj, bound⟩ :=
    supply D R B hd center sealedR cap g.σ t g.balance root u w work trace hw load'
  have pairs (i j) : ∃ x, (D.Item (R ∩ g.L) x ∨ D.Item (R ∩ g.R) x) ∧
      ∀ a, 0 ≤ x a ∧ x a ≤ f i a + v j (D.π a) := by
    rw [← proj i]
    exact Crossing.pair g (work i) (good j).1 (mark i) (good j).2.2.2
      (trace i) (good j).2.2.1
  have pos (i a) : 0 ≤ f i a := by
    rw [← proj i]
    exact (work i).pos a
  rcases productPacking _ _ f (fun j ↦ v j ∘ D.π) w left right hw pos
      (fun j ↦ (good j).1.pos) load disj pairs with small | few
  · have le : 4 * b ≤ d * ((B.card + 2) * (C + 1) + k + 4*b) := by
      exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hd)
    exact small.trans (by exact_mod_cast le)
  · apply bound.trans
    push_cast
    gcongr
    exact_mod_cast few

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Absolute and modular values on a coupled system -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Reorientation

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n h e r M b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {D : Arena N n e} {W : Matrix (Fin r) (Fin N) ℤ}

def residue (M : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) : (Fin N → ℤ) →+ (Fin r → ZMod M) where
  toFun x i := ((W *ᵥ x) i : ZMod M)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mulVec_add]

theorem project (couple : Coupled T D.E D.π) {u : Fin n → ℤ} (ker : D.E *ᵥ u = 0) :
    T *ᵥ (u ∘ D.π) = 0 := by
  have h := couple.down (realGain u) (by rw [real_image, ker]; ext; simp [realGain])
  change realMatrix T *ᵥ realGain (u ∘ D.π) = 0 at h
  rw [real_image] at h
  simpa [realGain, funext_iff] using h

theorem rule (couple : Coupled T D.E D.π) (null : NullValue T W D.c M) :
    D.Rule (residue M W) := by
  intro u hu bits zero
  apply null _ bits (project couple hu.ker)
  intro i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (congrFun zero i)

theorem active (couple : Coupled T D.E D.π) (hM : 0 < M) (null : NullValue T W D.c M) :
    D.Cap univ (2*M^r) := by
  intro m f good load
  apply le_of_lt
  refine activeLimit T W D.c hM null m (fun j ↦ f j ∘ D.π) ?_ load
  intro j
  obtain ⟨work,nz⟩ := good j
  refine ⟨⟨fun _ h ↦ (h (mem_univ _)).elim, ?_, project couple work.ker, ?_⟩, nz⟩
  · intro i
    have nn (l) := (good l).1.pos i
    have hi := (single_le_sum (f := fun l ↦ f l (D.π i))
      (fun l _ ↦ nn l) (mem_univ j)).trans (load i)
    have := nn j
    simp only [Function.comp_apply]
    omega
  · intro eq
    exact nz (by simp [Arena.val, eq])

theorem item (couple : Coupled T D.E D.π) {x} (mark : Marked T D.c D.p x) :
    ∃ y, D.Item univ y ∧ ∀ i, y i ≤ x i := by
  obtain ⟨u, ker, proj⟩ := couple.up (realGain x) (by
    rw [real_image, mark.1.1.2.2.1]
    ext
    simp [realGain])
  obtain ⟨v,hv,close⟩ := round_kernel D.tu D.full u ker
  have eq : v ∘ D.π = x := by
    funext i
    have he : u (D.π i) = (x i : ℝ) := congrFun proj i
    have h := close (D.π i)
    rw [he] at h
    have h' : |x i - v (D.π i)| < 1 := by exact_mod_cast h
    rw [abs_lt] at h'
    simp only [Function.comp_apply]
    omega
  have work : D.Work univ v := by
    refine ⟨hv, fun _ h ↦ (h (mem_univ _)).elim, fun i ↦ ?_⟩
    change 0 ≤ (v ∘ D.π) i
    rw [eq]
    rcases mark.1.1.2.1 i with h|h <;> simp [h]
  obtain ⟨y,hy,le⟩ := Crossing.marked_item work (by simpa [Arena.val, eq] using mark.2)
  exact ⟨y,hy,fun i ↦ (le i).2.trans_eq (congrFun eq i)⟩

theorem packing (couple : Coupled T D.E D.π) (bound : Packed (D.Item univ) b) :
    Packed (Marked T D.c D.p) b := by
  intro I _ f w good nn load
  choose g hg le using fun i ↦ item (D := D) couple (good i)
  exact bound g w hg nn (fun a ↦ (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast le i a) (nn i)).trans (load a))

end GroupOptimization.DeltaModularIP.Shared.Packing.Reorientation

end

/-! # Reorienting a coupled system without changing its trace coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Reorientation

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open SignedCopies

variable {N n h e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {s : Fin n → ℤ}

theorem signed_rows (full : LinearIndependent ℚ (overQ E).row) (hs : ∀ i, |s i| = 1) :
    LinearIndependent ℚ (overQ (orient E s)).row := by
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  apply full g
  funext i
  have he := congrFun hg i
  have nz : (s i : ℚ) ≠ 0 := by exact_mod_cast abs_ne_zero.mp (by rw [hs]; decide)
  apply mul_right_cancel₀ nz
  simpa [Finset.sum_apply, overQ, orient, ← mul_assoc, ← Finset.sum_mul] using he

theorem real_sign (E : Matrix (Fin e) (Fin n) ℤ) (s : Fin n → ℤ) (w : Fin n → ℝ) :
    realMatrix (orient E s) *ᵥ w = realMatrix E *ᵥ (realGain s * w) := by
  ext i
  simp [realMatrix, realGain, orient, Matrix.mulVec, dotProduct, mul_assoc]

theorem invol (hs : ∀ i, |s i| = 1) (w : Fin n → ℝ) :
    realGain s * (realGain s * w) = w := by
  funext i
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with h|h <;> simp [realGain,h]

theorem twist (couple : Coupled T E π) (hs : ∀ i, |s i| = 1) :
    Coupled (orient T (s ∘ π)) (orient E s) π := by
  refine ⟨orient_tu couple.tu hs, signed_rows couple.full hs, couple.embedding, ?_, ?_, ?_⟩
  · intro u hu
    rw [real_sign] at hu ⊢
    exact couple.down _ hu
  · intro x hx
    rw [real_sign] at hx
    obtain ⟨u, hu, proj⟩ := couple.up _ hx
    refine ⟨realGain s * u, ?_, ?_⟩
    · rw [real_sign, invol hs, hu]
    · change realGain (s ∘ π) * (u ∘ π) = x
      rw [proj, invol (s := s ∘ π) (fun i ↦ hs (π i))]
  · intro u hu eq
    rw [real_sign] at hu
    have vanish : realGain s * u = 0 := couple.faithful _ hu (by
      change realGain (s ∘ π) * (u ∘ π) = 0
      rw [eq, mul_zero])
    rw [← invol hs u, vanish, mul_zero]

theorem interior {d g : ℕ} {z : Fin N → ℤ} (bz : ∀ i, z i = 0 ∨ z i = 1)
    (hs : ∀ i, |s i| = 1) (proj : s ∘ π = around z)
    (near : Near T E π z d g) :
    ∃ y, realMatrix (orient E s) *ᵥ y = 0 ∧
      (∀ i, 1 / ((2*d.factorial : ℕ) : ℝ) ≤ y (π i) ∧ y (π i) ≤ 1) ∧
      ∀ a, |y a| ≤ ((1+g : ℕ) : ℝ) := by
  obtain ⟨u, hu, face, bound⟩ := near
  refine ⟨realGain s * u, by rw [real_sign, invol hs, hu], ?_, ?_⟩
  · intro i
    have le := face.2.1 i (mem_univ i)
    have he : s (π i) = around z i := congrFun proj i
    have hf : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
    have half : (1 : ℝ) / (2*d.factorial) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have pos : (0 : ℝ) ≤ (d.factorial : ℝ)⁻¹ := by positivity
    rcases bz i with h|h <;> simp [realGain, he, around, h] at le half ⊢ <;> constructor <;> linarith
  · intro a
    have ha : |(s a : ℝ)| = 1 := by exact_mod_cast hs a
    simpa [realGain, abs_mul, ha] using bound a

end GroupOptimization.DeltaModularIP.Shared.Packing.Reorientation

end

/-!
# Split positions for the graphic table problem

The unnumbered lane is shared by all low transfers. Each high
transfer has a choice of numbered lanes. The endpoints of an arc lie in a
single slot and may coincide to encode the zero transfer.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

abbrev Channel (I : Type) (k : ℕ) := I × Option (Fin (k+1)) × Fin 3

structure Network {I G : Type} [AddCommGroup G] {a : ℕ}
    (P : Tables I a G) (k : ℕ) (A : Type) where
  slot : A → I
  lane : A → Option (Fin (k+1))
  src : A → Fin 3
  dst : A → Fin 3
  tag : A → Tag G
  allow : ∀ e, (P.entry (slot e)).allow (root (src e) (dst e)) (tag e)
  low : ∀ e, lane e = none ↔ root (src e) (dst e) ∉ (P.entry (slot e)).high

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} (N : Network P k A)

def channels (D : Graph v a) : Channels (Channel I k) (Option (Fin v)) A where
  first e := (N.slot e, N.lane e, N.src e)
  last e := (N.slot e, N.lane e, N.dst e)
  vertex c := endpoint D (P.slot c.1) c.2.2

def transfers (S : Finset A) (i : I) : Transfer :=
  ∑ e ∈ S.filter (fun e ↦ N.slot e = i), root (N.src e) (N.dst e)

def totals (S : Finset A) (i : I) : Tag G :=
  ∑ e ∈ S.filter (fun e ↦ N.slot e = i), N.tag e

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

end

/-!
# Presenting all tags in a packing by a finite network

We need arcs only for the given finite family. A zero trace uses
coincident endpoints. Each high arc is available on every numbered
lane, so one number avoiding the deletion set works for all of them.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A}

theorem as_root {T : TransferTable G} {t : Transfer} {b : Tag G} (ok : T.allow t b) :
    ∃ j l, t = root j l := by
  by_cases h : t = 0
  · exact ⟨0, 0, by funext j; simp [h, root]⟩
  obtain ⟨j,l,_,e⟩ := tiny_root (T.small _ _ ok) (T.balanced _ _ ok) h
  exact ⟨j,l,e⟩

def Represents (N : Network P k A) (z : Fin a → ℤ) (τ : I → Tag G) : Prop :=
  ∀ j : Fin (k+1), ∃ f : I → A, ∀ i, N.slot (f i) = i ∧
    root (N.src (f i)) (N.dst (f i)) = P.read z i ∧ N.tag (f i) = τ i ∧
      (N.lane (f i) = none ∨ N.lane (f i) = some j)

theorem present {H : Type} (k : ℕ) (z : H → Fin a → ℤ) (τ : H → I → Tag G)
    (ok : ∀ h i, (P.entry i).allow (P.read (z h) i) (τ h i)) :
    ∃ N : Network P k (H × I × Fin (k+1)), ∀ h, Represents N (z h) (τ h) := by
  choose s d eq using fun h i ↦ as_root (ok h i)
  let N : Network P k (H × I × Fin (k+1)) := {
    slot := fun e ↦ e.2.1
    lane := fun e ↦ if P.read (z e.1) e.2.1 ∈ (P.entry e.2.1).high then some e.2.2 else none
    src := fun e ↦ s e.1 e.2.1
    dst := fun e ↦ d e.1 e.2.1
    tag := fun e ↦ τ e.1 e.2.1
    allow := fun e ↦ by rw [← eq]; exact ok _ _
    low := fun e ↦ by rw [← eq]; split <;> rename_i h <;> simp [h]
  }
  refine ⟨N, fun h j ↦ ⟨fun i ↦ (h,i,j), fun i ↦ ⟨rfl, (eq h i).symm, rfl, ?_⟩⟩⟩
  simp only [N]
  split <;> simp

theorem free_lane (X : Finset (Channel I k)) (small : X.card ≤ k) :
    ∃ j : Fin (k+1), ∀ c ∈ X, c.2.1 ≠ some j := by
  by_contra! cover
  have sub : (univ.image (some : Fin (k+1) → Option _)) ⊆ X.image (fun c ↦ c.2.1) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, eq⟩ := cover j
    exact mem_image.mpr ⟨c,hc,eq⟩
  have h := (card_le_card sub).trans (card_image_le.trans small)
  rw [card_image_of_injective _ (fun _ _ e ↦ Option.some.inj e), card_univ, Fintype.card_fin] at h
  omega

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

end

/-!
# Combining the arcs in one lane

Injectivity on both sides makes every partial sum of the transfers
ternary. This permits repeated addition under the local table rule.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes.Realization

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A} {S : Finset A}

private theorem once {f : A → Fin 3} (inj : Set.InjOn f S) (j : Fin 3) :
    0 ≤ (∑ e ∈ S, if j = f e then (1 : ℤ) else 0) ∧
      (∑ e ∈ S, if j = f e then (1 : ℤ) else 0) ≤ 1 := by
  have size : (S.filter (fun e ↦ j = f e)).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he d hd
    obtain ⟨se, eq⟩ := mem_filter.mp he
    obtain ⟨sd, eq'⟩ := mem_filter.mp hd
    exact inj se sd (eq.symm.trans eq')
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast size⟩

theorem tiny_sum {src dst : A → Fin 3} (left : Set.InjOn src S) (right : Set.InjOn dst S) :
    Tiny (∑ e ∈ S, root (src e) (dst e)) := by
  intro j
  rw [Finset.sum_apply]
  simp only [root, sum_sub_distrib]
  have := once left j
  have := once right j
  rw [abs_le]
  omega

theorem allow_sum {T : TransferTable G} {src dst : A → Fin 3} {tag : A → Tag G}
    (left : Set.InjOn src S) (right : Set.InjOn dst S)
    (allow : ∀ e ∈ S, T.allow (root (src e) (dst e)) (tag e)) :
    T.allow (∑ e ∈ S, root (src e) (dst e)) (∑ e ∈ S, tag e) := by
  induction S using Finset.induction_on with
  | empty => simpa using T.zero
  | @insert e S he ih =>
    have sub : S ⊆ insert e S := subset_insert _ _
    have rest := ih (left.mono sub) (right.mono sub) (fun d hd ↦ allow d (sub hd))
    have tiny := tiny_sum left right
    rw [sum_insert he] at tiny
    rw [sum_insert he, sum_insert he]
    exact T.add _ _ _ _ (allow e (mem_insert_self _ _)) rest tiny

theorem per_lane (h : (channels N D).Valid S) (i : I) (l : Option (Fin (k+1))) (L : Finset A)
    (rows : ∀ e ∈ L, e ∈ S ∧ N.slot e = i ∧ N.lane e = l) :
    (P.entry i).allow (∑ e ∈ L, root (N.src e) (N.dst e)) (∑ e ∈ L, N.tag e) := by
  apply allow_sum
  · intro e he d hd eq
    obtain ⟨se, ie, le⟩ := rows e he
    obtain ⟨sd, id, ld⟩ := rows d hd
    exact h.1 se sd (by simp [channels, ie, le, id, ld, eq])
  · intro e he d hd eq
    obtain ⟨se, ie, le⟩ := rows e he
    obtain ⟨sd, id, ld⟩ := rows d hd
    exact h.2.1 se sd (by simp [channels, ie, le, id, ld, eq])
  intro e he
  rw [← (rows e he).2.1]
  exact N.allow e

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes.Realization

end

/-!
# Requesting the sum of all lanes at a slot

Combine the arcs within each lane first. Each numbered lane has total
transfer in the high subgroup, leaving at most the unnumbered lane
outside. Thus the short-family request lemma applies with k+2 terms.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes.Realization

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A} {S : Finset A}

private theorem combine {L : Type} [Fintype L] {q : ℕ} {T : TransferTable G}
    (f : L → Transfer) (b : L → Tag G) (size : Fintype.card L ≤ q)
    (ok : ∀ j, T.allow (f j) (b j))
    (one : ∀ i j, i ≠ j → f i ∉ T.high → f j ∈ T.high) :
    T.Request q (∑ j, f j) (∑ j, b j) := by
  let e := (Fintype.equivFin L).symm
  rw [← e.sum_comp f, ← e.sum_comp b]
  exact MatrixTables.request size (fun i ↦ ok (e i))
    (fun i j ne ↦ one _ _ (e.injective.ne ne))

theorem requests {q : ℕ} (h : (channels N D).Valid S) (size : k + 2 ≤ q) (i : I) :
    (P.entry i).Request q (transfers N S i) (totals N S i) := by
  let R := S.filter fun e ↦ N.slot e = i
  let lane (l) := R.filter fun e ↦ N.lane e = l
  let f (l) := ∑ e ∈ lane l, root (N.src e) (N.dst e)
  let b (l) := ∑ e ∈ lane l, N.tag e
  have rows (l) (e) (he : e ∈ lane l) : e ∈ S ∧ N.slot e = i ∧ N.lane e = l := by
    obtain ⟨hr, eq⟩ := mem_filter.mp he
    obtain ⟨hs, slot⟩ := mem_filter.mp hr
    exact ⟨hs, slot, eq⟩
  have ok (l) : (P.entry i).allow (f l) (b l) := per_lane h i l _ (rows l)
  have hi (l) (ne : l ≠ none) : f l ∈ (P.entry i).high := by
    refine (P.entry i).high.sum_mem ?_
    intro e he
    obtain ⟨_, slot, eq⟩ := rows l e he
    rw [← slot]
    exact by_contra fun low ↦ ne (eq.symm.trans ((N.low e).mpr low))
  have count : Fintype.card (Option (Fin (k+1))) ≤ q := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact size
  have result := combine f b count ok fun l r different low ↦
    hi r (fun z ↦ low (hi l (fun u ↦ different (u.trans z.symm))))
  unfold f b lane at result
  rw [sum_fiberwise, sum_fiberwise] at result
  exact result

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes.Realization

end

/-! # Simultaneous realization of arc transfers

A sum of transfers fitting an individual slot still fits it, because
the trace is additive. To realize these sums together, copy each
coordinate from the witness at the unique slot using it.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

open Finset Assembly GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k : ℕ} {P : Tables I a G}

private theorem fits (N : Network P k A) (S : Finset A) (i : I) :
    P.Fits i (transfers N S i) := by
  unfold transfers
  generalize he : S.filter (fun e ↦ N.slot e = i) = U
  have same : ∀ e ∈ U, N.slot e = i := by
    rw [← he]
    exact fun e h ↦ (mem_filter.mp h).2
  clear he
  induction U using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0, Hub.slot_zero _⟩
  | @insert e U ne ih =>
    obtain ⟨x, hx⟩ := ih (fun f hf ↦ same f (mem_insert_of_mem hf))
    have fit := P.fits _ _ _ (N.allow e)
    rw [same e (mem_insert_self ..)] at fit
    obtain ⟨y, hy⟩ := fit
    refine ⟨y + x, ?_⟩
    rw [sum_insert ne, ← hy, ← hx, Slots.read, Hub.slot_add]
    rfl

theorem realize_readings (N : Network P k A) (S : Finset A) :
    ∃ z, P.read z = transfers N S := by
  choose owner belongs using P.cover
  choose w hw using fits N S
  let z := fun l ↦ w (owner l) l
  have eq (i l) (hl : l ∈ (P.slot i).uses) : z l = w i l := by
    have he : owner l = i := by
      by_contra hn
      exact Set.disjoint_left.mp (P.apart _ _ hn) (belongs l) hl
    simp [z, he]
  refine ⟨z, funext fun i ↦ ?_⟩
  rw [← hw i]
  unfold Slots.read
  cases hs : P.slot i with
  | empty => rfl
  | single l => simp [Slot.trace, eq i l (by simp [hs, Slot.uses])]
  | triple f =>
    have he (p) := eq i (f p) (by rw [hs]; exact Set.mem_range_self p)
    simp [Slot.trace, he]

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

/-! # Testing lane balance by vertex potentials

The contribution of an arc to the net transfer is the difference
between its two endpoint potentials. Thus balance of a set of arcs
is exactly the graphic kernel condition on its assembled word.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] [Fintype I] {a k v : ℕ}
    {P : Tables I a G} (N : Network P k A) {D : Graph v a}

/-- The incidence identity uses only the geometry of the slots.
Apply it to ports on these slots allowing just the zero transfer. -/
private theorem balance (hs : P.Shape (.graphic v D)) (z : Fin a → ℤ) :
    Kernel (.graphic v D) z ↔ ∀ φ, net (fun i ↦ endpoint D (P.slot i)) (P.read z) φ = 0 := by
  let Q : Ports I a 1 := ⟨P.slot, fun _ _ ↦ 0, fun _ t ↦ t = 0⟩
  have impossible (x) (hx : Q.Feasible (.graphic v D) x) : False := by
    obtain ⟨i, ne⟩ := hx.2.2
    exact ne (hx.2.1 i)
  have valid : Q.Valid (.graphic v D) 0 (fun _ ↦ False) := by
    refine ⟨hs, P.distinct, P.apart, P.cover, fun _ ↦ rfl, ?_, ?_,
      fun _ h ↦ h.elim, fun x hx ↦ (impossible x hx).elim, ?_⟩
    · intro _ s t h g
      exact (congrArg₂ (· + ·) (show s = 0 from h) (show t = 0 from g)).trans (add_zero _)
    · intro i t h
      exact ⟨0, (Hub.slot_zero (P.slot i)).trans (show t = 0 from h).symm⟩
    intro m x hx _
    by_contra! h
    exact impossible _ (hx ⟨0, h⟩)
  exact GraphPorts.balance valid z

private theorem net_transfers (S : Finset A) (φ : Option (Fin v) → ℤ) :
    net (fun i ↦ endpoint D (P.slot i)) (transfers N S) φ =
      (∑ e ∈ S, φ ((channels N D).vertex ((channels N D).first e))) -
        ∑ e ∈ S, φ ((channels N D).vertex ((channels N D).last e)) := by
  have eq : transfers N S = ∑ e ∈ S, single (N.slot e) (root (N.src e) (N.dst e)) := by
    funext i
    simp [transfers, sum_filter, Finset.sum_apply, single]
  rw [eq, net_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ ↦ net_single _ _ _ _

theorem kernel_iff (hs : P.Shape (.graphic v D)) (S : Finset A) :
    (∀ φ : Option (Fin v) → ℤ,
      (∑ e ∈ S, φ ((channels N D).vertex ((channels N D).first e))) =
        ∑ e ∈ S, φ ((channels N D).vertex ((channels N D).last e))) ↔
    ∃ z, Kernel (.graphic v D) z ∧ P.read z = transfers N S := by
  constructor
  · intro h
    obtain ⟨z, eq⟩ := realize_readings N S
    refine ⟨z, (balance hs z).mpr (fun φ ↦ ?_), eq⟩
    rw [eq, net_transfers, sub_eq_zero]
    exact h φ
  rintro ⟨z, ker, eq⟩ φ
  have test := (balance hs z).mp ker φ
  rwa [eq, net_transfers, sub_eq_zero] at test

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

/-!
# Realizing a balanced matching in a graphic table

The channel balance gives the kernel vector. The two injectivity
conditions make each of its slot readings an admissible request
with exactly the tag sum of the selected arcs.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

open Assembly StarRefinement

theorem realize_matching {G I A : Type} [AddCommGroup G] [Fintype I] {a k v : ℕ}
    {P : Tables I a G} {D : Graph v a} {N : Network P k A} {S : Finset A}
    (hs : P.Shape (.graphic v D)) (h : (channels N D).Valid S) :
    ∃ z, Kernel (.graphic v D) z ∧ P.read z = transfers N S ∧
      ∀ i, (P.entry i).Request (3*(k+1)) (P.read z i) (totals N S i) := by
  obtain ⟨z, ker, eq⟩ := (kernel_iff N hs S).mp h.2.2
  refine ⟨z, ker, eq, ?_⟩
  rw [eq]
  exact Realization.requests h (by omega)

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

/-! # Rounding the weighted perturbation of a centre

Subtract a fraction 1/d of the total weighted lift. Its original
coordinates have load at most one, so the remaining point lies in the
unit interval there. Every coordinate of the rounded point differs
from the negative scaled total by at most C + 1.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OppositeSupply

open Matrix Finset Gain

variable {N n e d C k m : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}
  {σ : Fin 3 → Fin n} {t : Transfer}

theorem round_center (hd : 0 < d) (center : D.Center d C) (disj : Disjoint R B)
    {I : Type} [Fintype I] (f : I → Fin n → ℤ) (w : I → ℝ)
    (work : ∀ i, D.Work R (f i)) (trace : ∀ i, f i ∘ σ = t) (nn : ∀ i, 0 ≤ w i)
    (load : ∀ a, ∑ i, w i * (f i (D.π a) : ℝ) ≤ 1) :
    ∃ u : Fin n → ℤ, D.E *ᵥ u = 0 ∧ (∀ a, 0 ≤ u (D.π a) ∧ u (D.π a) ≤ 1) ∧
      (∀ j, |(u (σ j) : ℝ) + ((∑ i, w i) / d) * (t j : ℝ)| ≤ (C : ℝ) + 1) ∧
      ∀ a ∈ B, |(u a : ℝ)| ≤ (C : ℝ) + 1 := by
  obtain ⟨h, hk, margin, cap⟩ := center
  let v := ∑ i, w i • realGain (f i)
  have val (a) : v a = ∑ i, w i * (f i a : ℝ) := by
    simp [v, Finset.sum_apply, realGain]
  have vk : realMatrix D.E *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sum]
    apply sum_eq_zero
    intro i _
    rw [mulVec_smul, real_image, (work i).ker]
    ext
    simp [realGain]
  let x := h - (1 / (d : ℝ)) • v
  have ker : realMatrix D.E *ᵥ x = 0 := by
    unfold x
    rw [mulVec_sub, hk, mulVec_smul, vk, smul_zero, sub_zero]
  obtain ⟨u, hu, close⟩ := round_kernel D.tu D.full x ker
  have bound (a) : |(u a : ℝ) + 1 / (d : ℝ) * v a| ≤ (C : ℝ) + 1 := by
    have dist := abs_lt.mp (close a)
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at dist
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (cap a)]
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · intro a
    have low : 0 ≤ v (D.π a) := by
      rw [val]
      exact sum_nonneg fun i _ ↦ mul_nonneg (nn i) (by exact_mod_cast (work i).pos a)
    have up : v (D.π a) ≤ 1 := by rw [val]; exact load a
    have pos : 0 ≤ 1 / (d : ℝ) := by positivity
    have dist := abs_lt.mp (close (D.π a))
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at dist
    have lower : -1 < (u (D.π a) : ℝ) := by
      linarith [(margin a).1, mul_le_mul_of_nonneg_left up pos]
    have upper : (u (D.π a) : ℝ) < 2 := by
      linarith [(margin a).2, mul_nonneg pos low]
    have l : -1 < u (D.π a) := by exact_mod_cast lower
    have r : u (D.π a) < 2 := by exact_mod_cast upper
    omega
  · intro j
    have eq : v (σ j) = (∑ i, w i) * (t j : ℝ) := by
      rw [val, sum_mul]
      exact sum_congr rfl fun i _ ↦ by rw [show f i (σ j) = t j from congrFun (trace i) j]
    have le := bound (σ j)
    rw [eq, ← mul_assoc, one_div, inv_mul_eq_div] at le
    exact le
  intro a ha
  have zero : v a = 0 := by
    rw [val]
    exact sum_eq_zero fun i _ ↦ by
      rw [(work i).on a (fun hr ↦ disjoint_left.mp disj hr ha), Int.cast_zero, mul_zero]
  simpa [zero] using bound a

end GroupOptimization.DeltaModularIP.Shared.Packing.OppositeSupply

/-! # Keeping the opposite atoms of value zero

An opposite atom avoiding the boundary lies in the region because it
touches a fixed interior trace coordinate. The regional cap bounds the
number of such atoms lost by imposing the value-zero condition.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OppositeSupply

open Matrix Finset Gain

variable {N n e d C k m : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}
  {σ : Fin 3 → Fin n} {t : Transfer}

private theorem subload {m : ℕ} (f : Fin m → Fin n → ℤ)
    (nn : ∀ i a, 0 ≤ f i (D.π a)) (load : ∀ a, ∑ i, f i (D.π a) ≤ 1)
    (S : Finset (Fin m)) (a : Fin N) :
    ∑ i, f ((S.orderIsoOfFin rfl i).val) (D.π a) ≤ 1 := by
  let e := S.orderIsoOfFin rfl
  calc
    _ = ∑ i ∈ S.attach, f i.val (D.π a) :=
      Fintype.sum_equiv e.toEquiv (fun i ↦ f (e i).val (D.π a))
        (fun j ↦ f j.val (D.π a)) fun _ ↦ rfl
    _ = ∑ i ∈ S, f i (D.π a) := sum_attach S (fun j ↦ f j (D.π a))
    _ ≤ ∑ i, f i (D.π a) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ ↦ nn i a)
    _ ≤ 1 := load a

theorem extract (sealed : D.Seal R B) (cap : D.Cap R k)
    (inside : ∃ j, σ j ∈ R ∧ t j ≠ 0) (f : Fin m → Fin n → ℤ)
    (atoms : ∀ i, Atom D.E (f i)) (nn : ∀ i a, 0 ≤ f i (D.π a))
    (load : ∀ a, ∑ i, f i (D.π a) ≤ 1) :
    ∃ (l : ℕ) (g : Fin l → Fin n → ℤ),
      (∀ i, D.Work R (g i) ∧ Atom D.E (g i) ∧ g i ∘ σ = -t ∧ D.val (g i) = 0) ∧
      (∀ a, ∑ i, g i (D.π a) ≤ 1) ∧ (opposite f σ B t).card ≤ k + l := by
  let S := opposite f σ B t
  have good (i) (hi : i ∈ S) : D.Work R (f i) ∧ f i ∘ σ = -t := by
    obtain ⟨_, tr, off⟩ := mem_filter.mp hi
    refine ⟨⟨(atoms i).ker, ?_, nn i⟩, tr⟩
    rcases sealed.2 _ (atoms i) off with left | right
    · exact left
    obtain ⟨j, hj, nz⟩ := inside
    have eq : f i (σ j) = -t j := congrFun tr j
    rw [right _ (by simpa using hj)] at eq
    exact (nz (neg_eq_zero.mp eq.symm)).elim
  let quiet (i) := D.val (f i) = 0
  let A := S.filter quiet
  let U := S.filter (fun i ↦ ¬ quiet i)
  have active : U.card ≤ k := by
    apply cap _ (fun i ↦ f (U.orderIsoOfFin rfl i).val) _ (subload f nn load U)
    intro i
    obtain ⟨mem, nz⟩ := mem_filter.mp (U.orderIsoOfFin rfl i).property
    exact ⟨(good _ mem).1, nz⟩
  refine ⟨A.card, fun i ↦ f (A.orderIsoOfFin rfl i).val, ?_, subload f nn load A, ?_⟩
  · intro i
    obtain ⟨mem, zero⟩ := mem_filter.mp (A.orderIsoOfFin rfl i).property
    exact ⟨(good _ mem).1, atoms _, (good _ mem).2, zero⟩
  have total : A.card + U.card = S.card := card_filter_add_card_filter_not quiet
  change S.card ≤ k + A.card
  omega

end GroupOptimization.DeltaModularIP.Shared.Packing.OppositeSupply

/-! # Producing opposite atoms of value zero

Round the perturbation in the full kernel before splitting into
conformal atoms. Count opposite traces avoiding the boundary and keep
the atoms of value zero, preserving the unit load on original positions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain OppositeSupply

/-- Large weight with one common nonzero trace yields many
disjoint solutions with the opposite trace inside the same region.
The value of each of them is zero. -/
theorem oppositeSupply :
    open Matrix in
    ∀ {N n e d C k : ℕ} (D : Arena N n e) (R B : Finset (Fin n)),
      0 < d → D.Center d C → D.Seal R B → D.Cap R k →
      ∀ (σ : Fin 3 → Fin n) (t : Transfer), D.Balanced σ → Root t →
      ∀ {I : Type} [Fintype I] (f : I → Fin n → ℤ) (w : I → ℝ),
        (∀ i, D.Work R (f i)) → (∀ i, f i ∘ σ = t) → (∀ i, 0 ≤ w i) →
        (∀ a, ∑ i, w i * (f i (D.π a) : ℝ) ≤ 1) →
        ∃ (m : ℕ) (g : Fin m → Fin n → ℤ),
          (∀ i, D.Work R (g i) ∧ Atom D.E (g i) ∧ g i ∘ σ = -t ∧ D.val (g i) = 0) ∧
          (∀ a, ∑ i, g i (D.π a) ≤ 1) ∧
          (∑ i, w i) ≤ (d : ℝ) * (((B.card : ℝ) + 2) * (C + 1) + k + m) := by
  intro N n e d C k D R B hd center sealed cap σ t balanced root I _ f w work trace nn load
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp, ?_⟩
    rw [sum_eq_zero (f := w) (fun i _ ↦ (empty.false i).elim)]
    positivity
  | inr nonempty =>
    obtain ⟨i⟩ := nonempty
    obtain ⟨p, _, hp, _⟩ := root.positions
    have inside : σ p ∈ R := by
      by_contra off
      have eq : f i (σ p) = t p := congrFun (trace i) p
      exact zero_ne_one (((work i).on _ off).symm.trans (eq.trans hp))
    obtain ⟨u, ker, bits, close, boundary⟩ :=
      round_center hd center sealed.1 f w work trace nn load
    obtain ⟨m, a, atoms, total, mass, fit⟩ := atomization D.E D.tu u ker
    have pos (j b) : 0 ≤ a j (D.π b) := by
      simpa [min_eq_left (bits b).1] using (fit j (D.π b)).1
    have unit (b) : ∑ j, a j (D.π b) ≤ 1 := (total _).trans_le (bits b).2
    obtain ⟨l, g, good, bound, size⟩ := extract (t := t) sealed cap
      ⟨p, inside, by simp [hp]⟩ a atoms pos unit
    refine ⟨l, g, good, bound, ?_⟩
    have count := rootCount a σ B t ((C : ℝ) + 1) ((∑ i, w i) / d) root
      (by positivity) (fun j r ↦ (atoms j).unit (σ r))
      (fun j ↦ balanced _ (atoms j).ker)
      (fun b ↦ by rw [mass, total])
      (fun j ↦ by rw [total]; exact close j)
      (fun b hb ↦ by rw [mass, Int.cast_abs]; exact boundary b hb)
    have le : ((opposite a σ B t).card : ℝ) ≤ (k : ℝ) + l := by exact_mod_cast size
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (d : ℝ))]
    linarith

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Pairing equal vertex multiplicities

Testing with point indicators gives equipotent fibers, even if the
vertex type is infinite. The resulting bijection specifies which
first channel should follow each last channel.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

private theorem pairing {I : Type} [Fintype I] (f g : I → V)
    (bal : ∀ φ : V → ℤ, (∑ i, φ (f i)) = ∑ i, φ (g i)) :
    ∃ τ : I ≃ I, ∀ i, f i = g (τ i) := by
  have counts (v : V) : Fintype.card {i // f i = v} = Fintype.card {i // g i = v} := by
    have eq := bal (fun x ↦ if x = v then 1 else 0)
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [← sum_filter] using eq
  let e (v : V) := Fintype.equivOfCardEq (counts v)
  let τ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨τ, fun i ↦ (e (f i) ⟨i, rfl⟩).property.symm⟩

theorem Valid.pair {P : Channels C V A} {S : Finset A} (h : P.Valid S) :
    ∃ τ : S ≃ S, ∀ i : S, P.vertex (P.last i.val) = P.vertex (P.first (τ i).val) := by
  apply pairing (fun i : S ↦ P.vertex (P.last i.val)) (fun i : S ↦ P.vertex (P.first i.val))
  intro φ
  rw [sum_coe_sort S (fun a ↦ φ (P.vertex (P.last a))),
    sum_coe_sort S (fun a ↦ φ (P.vertex (P.first a)))]
  exact (h.2.2 φ).symm

/-- An indexed family of arcs with distinct tails and successor
permutation is a packing at the level of total gains. -/
theorem indexed {E I : Type} [Fintype I] [Fintype V] {D : GainMultidigraph V E H}
    (f : I → E) (τ : I ≃ I) (distinct : Function.Injective (D.tail ∘ f))
    (next : ∀ i, D.head (f i) = D.tail (f (τ i))) :
    ∃ Z : CyclePacking D, Z.totalGain = ∑ i, D.gain (f i) := by
  have inj : Function.Injective f := distinct.of_comp
  let S := univ.image f
  have tails : Set.InjOn D.tail S := by
    intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact congrArg f (distinct eq)
  have heads : Set.InjOn D.head S := by
    intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rw [next, next] at eq
    exact congrArg f (τ.injective (distinct eq))
  have same : S.image D.tail = S.image D.head := by
    unfold S
    rw [image_image, image_image]
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨τ.symm i, mem_univ _, by simp [next]⟩
    intro hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨τ i, mem_univ _, (next i).symm⟩
  obtain ⟨Z, gain⟩ := spectrum_of_balanced_arcs (D := D) S tails heads same
  exact ⟨Z, gain.trans (sum_image inj.injOn)⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.Channels

end

/-!
# Routing a valid matching outside a deleted set

After each original arc insert the return arc given by the vertex
pairing. The successor permutation alternates between the two kinds
of arcs. The new arcs add no gain and visit no additional channels.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

variable {P : Channels C V A} {S : Finset A}

private theorem distinct (h : P.Valid S) :
    Function.Injective (Sum.elim (fun a : S ↦ Sum.inl (P.first a.val))
      (fun a : S ↦ Sum.inr (P.last a.val))) := by
  rintro (a | a) (b | b) eq <;> simp at eq ⊢
  · exact Subtype.ext (h.1 a.property b.property eq)
  exact Subtype.ext (h.2.1 a.property b.property eq)

theorem Valid.route [Fintype C] (h : P.Valid S) (tag : A → H) (X : Finset (C ⊕ C))
    (avoid : ∀ i ∈ S, P.first i ∉ X.image forget ∧ P.last i ∉ X.image forget) :
    ∃ Z : CyclePacking ((P.graph tag).deleteVerts X), Z.totalGain = ∑ i ∈ S, tag i := by
  obtain ⟨τ, pair⟩ := h.pair
  have left (i : S) : Sum.inl (P.first i.val) ∉ X :=
    fun hx ↦ (avoid i.val i.property).1 (mem_image.mpr ⟨_, hx, rfl⟩)
  have right (i : S) : Sum.inr (P.last i.val) ∉ X :=
    fun hx ↦ (avoid i.val i.property).2 (mem_image.mpr ⟨_, hx, rfl⟩)
  let back (i : S) : P.Link := ⟨(P.last i.val, P.first (τ i).val), pair i⟩
  let D := P.graph tag
  let R := D.deleteVerts X
  let f : S ⊕ S → {e // D.tail e ∉ X ∧ D.head e ∉ X} := Sum.elim
    (fun i ↦ ⟨Sum.inl i.val, left i, right i⟩)
    (fun i ↦ ⟨Sum.inr (back i), right i, left (τ i)⟩)
  let next := (Equiv.sumComm S S).trans (Equiv.sumCongr τ (Equiv.refl S))
  have inj : Function.Injective (R.tail ∘ f) := by
    intro i j eq
    apply distinct h
    have read (k) : (R.tail (f k)).val =
        Sum.elim (fun a : S ↦ Sum.inl (P.first a.val)) (fun a : S ↦ Sum.inr (P.last a.val)) k :=
      by cases k <;> rfl
    rw [← read, ← read]
    exact congrArg Subtype.val eq
  have succ (i) : R.head (f i) = R.tail (f (next i)) := by cases i <;> rfl
  obtain ⟨Z, gain⟩ := indexed (D := R) f next inj succ
  refine ⟨Z, gain.trans ?_⟩
  rw [Fintype.sum_sum_type]
  change (∑ i : S, tag i.val) + (∑ _ : S, (0 : H)) = _
  rw [sum_const_zero, add_zero, sum_coe_sort]

end GroupOptimization.DeltaModularIP.Shared.Packing.Channels

end

/-!
# Projecting packings to balanced matchings

Vertex-disjointness ensures injectivity of both channel maps on
the original arcs of the packing. Summing vertex potentials cancels
around each cycle and the return arcs contribute no difference.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

open GroupConstrainedIP.Decoding

omit [AddCommGroup H] in
private theorem potentials {E : Type} [DecidableEq E] {D : GainMultidigraph V E H} (Z : CyclePacking D)
    (φ : V → ℤ) :
    ∑ i ∈ Packed.selected Z, φ (D.tail i) = ∑ i ∈ Packed.selected Z, φ (D.head i) := by
  rw [Packed.unroll, Packed.unroll, Toll.uses]
  induction Z.cycles with
  | nil => rfl
  | cons C cs ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
      List.sum_append, ih]
    have h := follows_vertices C.follows
    rw [C.closed] at h
    have eq := congrArg (fun l ↦ (List.map φ l).sum) h
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def] at eq
    omega

private theorem split_sum {B : Type} [AddCommMonoid B] (S : Finset (A ⊕ C))
    (f : A ⊕ C → B) :
    ∑ a ∈ S, f a = (∑ a ∈ S.toLeft, f (.inl a)) + ∑ c ∈ S.toRight, f (.inr c) := by
  have eq : S.toLeft.disjSum S.toRight = S := by
    ext x
    cases x <;> simp
  exact (congrArg (fun T ↦ ∑ a ∈ T, f a) eq.symm).trans (sum_disjSum _ _ _)

theorem decode {P : Channels C V A} {tag : A → H} (Z : CyclePacking (P.graph tag)) :
    ∃ S, P.Valid S ∧ ∑ a ∈ S, tag a = Z.totalGain := by
  refine ⟨(Packed.selected Z).toLeft, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb eq
    exact Sum.inl.inj (Packed.tails Z (mem_toLeft.mp ha) (mem_toLeft.mp hb)
      (congrArg Sum.inl eq))
  · intro a ha b hb eq
    exact Sum.inl.inj (Packed.heads Z (mem_toLeft.mp ha) (mem_toLeft.mp hb)
      (congrArg Sum.inr eq))
  · intro φ
    have eq := potentials Z (φ ∘ P.vertex ∘ forget)
    rw [split_sum (Packed.selected Z), split_sum (Packed.selected Z)] at eq
    have ret : (∑ e ∈ (Packed.selected Z).toRight, φ (P.vertex e.val.1)) =
        ∑ e ∈ (Packed.selected Z).toRight, φ (P.vertex e.val.2) :=
      sum_congr rfl fun e _ ↦ congrArg φ e.property
    simp only [Function.comp_apply, graph, Sum.elim_inl, Sum.elim_inr, forget, id_eq] at eq
    exact add_right_cancel (eq.trans (congrArg (_ + ·) ret.symm))
  · rw [← Packed.labels, split_sum (Packed.selected Z)]
    simp [graph]

end GroupOptimization.DeltaModularIP.Shared.Packing.Channels

end

/-!
# A bounded channel set meeting every marked balanced matching

The split graph satisfies the packing-gain implication by projection.
Forgetting the side of each deleted vertex cannot increase the bound.
A matching missing those channels would route through the remaining
graph with its full original gain.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open GainGraphs Finset

theorem balancedMatchings :
    ∀ q p : ℕ, p.Prime → ∃ k : ℕ,
      ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
        p.Coprime (Fintype.card G) →
        ∀ {C V A : Type} [Fintype C] [Fintype A] (P : Channels C V A) (tag : A → G × ZMod p),
          (∀ S, P.Valid S → (∑ a ∈ S, (tag a).1) = 0 → (∑ a ∈ S, (tag a).2) = 0) →
          ∃ X : Finset C, X.card ≤ k ∧ ∀ S, P.Valid S → (∑ a ∈ S, (tag a).2) ≠ 0 →
            ∃ a ∈ S, P.first a ∈ X ∨ P.last a ∈ X := by
  classical
  intro q p hp
  obtain ⟨k, hit⟩ := Gain.markedGraph q p hp
  refine ⟨k, ?_⟩
  intro G _ _ size cop C V A _ _ P tag rule
  have null (Z : CyclePacking (P.graph tag)) (zero : Z.totalGain.1 = 0) :
      Z.totalGain.2 = 0 := by
    obtain ⟨S, valid, gain⟩ := Channels.decode Z
    rw [← gain, Prod.fst_sum] at zero
    rw [← gain, Prod.snd_sum]
    exact rule S valid zero
  obtain ⟨X, bound, _, _, quiet⟩ := hit size cop (P.graph tag) null
  refine ⟨X.image Channels.forget, card_image_le.trans bound, ?_⟩
  intro S valid mark
  by_contra! avoid
  obtain ⟨Z, gain⟩ := valid.route tag X avoid
  have zero := quiet Z
  rw [gain, Prod.snd_sum] at zero
  exact mark zero

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # A transversal for marked lane matchings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A}

variable [Fintype I]

theorem total (N : Network P k A) (S : Finset A) :
    (∑ i, totals N S i) = ∑ e ∈ S, N.tag e := by
  simp_rw [totals, sum_filter]
  rw [sum_comm]
  simp

theorem preserve (shape : P.Shape (.graphic v D)) (test : P.Rule (.graphic v D) (3*(k+1)))
    {S : Finset A} (ok : (channels N D).Valid S) (zero : (∑ e ∈ S, (N.tag e).1) = 0) :
    (∑ e ∈ S, (N.tag e).2) = 0 := by
  obtain ⟨z, ker, _, req⟩ := realize_matching shape ok
  have eq := total N S
  rw [← Prod.fst_sum, ← eq, Prod.fst_sum] at zero
  rw [← Prod.snd_sum, ← eq, Prod.snd_sum]
  exact test z _ ker req zero

def Hits (N : Network P k A) (D : Graph v a) (p : ℕ) (X : Finset (Channel I k)) : Prop :=
  ∀ S, (channels N D).Valid S → ¬ (p : ℤ) ∣ (∑ e ∈ S, (N.tag e).2) →
    ∃ e ∈ S, (channels N D).first e ∈ X ∨ (channels N D).last e ∈ X

theorem deletion (q p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) → ∀ {I A : Type} [Fintype I] [Fintype A]
      {a v : ℕ} {P : Tables I a G} {D : Graph v a} (N : Network P k A),
      P.Shape (.graphic v D) → P.Rule (.graphic v D) (3*(k+1)) →
      ∃ X : Finset (Channel I k), X.card ≤ k ∧ Hits N D p X := by
  obtain ⟨k, cut⟩ := balancedMatchings q p hp
  refine ⟨k, ?_⟩
  intro G _ _ card cop I A _ _ a v P D N shape test
  let t (e) : G × ZMod p := ((N.tag e).1, (N.tag e).2)
  obtain ⟨X, bound, hit⟩ := cut card cop (channels N D) t (by
    intro S ok zero
    have val := preserve shape test ok zero
    change ∑ e ∈ S, ((N.tag e).2 : ZMod p) = 0
    rw [← Int.cast_sum, val, Int.cast_zero])
  refine ⟨X, bound, fun S ok mark ↦ hit S ok ?_⟩
  change ∑ e ∈ S, ((N.tag e).2 : ZMod p) ≠ 0
  rw [← Int.cast_sum, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact mark

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

end

/-!
# Each marked word uses a deleted channel at a low slot

Choose one arc per slot. Their sources are distinct and their
targets are distinct. The lane number avoids all deleted channels.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A}

variable [Fintype I] {X : Finset (Channel I k)} {p : ℕ}

theorem matching {f : I → A} (slot : ∀ i, N.slot (f i) = i)
    (shape : P.Shape (.graphic v D))
    {z : Fin a → ℤ} (ker : Kernel (.graphic v D) z)
    (trace : ∀ i, root (N.src (f i)) (N.dst (f i)) = P.read z i) :
    (channels N D).Valid (univ.image f) := by
  have inj {g : A → Channel I k} (hg : ∀ x, (g x).1 = N.slot x) :
      Set.InjOn g (univ.image f : Finset A) := by
    intro x hx y hy eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have he := congrArg Prod.fst eq
    rw [hg, hg, slot, slot] at he
    exact congrArg f he
  refine ⟨inj (fun _ ↦ rfl), inj (fun _ ↦ rfl), (kernel_iff N shape _).mpr ⟨z, ker, ?_⟩⟩
  funext i
  have sub : (univ.image f).filter (fun e ↦ N.slot e = i) = {f i} := by
    ext e
    constructor
    · intro h
      obtain ⟨hi,eq⟩ := mem_filter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [slot] at eq
      exact mem_singleton.mpr (congrArg f eq)
    intro h
    rw [mem_singleton.mp h]
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),slot i⟩
  rw [transfers, sub, sum_singleton, trace]

theorem charged (shape : P.Shape (.graphic v D)) (small : X.card ≤ k) (hits : Hits N D p X)
    {z : Fin a → ℤ} {τ : I → Tag G} (ker : Kernel (.graphic v D) z) (rep : Represents N z τ)
    (mark : ¬ (p : ℤ) ∣ (∑ i, (τ i).2)) :
    ∃ i ∈ X.image Prod.fst, P.read z i ∉ (P.entry i).high := by
  obtain ⟨j, free⟩ := free_lane X small
  obtain ⟨f,hf⟩ := rep j
  have slot (i) := (hf i).1
  have ok := matching slot shape ker (fun i ↦ (hf i).2.1)
  have eq : (∑ e ∈ univ.image f, (N.tag e).2) = ∑ i, (τ i).2 := by
    rw [sum_image (Function.LeftInverse.injective (f := f) (g := N.slot) slot).injOn]
    exact sum_congr rfl fun i _ ↦ congrArg Prod.snd (hf i).2.2.1
  obtain ⟨e,he,hx⟩ := hits _ ok (by rwa [eq])
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have hit : ∃ c ∈ X, c.1 = i ∧ c.2.1 = N.lane (f i) := by
    rcases hx with h|h
    · exact ⟨_,h,slot i,rfl⟩
    · exact ⟨_,h,slot i,rfl⟩
  obtain ⟨c,hc,ci,cl⟩ := hit
  refine ⟨i,mem_image.mpr ⟨c,hc,ci⟩,?_⟩
  have low := (N.low (f i)).mp ((hf i).2.2.2.resolve_right fun h ↦ free c hc (cl.trans h))
  rwa [slot, (hf i).2.1] at low

end GroupOptimization.DeltaModularIP.Shared.Packing.Lanes

end

/-! # Graphic transfer tables by a bounded channel transversal -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Lanes

theorem graphicTables : GraphicTables := by
  intro q p hp
  obtain ⟨k, cut⟩ := deletion q p hp
  refine ⟨3*(k+1), fun L ↦ ⟨k*L, ?_⟩⟩
  intro G _ _ card cop I _ a v P D shape test H _ z τ w ker ok mark nn load
  obtain ⟨N, rep⟩ := present k z τ ok
  obtain ⟨X, small, hits⟩ := cut card cop N shape test
  let Y := X.image Prod.fst
  let c h i := if P.read (z h) i ∈ (P.entry i).high then (0 : ℝ) else w h
  calc
    _ ≤ ∑ h, ∑ i ∈ Y, c h i := by
      apply sum_le_sum
      intro h _
      obtain ⟨i,hi,lo⟩ := charged shape small hits (ker h) (rep h) (mark h)
      have nonneg (j) (_ : j ∈ Y) : 0 ≤ c h j := by unfold c; split <;> simp [nn]
      simpa [c, lo] using single_le_sum nonneg hi
    _ ≤ ∑ _i ∈ Y, (L : ℝ) := by rw [sum_comm]; exact sum_le_sum fun i _ ↦ load i
    _ = ((Y.card * L : ℕ) : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_right L (card_image_le.trans small))

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Charging the two classes counted at a region

For the crossing class only three coordinates are needed, regardless
of how many columns the two sides share in the original notation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Gain Matrix Finset
open scoped Classical

variable {N h n e k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {F B : Finset (Fin N)}
  {ι : Type} [Fintype ι] {f : ι → Fin N → ℤ} {g : ι → Fin n → ℝ} {w : ι → ℝ}

theorem region_bound {R : Finset (Finset (Fin N))} (c : Coupled T E π)
    (circ : ∀ i, PositiveCircuit T F (f i)) (ker : ∀ i, realMatrix E *ᵥ g i = 0)
    (proj : ∀ i, g i ∘ π = realGain (f i)) (nn : ∀ i, 0 ≤ w i)
    (load : ∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ 2 * ((k : ℝ) + 1))
    {J : Finset (Fin n)} (size : J.card ≤ 3) (sep : Separated T E π B J)
    {b : ℕ} (localBound : LimitedLoad (LocalCircuit T E π F R B) (2 * ((k : ℝ) + 1)) b) :
    (∑ i ∈ univ.filter (fun i ↦ Crosses (active π (g i)) B ∨ Central R B (active π (g i))), w i)
      ≤ 3 * (2 * ((k : ℝ) + 1)) + (b : ℝ) := by
  let X := fun i ↦ Crosses (active π (g i)) B
  let C := fun i ↦ Central R B (active π (g i))
  have outer := trace_charge nn load J (univ.filter X) (fun i hi ↦
    crossWitness _ _ _ _ _ _ sep _ _ (circ i) (ker i) (proj i) (mem_filter.mp hi).2)
  have inner := localBound.restrict nn
    (fun i ↦ c.unit_lift (circ i) (ker i) (proj i)) load (univ.filter C)
    (fun i hi ↦ ⟨ker i,(mem_filter.mp hi).2,f i,circ i,proj i⟩)
  exact (mass_union nn X C).trans (add_le_add (outer.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity))) inner)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Choosing disjoint layers of representatives

Each layer takes one remaining arm of every private subgroup still
present. Every subgroup left after the last layer is therefore
represented in every layer. There are at most 2^|G| subgroups.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Reserve

open Finset

variable {G I : Type} [AddCommGroup G] [Fintype G] [DecidableEq I]

private theorem representatives (D : I → AddSubgroup G) (s : Finset I) :
    ∃ R ⊆ s, R.card ≤ 2^(Fintype.card G) ∧ ∀ i ∈ s, ∃ j ∈ R, D i = D j := by
  classical
  let key := fun i ↦ (D i : Set G)
  let types := s.image key
  have pick (t : types) : ∃ i ∈ s, key i = t.val := mem_image.mp t.property
  choose f mem eq using pick
  refine ⟨univ.image f, image_subset_iff.mpr (fun t _ ↦ mem t), ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_coe]
    simpa [Fintype.card_set] using card_le_univ types
  intro i hi
  let t : types := ⟨key i, mem_image_of_mem _ hi⟩
  exact ⟨f t, mem_image_of_mem _ (mem_univ t), SetLike.coe_injective (eq t).symm⟩

variable [Fintype I]

theorem layers (D : I → AddSubgroup G) (m : ℕ) :
    ∃ L : Fin m → Finset I, Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ j, (L j).card ≤ 2^(Fintype.card G)) ∧
      ∀ i, i ∉ univ.biUnion L → ∀ j, ∃ r ∈ L j, D i = D r := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ j ↦ j.elim0⟩
  | succ m ih =>
    obtain ⟨L, pw, small, reps⟩ := ih
    obtain ⟨R, sub, size, cover⟩ := representatives D (univ.biUnion L)ᶜ
    have fresh (j) : Disjoint R (L j) := disjoint_left.mpr fun i hi hj ↦
      (mem_compl.mp (sub hi)) (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
    refine ⟨Fin.cons R L, ?_, ?_, ?_⟩
    · intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · rename_i j
        simpa using fresh j
      · rename_i i
        simpa using (fresh i).symm
      · rename_i i j
        simpa using pw (show i ≠ j from fun h ↦ ne (congrArg Fin.succ h))
    · intro j
      cases j using Fin.cases with
      | zero => simpa using size
      | succ j => simpa using small j
    intro i hi j
    have old : i ∉ univ.biUnion L := by
      intro h
      obtain ⟨r, _, hr⟩ := mem_biUnion.mp h
      exact hi (mem_biUnion.mpr ⟨r.succ, mem_univ _, by simpa using hr⟩)
    cases j using Fin.cases with
    | zero => simpa using cover i (mem_compl.mpr old)
    | succ j => simpa using reps i old j

end GroupOptimization.DeltaModularIP.Shared.Packing.Reserve

/-! # Correcting a sum through disjoint layers

Hold all but one choice in a layer at their reference values. Their
contribution cancels in the difference of two layer sums. Apply the
reserved-label theorem to the layer sums and expand the chosen sum
over the union, restoring the reference values outside it.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Reserve

open Finset
open scoped Pointwise

variable {G I : Type} [AddCommGroup G] [DecidableEq I]

def generated (T : Set G) : AddSubgroup G :=
  AddSubgroup.closure {x | ∃ u ∈ T, ∃ v ∈ T, x = u - v}

theorem generated_sum (A : I → Set G) (a : I → G) (S : Finset I)
    (ha : ∀ i ∈ S, a i ∈ A i) {j : I} (hj : j ∈ S) :
    generated (A j) ≤ generated (∑ i ∈ S, A i) := by
  have rest : (∑ i ∈ S.erase j, a i) ∈ ∑ i ∈ S.erase j, A i :=
    (Set.mem_finsetSum _ _ _).mpr ⟨a, fun {i} hi ↦ ha i (mem_of_mem_erase hi), rfl⟩
  rw [← add_sum_erase _ A hj]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact AddSubgroup.subset_closure
    ⟨_, Set.add_mem_add hu rest, _, Set.add_mem_add hv rest, (add_sub_add_right_eq_sub ..).symm⟩

variable [Fintype G] [Fintype I]

theorem correct_layers (L : Fin (Fintype.card G) → Finset I)
    (pw : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (H : AddSubgroup G) (A : I → Set G) (a : I → G)
    (ha : ∀ i ∈ univ.biUnion L, a i ∈ A i)
    (gen : ∀ j, H ≤ generated (∑ i ∈ L j, A i)) (d : G) (hd : d ∈ H) :
    ∃ f : I → G, (∀ i ∈ univ.biUnion L, f i ∈ A i) ∧
      (∀ i, i ∉ univ.biUnion L → f i = a i) ∧ ∑ i, f i = ∑ i, a i + d := by
  have ref (j) : (∑ i ∈ L j, a i) ∈ ∑ i ∈ L j, A i :=
    (Set.mem_finsetSum _ _ _).mpr ⟨a, fun {i} hi ↦ ha i
      (mem_biUnion.mpr ⟨j, mem_univ _, hi⟩), rfl⟩
  obtain ⟨s, hs, eq⟩ := Gain.reservedLabels H (fun j ↦ ∑ i ∈ L j, A i)
    (fun j ↦ ∑ i ∈ L j, a i) ref gen (by simp) d hd
  let R := univ.biUnion L
  have disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin (Fintype.card G)))) L :=
    fun _ _ _ _ ne ↦ pw ne
  have reach : (∑ i ∈ R, a i) + d ∈ ∑ i ∈ R, A i := by
    unfold R
    rw [sum_biUnion disj, sum_biUnion disj, ← eq]
    exact (Set.mem_fintype_sum _ _).mpr ⟨s, hs, rfl⟩
  obtain ⟨g, hg, total⟩ := (Set.mem_finsetSum R A _).mp reach
  refine ⟨R.piecewise g a, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [piecewise_eq_of_mem _ _ _ hi]
    exact hg hi
  · exact piecewise_eq_of_notMem _ _ _ hi
  rw [← sum_add_sum_compl R, ← sum_add_sum_compl R a]
  rw [sum_congr rfl (fun _ hi ↦ piecewise_eq_of_mem R g a hi),
    sum_congr rfl (fun _ hi ↦ piecewise_eq_of_notMem R g a (mem_compl.mp hi)), total]
  abel

end GroupOptimization.DeltaModularIP.Shared.Packing.Reserve

/-! # A uniform reservation for all admissible label choices

Take as many layers as the order of the group. The private subgroups
of the remaining indices generate H. Each of these subgroups occurs
in every layer, so every layer permits differences generating H.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Reserve

theorem reserve :
    ∀ {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]
      (D : I → AddSubgroup G), ∃ (R : Finset I) (H : AddSubgroup G),
      R.card ≤ Fintype.card G * 2^(Fintype.card G) ∧ (∀ i, i ∉ R → D i ≤ H) ∧
      ∀ (A : I → Set G) (a : I → G), (∀ i ∈ R, a i ∈ A i) →
        (∀ i ∈ R, D i ≤ AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u - v}) →
        ∀ d ∈ H, ∃ f : I → G, (∀ i ∈ R, f i ∈ A i) ∧ (∀ i, i ∉ R → f i = a i) ∧
          ∑ i, f i = ∑ i, a i + d := by
  intro G I _ _ _ _ D
  obtain ⟨L, pw, small, reps⟩ := layers D (Fintype.card G)
  let R := univ.biUnion L
  let H := ⨆ i, ⨆ (_ : i ∉ R), D i
  refine ⟨R, H, ?_, ?_, ?_⟩
  · have bound := card_biUnion_le_card_mul univ L (2^(Fintype.card G)) (fun j _ ↦ small j)
    simpa using bound
  · exact fun i hi ↦ le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  intro A a ha gen d hd
  apply correct_layers L pw H A a ha _ d hd
  intro j
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  obtain ⟨r, hr, eq⟩ := reps i hi j
  have sub : L j ⊆ R := fun _ hu ↦ mem_biUnion.mpr ⟨j, mem_univ _, hu⟩
  rw [eq]
  exact (gen r (sub hr)).trans (generated_sum A a (L j) (fun l hl ↦ ha l (sub hl)) hr)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Simultaneous restoration of labels after quotienting

Reserve the indices before seeing any requests. The correction
sets at a reserved index consist only of lifts at the requested
trace with the same value.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I G : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I] {a m J : ℕ}

structure Reduction (P : Devices I a G) (m J : ℕ) where
  R : Finset I
  H : AddSubgroup G
  motion : ∀ i, Motion (P.arm i) m J
  size : R.card ≤ Fintype.card G * 2^Fintype.card G
  ordinary : ∀ i, i ∉ R → (P.arm i).privateGroup ≤ H
  adjust : ∀ (A : I → Set G) (a : I → G), (∀ i ∈ R, a i ∈ A i) →
    (∀ i ∈ R, (P.arm i).privateGroup ≤
      AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u-v}) →
    ∀ d ∈ H, ∃ f : I → G, (∀ i ∈ R, f i ∈ A i) ∧ (∀ i, i ∉ R → f i = a i) ∧
      ∑ i, f i = ∑ i, a i + d

variable {P : Devices I a G} (F : Reduction P m J)

theorem build (M : ∀ i, Motion (P.arm i) m J) : Nonempty (Reduction P m J) := by
  obtain ⟨R,H,small,sub,restore⟩ := reserve (fun i ↦ (P.arm i).privateGroup)
  exact ⟨⟨R,H,M,small,sub,restore⟩⟩

def reduced : Tables I a (G ⧸ F.H) where
  toSlots := P.toSlots
  entry i := table (F.motion i) F.H (i ∈ F.R) (P.quiet i) (F.ordinary i)
  fits := by
    rintro i t b ⟨_, ⟨x, ⟨u, hu, tr, _⟩, _⟩, _⟩
    exact P.fits i t ⟨u,hu,tr⟩

theorem restore (z : Fin a → ℤ) (τ : I → Tag (G ⧸ F.H))
    (good : ∀ i, ((reduced F).entry i).Request J (P.read z i) (τ i))
    (zero : (∑ i, (τ i).1) = 0) :
    ∃ x : I → G, (∀ i, (P.arm i).Attains (P.read z i) (x i) (τ i).2) ∧ (∑ i, x i) = 0 := by
  choose a ha label onR using fun i ↦
    request (F.motion i) F.H (i ∈ F.R) (P.quiet i) (F.ordinary i) (good i)
  let X i := {g | (P.arm i).Attains (P.read z i) g (τ i).2}
  have gen (i) (hi : i ∈ F.R) : (P.arm i).privateGroup ≤
      AddSubgroup.closure {x | ∃ u ∈ X i, ∃ v ∈ X i, x = u-v} := by
    obtain ⟨mem,box,val⟩ := onR i hi
    have key := armCorrection (F.motion i) (P.quiet i) _ mem box
    dsimp only at key
    rw [← val] at key
    exact key
  have mem : ∑ i, a i ∈ F.H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' F.H (∑ i, a i) = 0
    rw [map_sum]
    simpa only [label] using zero
  obtain ⟨f, hf, fixed, total⟩ := F.adjust X a (fun i _ ↦ ha i) gen _ (F.H.neg_mem mem)
  refine ⟨f,fun i ↦ ?_,total.trans (add_neg_cancel _)⟩
  by_cases hi : i ∈ F.R
  · exact hf i hi
  · rw [fixed i hi]
    exact ha i

theorem rule {d : StarRefinement.Display a} (hr : P.Rule d) : (reduced F).Rule d J := by
  intro z τ ker good zero
  obtain ⟨x, hx, total⟩ := restore F z τ good zero
  exact hr z (fun i ↦ (x i,(τ i).2)) ⟨ker,hx⟩ total

end GroupOptimization.DeltaModularIP.Shared.Packing.QuotientTable

end

/-!
# Joint equations on all signed-tree coordinates

Apply Paper II, Lemma 5.3, with the full subtree and the identity
projection. Reindex the two column blocks by the prescribed numbering.
The same block equation describes both the integer and real kernels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N b k n s : ℕ}

private theorem block_kernel {ι κ R : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] (P : Matrix κ ι R) (g : κ ≃ Fin s) (e : ι ⊕ κ ≃ Fin n) (x : Fin n → R) :
    ((-P).fromCols (1 : Matrix κ κ R)).submatrix g.symm e.symm *ᵥ x = 0 ↔
      (fun i ↦ x (e (.inr i))) = P *ᵥ (fun i ↦ x (e (.inl i))) := by
  have reindex (z : κ → R) : z ∘ g.symm = 0 ↔ z = 0 := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    simpa using congrFun h (g i)
  rw [submatrix_mulVec_equiv, reindex, fromCols_mulVec, one_mulVec, neg_mulVec,
    neg_add_eq_zero, eq_comm]
  rfl

private theorem full_image {R : Type} [CommRing R] (S : SignedTree N b k)
    (x : Coordinates N k → R) :
    jointImage S univ Set.univ (fun i ↦ x i.val) ↔ Joint S univ x := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, fun _ ↦ rfl⟩⟩
  rintro ⟨y, hy, he⟩
  have eq : y = x := funext fun i ↦ he ⟨i, Set.mem_univ i⟩
  rwa [← eq]

private theorem projection_system (S : SignedTree N b k) (I : Set (Coordinates N k))
    (ρ : I ≃ Fin n) (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ)
    (hp : JointProjection S univ I J P) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin n) ℤ), A.IsTotallyUnimodular ∧
      (∀ x : Fin n → ℤ, A *ᵥ x = 0 ↔ jointImage S univ I (x ∘ ρ)) ∧
      (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 ↔ jointImage S univ I (x ∘ ρ)) := by
  let split : J ⊕ ↥(Jᶜ) ≃ I :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl))).trans
      (Equiv.sumCompl (fun i : I ↦ i ∈ J))
  let e := split.trans ρ
  let g := Fintype.equivFin ↥(Jᶜ)
  let B := (-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)
  refine ⟨_, B.submatrix g.symm e.symm, hp.1.submatrix _ _, ?_, ?_⟩
  · intro x
    unfold B
    rw [block_kernel, hp.2.1]
    rfl
  · intro x
    unfold realMatrix B
    rw [← submatrix_map, fromCols_map, Matrix.map_neg _ (map_neg _),
      Matrix.map_one _ (map_zero _) (map_one _), block_kernel, hp.2.2]
    rfl

/-- Paper II, Lemma 5.3, with all real and virtual coordinates retained. -/
theorem jointSystem :
    ∀ {N b k n : ℕ} (S : SignedTree N b k), S.Valid → ∀ ρ : Coordinates N k ≃ Fin n,
      ∃ (s : ℕ) (A : Matrix (Fin s) (Fin n) ℤ), A.IsTotallyUnimodular ∧
        (∀ x : Fin n → ℤ, A *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ)) ∧
        (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ)) := by
  intro N b k n S valid ρ
  obtain ⟨_, _, _, _, alg⟩ := jointTUSystem
  obtain ⟨_, _, _, _, _, _, J, P, _, hp, _⟩ :=
    (alg S valid univ (Traces.fullSubtree S) Set.univ (fun i _ ↦ Traces.whole valid i)).1
  obtain ⟨s, A, tu, int, real⟩ :=
    projection_system S Set.univ ((Equiv.Set.univ _).trans ρ) J P hp
  exact ⟨s, A, tu, fun x ↦ (int x).trans (full_image S (x ∘ ρ)),
    fun x ↦ (real x).trans (full_image S (x ∘ ρ))⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Matching pinned lifted coordinates to the original labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Gain GroupConstrainedIP Finset

variable {n e s : ℕ} {A : Matrix (Fin s) (Fin n) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {J : Finset (Fin n)}

private theorem pins_int
    (eq : ∀ y : Fin n → ℝ, realMatrix E *ᵥ y = 0 ↔ realMatrix A *ᵥ y = 0 ∧ ∀ j ∈ J, y j = 0)
    (y : Fin n → ℤ) :
    E *ᵥ y = 0 ↔ A *ᵥ y = 0 ∧ ∀ j ∈ J, y j = 0 := by
  have h := eq (realGain y)
  rw [real_image,real_image] at h
  simpa [realGain,funext_iff] using h

theorem extension_of_systems (joint : (
    ∀ {N b k n : ℕ} (S : SignedTree N b k), S.Valid → ∀ ρ : Coordinates N k ≃ Fin n,
      ∃ (s : ℕ) (A : Matrix (Fin s) (Fin n) ℤ), A.IsTotallyUnimodular ∧
        (∀ x : Fin n → ℤ, A *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ)) ∧
        (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ))))
    (pins : (
    ∀ {n e N : ℕ} (A : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n),
      ∃ J : Finset (Fin n), (∀ i, π i ∉ J) ∧
        (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 →
          ∃ y : Fin n → ℝ, realMatrix A *ᵥ y = 0 ∧ y ∘ π = x ∘ π ∧ ∀ j ∈ J, y j = 0) ∧
        (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 → x ∘ π = 0 →
          (∀ j ∈ J, x j = 0) → x = 0))) (system : (
    ∀ {n e : ℕ} (A : Matrix (Fin e) (Fin n) ℤ), A.IsTotallyUnimodular →
      ∀ J : Finset (Fin n), ∃ (s : ℕ) (E : Matrix (Fin s) (Fin n) ℤ),
        E.IsTotallyUnimodular ∧ LinearIndependent ℚ (overQ E).row ∧
        ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ↔ realMatrix A *ᵥ x = 0 ∧ ∀ i ∈ J, x i = 0)) :
    ∀ {N h b k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (S : SignedTree N b k), SignedModel T S →
      ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (ρ : Coordinates N k ≃ Fin n)
        (J : Finset (Coordinates N k)), TreeExtension T S E ρ J := by
  intro N h b k T S model
  let ρ := Fintype.equivFin (Coordinates N k)
  let n := Fintype.card (Coordinates N k)
  let π := ρ ∘ (Sum.inl : Fin N → Coordinates N k)
  obtain ⟨s,A,tu,integer,real⟩ := joint S model.valid ρ
  obtain ⟨J,virt,keep,faith⟩ := pins A π
  obtain ⟨e,E,tuE,full,read⟩ := system A tu J
  let K := J.map ρ.symm.toEmbedding
  have mem (i) : i ∈ K ↔ ρ i ∈ J := by
    simp [K]
  have tags {R : Type} [Zero R] (x : Fin n → R) :
      (∀ i ∈ K, x (ρ i) = 0) ↔ ∀ j ∈ J, x j = 0 := by
    constructor
    · intro h j hj
      simpa using h (ρ.symm j) ((mem _).mpr (by simpa))
    exact fun h i hi ↦ h _ ((mem i).mp hi)
  refine ⟨n,e,E,ρ,K,?_,fun i hi ↦ virt i ((mem _).mp hi),?_,?_⟩
  · refine ⟨tuE,full,ρ.injective.comp Sum.inl_injective,?_,?_,?_⟩
    · intro x hx
      exact (model.real_image _).mpr ⟨x ∘ ρ,(real x).mp ((read x).mp hx).1,rfl⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (model.real_image _).mp hy
      have eq : (x ∘ ρ.symm) ∘ ρ = x := by ext; simp
      obtain ⟨z,ker,same,hz⟩ := keep (x ∘ ρ.symm) ((real _).mpr (eq.symm ▸ hx))
      refine ⟨z,(read z).mpr ⟨ker,hz⟩,same.trans ?_⟩
      exact congrArg (fun y ↦ y ∘ Sum.inl) eq
    intro x hx hz
    obtain ⟨ker,pin⟩ := (read x).mp hx
    exact faith x ker hz pin
  · intro x
    rw [pins_int read,integer,tags]
  intro x
  rw [read,real,tags]

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Separating a subtree by its incoming trace

Keep the originals owned below the chosen node and the traces whose
parent lies below it. At either end of every internal edge this keeps
the same trace. The only edge where the two rules can disagree is the
incoming edge, whose trace is assumed to vanish.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Finset Assembly GroupConstrainedIP Gain

variable {N h b k n e : ℕ} {S : SignedTree N b k} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {ρ : Coordinates N k ≃ Fin n}
  {J : Finset (Coordinates N k)} {home : Fin N → Fin b}

/-- Select the three positions of the incoming trace, or none at the root. -/
private theorem boundary (S : SignedTree N b k) (ρ : Coordinates N k ≃ Fin n) (u : Fin b) :
    ∃ Z : Finset (Fin n), Z.card ≤ 3 ∧
      ∀ j, S.tree.child j = u → ∀ i, ρ (.inr (j, i)) ∈ Z := by
  by_cases root : u = S.tree.root
  · exact ⟨∅, by simp, fun j hj ↦ (S.tree.not_root j (hj.trans root)).elim⟩
  obtain ⟨j, rfl⟩ := S.tree.incoming root
  refine ⟨univ.image (fun i : Fin 3 ↦ ρ (.inr (j, i))), ?_, ?_⟩
  · exact card_image_le.trans (by simp)
  intro l hl i
  rw [S.tree.injective hl]
  exact mem_image_of_mem _ (mem_univ i)

/-- Restrict a joint solution using its local witnesses inside the
subtree and witnesses for the all-zero solution outside it. -/
private theorem restrict_joint (own : Owns S home) (u : Fin b)
    {x : Coordinates N k → ℝ} (hx : Joint S univ x) (zero : Joint S univ (0 : Coordinates N k → ℝ))
    (cut : ∀ j, S.tree.child j = u → ∀ i, x (.inr (j, i)) = 0) :
    ∃ z : Coordinates N k → ℝ, Joint S univ z ∧
      z ∘ Sum.inl = fun a ↦ if a ∈ below S home u then x (.inl a) else 0 := by
  let z : Coordinates N k → ℝ := Sum.elim
    (fun a ↦ if a ∈ below S home u then x (.inl a) else 0)
    (fun p ↦ if S.tree.parent p.1 ∈ S.tree.down u then x (.inr p) else 0)
  refine ⟨z, ?_, rfl⟩
  intro v hv
  have orig (a i) (ha : S.pos v a = some i) :
      z (.inl a) = if v ∈ S.tree.down u then x (.inl a) else 0 := by
    have he := (own a v).mp (by simp [ha])
    simp [z, below, he]
  have trace (j) (hj : S.incident v j) (i) :
      z (.inr (j, i)) = if v ∈ S.tree.down u then x (.inr (j, i)) else 0 := by
    by_cases eq : S.tree.child j = u
    · simp [z, cut j eq i]
    rcases hj with rfl | rfl
    · rfl
    · simp only [z, Sum.elim_inr, S.tree.down_cut eq]
  by_cases h : v ∈ S.tree.down u
  · obtain ⟨y, ker, pos, tr⟩ := hx v hv
    refine ⟨y, ker, fun a i ha ↦ ?_, fun j hj i ↦ ?_⟩
    · rw [orig a i ha, ite_eq_left h, pos a i ha]
    · rw [trace j hj i, ite_eq_left h, tr j hj i]
  obtain ⟨y, ker, pos, tr⟩ := zero v hv
  refine ⟨y, ker, fun a i ha ↦ ?_, fun j hj i ↦ ?_⟩
  · rw [orig a i ha, ite_eq_right h, pos a i ha]
    rfl
  · rw [trace j hj i, ite_eq_right h, tr j hj i]
    rfl

/-- Vanishing on at most three trace coordinates allows restriction of
the projected kernel vector to the originals below a given node. -/
theorem separated_below (model : SignedModel T S) (extn : TreeExtension T S E ρ J)
    (own : Owns S home) (u : Fin b) :
    ∃ Z : Finset (Fin n), Z.card ≤ 3 ∧ Separated T E (ρ ∘ Sum.inl) (below S home u) Z := by
  obtain ⟨Z, small, mem⟩ := boundary S ρ u
  refine ⟨Z, small, ?_⟩
  intro y hy vanish
  have zero : Joint S univ (0 : Coordinates N k → ℝ) :=
    ((extn.real 0).mp (mulVec_zero _)).1
  apply (model.real_image _).mpr
  exact restrict_joint own u ((extn.real y).mp hy).1 zero
    (fun j hj i ↦ vanish _ (mem j hj i))

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Pinning coordinates in a totally unimodular system

Append a unit row for each prescribed zero. These equations preserve total
unimodularity. A rational row basis of the augmented matrix then has the
same real kernel and full row rank.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

/-- Number the rows and retain an independent spanning subset. -/
private theorem select_rows {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℤ) (tu : A.IsTotallyUnimodular) :
    ∃ (s : ℕ) (E : Matrix (Fin s) (Fin n) ℤ),
      E.IsTotallyUnimodular ∧ LinearIndependent ℚ (overQ E).row ∧
      ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ↔ realMatrix A *ᵥ x = 0 := by
  let σ := (Fintype.equivFin ι).symm
  let B := A.submatrix σ id
  obtain ⟨s, f, full, span⟩ := Cap.exists_presentation_submatrix B
  refine ⟨s, B.submatrix f id, (tu.submatrix σ id).submatrix f id, full, ?_⟩
  intro x
  refine Iff.trans (b := realMatrix B *ᵥ x = 0)
    ⟨real_kernel_mono span.ge, real_kernel_mono span.le⟩ ?_
  change (realMatrix A *ᵥ x) ∘ σ = 0 ↔ realMatrix A *ᵥ x = 0
  constructor
  · intro eq
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact congrFun eq j
  · intro eq
    rw [eq]
    rfl

theorem pinSystem :
    open GroupConstrainedIP in
    ∀ {n e : ℕ} (A : Matrix (Fin e) (Fin n) ℤ), A.IsTotallyUnimodular →
      ∀ J : Finset (Fin n), ∃ (s : ℕ) (E : Matrix (Fin s) (Fin n) ℤ),
        E.IsTotallyUnimodular ∧ LinearIndependent ℚ (overQ E).row ∧
        ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ↔ realMatrix A *ᵥ x = 0 ∧ ∀ i ∈ J, x i = 0 := by
  intro n e A tu J
  let U : Matrix J (Fin n) ℤ := Matrix.of fun i ↦ Pi.single i.val 1
  have aug : (fromRows A U).IsTotallyUnimodular :=
    tu.fromRows_unitlike (fun _ i ↦ ⟨i.val, 1, rfl⟩)
  obtain ⟨s, E, he, full, ker⟩ := select_rows _ aug
  refine ⟨s, E, he, full, ?_⟩
  intro x
  have pin (i : J) : (realMatrix (fromRows A U) *ᵥ x) (Sum.inr i) = x i.val := by
    have row : realMatrix (fromRows A U) (Sum.inr i) = Pi.single i.val 1 := by
      funext j
      simp [realMatrix, U, Pi.single_apply]
    rw [mulVec, row, single_dotProduct, one_mul]
  rw [ker]
  constructor
  · intro h
    refine ⟨funext fun i ↦ congrFun h (Sum.inl i), fun i hi ↦ ?_⟩
    exact (pin ⟨i, hi⟩).symm.trans (congrFun h _)
  · rintro ⟨h, hz⟩
    funext i
    cases i with
    | inl j => exact congrFun h j
    | inr j => exact (pin j).trans (hz j j.property)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Making a coordinate projection faithful on a real kernel

Choose as many auxiliary coordinates as possible to fix at zero while
preserving all projections. A nonzero vector in the remaining kernel
with zero projection would allow one further coordinate to be fixed.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Finset Gain

/-- Pinning redundant coordinates retains every projected vector and
leaves a unique lift for each one. -/
theorem faithfulPins :
    open GroupConstrainedIP in
    ∀ {n e N : ℕ} (A : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n),
      ∃ J : Finset (Fin n), (∀ i, π i ∉ J) ∧
        (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 →
          ∃ y : Fin n → ℝ, realMatrix A *ᵥ y = 0 ∧ y ∘ π = x ∘ π ∧ ∀ j ∈ J, y j = 0) ∧
        (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 → x ∘ π = 0 →
          (∀ j ∈ J, x j = 0) → x = 0) := by
  classical
  intro n e N A π
  let ok := fun J : Finset (Fin n) ↦ (∀ i, π i ∉ J) ∧
    ∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 →
      ∃ y : Fin n → ℝ, realMatrix A *ᵥ y = 0 ∧ y ∘ π = x ∘ π ∧ ∀ j ∈ J, y j = 0
  let choices := univ.powerset.filter ok
  have mem (J) : J ∈ choices ↔ ok J := by simp [choices]
  have empty : ok ∅ := ⟨by simp, fun x hx ↦ ⟨x, hx, rfl, by simp⟩⟩
  obtain ⟨J, hJ, best⟩ := choices.exists_max_image card ⟨∅, (mem _).mpr empty⟩
  obtain ⟨aux, lift⟩ := (mem J).mp hJ
  refine ⟨J, aux, lift, ?_⟩
  intro x ker proj pins
  funext j
  change x j = 0
  by_contra nz
  have fresh : j ∉ J := fun h ↦ nz (pins j h)
  have extra : ok (insert j J) := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with eq | old
      · exact nz (eq ▸ (show x (π i) = 0 from congrFun proj i))
      exact aux i old
    intro v hv
    obtain ⟨y, hy, eq, zeros⟩ := lift v hv
    refine ⟨y - (y j / x j) • x, ?_, ?_, ?_⟩
    · rw [mulVec_sub, mulVec_smul, ker, hy, smul_zero, sub_zero]
    · change y ∘ π - (y j / x j) • (x ∘ π) = v ∘ π
      rw [proj, smul_zero, sub_zero, eq]
    intro i hi
    rcases mem_insert.mp hi with rfl | old
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ nz, sub_self]
    simp [zeros i old, pins i old]
  have le := best _ ((mem _).mpr extra)
  rw [card_insert_of_notMem fresh] at le
  exact (Nat.not_succ_le_self _) le

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # The signed model has a faithful TU extension -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

theorem signedExtension :
    open Finset Gain Matrix GroupConstrainedIP in
    ∀ {N h b k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (S : SignedTree N b k), SignedModel T S →
      ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (ρ : Coordinates N k ≃ Fin n)
        (J : Finset (Coordinates N k)), TreeExtension T S E ρ J :=
  extension_of_systems jointSystem faithfulPins pinSystem

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# A common node for the central supports of a region

Several nested subtrees can have exactly the same original labels.
Choose a representative with the fewest descendant nodes. Each child
then gives a strictly smaller label set, so a central support cannot
lie entirely in a child wing.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix GroupConstrainedIP Gain Assembly

variable {N b k : ℕ} (S : SignedTree N b k) (home : Fin N → Fin b)

theorem regions_root : univ ∈ regions S home := by
  refine mem_image.mpr ⟨S.tree.root, mem_univ _, ?_⟩
  simp [below, S.tree.root_down]

private theorem representative {B : Finset (Fin N)} (hb : B ∈ regions S home) :
    ∃ u : Fin b, below S home u = B ∧
      ∀ j, S.tree.parent j = u → below S home (S.tree.child j) ⊂ B := by
  let choices := univ.filter fun u ↦ below S home u = B
  obtain ⟨v, hv, eq⟩ := mem_image.mp hb
  obtain ⟨u, hu, best⟩ := choices.exists_min_image (fun u ↦ (S.tree.down u).card)
    ⟨v, mem_filter.mpr ⟨hv, eq⟩⟩
  have h := (mem_filter.mp hu).2
  refine ⟨u, h, ?_⟩
  intro j hj
  apply ssubset_iff_subset_ne.mpr
  constructor
  · rw [← h, ← hj]
    intro i hi
    have mem := (mem_filter.mp hi).2
    rw [S.tree.child_down] at mem
    exact mem_filter.mpr ⟨mem_univ _, S.tree.subtree j mem⟩
  · intro same
    have le := best (S.tree.child j) (mem_filter.mpr ⟨mem_univ _, same⟩)
    rw [← hj] at le
    exact (S.tree.smaller j).not_ge le

theorem visible_center {B : Finset (Fin N)} (hb : B ∈ regions S home) :
    ∃ u : Fin b, below S home u = B ∧ ∀ A : Finset (Fin N),
      A.Nonempty → Central (regions S home) B A → Visible S home u A := by
  obtain ⟨u, hu, strict⟩ := representative S home hb
  refine ⟨u, hu, fun A ne central ↦ ⟨ne, ?_⟩⟩
  intro j hj
  rcases hj with hp | hc
  · have diff : S.tree.child j ≠ u := hp ▸ S.tree.distinct j
    by_contra! inside
    apply central.2 _ (mem_image_of_mem _ (mem_univ _)) (strict j hp)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [S.tree.child_down]
    simpa [wing, diff] using inside i hi
  · obtain ⟨i, hi⟩ := ne
    have mem := central.1 hi
    rw [← hu, ← hc] at mem
    have branch := (mem_filter.mp mem).2
    rw [S.tree.child_down] at branch
    exact ⟨i, hi, by simp [wing, hc, branch]⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Realizing an integral multiple of one incident trace

Scale the weighted sum to total mass `m`. No original load increases.
Strict kernel rounding keeps the pinned coordinates and the prescribed
trace exact, because both already have integral values.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Node

open Finset Matrix Gain
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l) {d C k s m : ℕ} {B : Finset (Fin n)}

private theorem exact_entry {v : ℝ} {u z : ℤ} (near : |v - (u : ℝ)| < 1)
    (eq : v = (z : ℝ)) : u = z := by
  rw [eq] at near
  have h : |z - u| < 1 := by exact_mod_cast near
  rw [abs_lt] at h
  omega

private theorem binary_entry {v : ℝ} {u : ℤ} (near : |v - (u : ℝ)| < 1)
    (lo : 0 ≤ v) (hi : v ≤ 1) : u = 0 ∨ u = 1 := by
  rw [abs_lt] at near
  have lower : -1 < u := by exact_mod_cast (show -1 < (u : ℝ) by linarith)
  have upper : u < 2 := by exact_mod_cast (show (u : ℝ) < 2 by linarith)
  omega

theorem weighted_trace {j : Fin l} (hj : P.L.S.incident P.u j) (A : Arm G)
    (spec : ∀ t a v, A.Attains t a v ↔ P.realize (.inr j) t a v)
    (t : Transfer) {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (trace : ∀ h, f h ∘ P.L.trace j = t)
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1)
    (large : (m : ℝ) < ∑ h, w h) : A.Can ((m : ℤ) • t) := by
  let c := (m : ℝ) / ∑ h, w h
  have pos : 0 < ∑ h, w h := lt_of_le_of_lt (by positivity) large
  have lo : 0 ≤ c := by unfold c; positivity
  have hi : c ≤ 1 := (div_le_one pos).mpr large.le
  let y := c • ∑ h, w h • realGain (f h)
  have val (a) : y a = c * ∑ h, w h * (f h a : ℝ) := by
    simp [y, Finset.sum_apply, realGain]
  have ker : realMatrix D.E *ᵥ y = 0 := by
    unfold y
    rw [mulVec_smul, mulVec_sum]
    suffices (∑ h, realMatrix D.E *ᵥ (w h • realGain (f h))) = 0 by rw [this, smul_zero]
    apply sum_eq_zero
    intro h _
    rw [mulVec_smul, real_image, (work h).ker]
    ext
    simp [realGain]
  obtain ⟨x, hx, near⟩ := round_kernel D.tu D.full y ker
  have legal : P.Legal (.inr j) x := by
    refine ⟨hx, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      apply binary_entry (near _)
      · rw [val]
        exact mul_nonneg lo (sum_nonneg fun h _ ↦
          mul_nonneg (nn h) (by exact_mod_cast (work h).pos i))
      · rw [val]
        exact (mul_le_of_le_one_right lo (load i)).trans hi
    · intro a ha
      have off := (mem_filter.mp ha).2.2
      apply exact_entry (near a)
      rw [val, Int.cast_zero]
      simp [fun h ↦ (work h).on a off]
  have eq : P.signal (.inr j) x = (m : ℤ) • t := by
    rw [signal, ite_eq_left hj]
    funext i
    apply exact_entry (near (P.L.trace j i))
    have coord (h) : f h (P.L.trace j i) = t i := congrFun (trace h) i
    simp only [val, coord, ← sum_mul, ← mul_assoc, Pi.smul_apply, smul_eq_mul,
      Int.cast_mul, Int.cast_natCast]
    rw [show c * ∑ h, w h = (m : ℝ) from div_mul_cancel₀ _ pos.ne']
  obtain ⟨u, lift, tr, _⟩ := (spec _ _ _).mpr
    (show P.realize (.inr j) _ (P.pay (.inr j) x).1 (P.pay (.inr j) x).2 from
      ⟨x, legal, eq, rfl⟩)
  exact ⟨u, lift, tr⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.Node

/-!
# Excessive mass on an incident side forces a high direction

The weighted family provides the positive multiple. The opposite supply
bound leaves more than `m` atoms in the other direction, so applying
the same rounding lemma with unit weights gives the negative multiple.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Node

open Finset Matrix Gain
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l) {d C k s m : ℕ} {B : Finset (Fin n)}

theorem common_trace_load (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (bound : B.card ≤ s) (cap : D.Cap P.R k) {j : Fin l} (hj : P.L.S.incident P.u j)
    (A : Arm G) (spec : ∀ t a v, A.Attains t a v ↔ P.realize (.inr j) t a v)
    (t : Transfer) (root : Root t) (low : ¬ A.High m t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (trace : ∀ h, f h ∘ P.L.trace j = t)
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, w h) ≤ ((d * ((s + 2) * (C + 1) + k + m) : ℕ) : ℝ) := by
  by_contra! large
  apply low
  constructor
  · apply P.weighted_trace hj A spec t f w work trace nn load
    refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) large
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hd)
  · obtain ⟨q, g, good, unit, mass⟩ := oppositeSupply D P.R B hd center sealed cap
      (P.L.trace j) t (P.L.balanced j) root f w work trace nn load
    have many : m < q := by
      by_contra! small
      apply large.not_ge
      refine mass.trans ?_
      push_cast
      gcongr
    rw [neg_smul, ← smul_neg]
    apply P.weighted_trace hj A spec (-t) g (fun _ ↦ 1)
      (fun i ↦ (good i).1) (fun i ↦ (good i).2.2.1) (fun _ ↦ zero_le_one)
    · intro a
      simp only [one_mul]
      exact_mod_cast unit a
    · simpa using (Nat.cast_lt (α := ℝ)).mpr many

theorem branch_load (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (bound : B.card ≤ s) (cap : D.Cap P.R k) (j : Fin l)
    (A : Arm G) (spec : ∀ t a v, A.Attains t a v ↔ P.realize (.inr j) t a v)
    (t : Transfer) (root : Root t) (low : ¬ A.High m t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (nn : ∀ h, 0 ≤ w h)
    (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, if P.signal (.inr j) (f h) = t then w h else 0) ≤
      ((d * ((s + 2) * (C + 1) + k + m) : ℕ) : ℝ) := by
  by_cases hj : P.L.S.incident P.u j
  case neg =>
    simp only [signal, ite_eq_right hj, ite_eq_right root.2.2.symm, sum_const_zero]
    positivity
  let S := univ.filter fun h ↦ P.signal (.inr j) (f h) = t
  rw [← sum_filter]
  change ∑ h ∈ S, w h ≤ _
  rw [← sum_attach S w]
  apply P.common_trace_load hd center sealed bound cap hj A spec t root low
    (fun h : S ↦ f h) (fun h ↦ w h) (fun h ↦ work h) _ (fun h ↦ nn h)
  · intro a
    let cost (h : H) := w h * (f h (D.π a) : ℝ)
    change (∑ h ∈ S.attach, cost h.val) ≤ 1
    rw [sum_attach]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_).trans (load a)
    exact fun h _ _ ↦ mul_nonneg (nn h) (by exact_mod_cast (work h).pos a)
  · intro h
    simpa only [signal, ite_eq_left hj] using (mem_filter.mp h.property).2

end GroupOptimization.DeltaModularIP.Shared.Packing.Node

/-!
# A uniform bound for a low transfer at any device

A nonzero reading of an original port spends its full binary coordinate.
At a branch the opposite supply estimate controls the mass separately
for each nonzero trace that is not high.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Node

open Finset Matrix Gain
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l) {d C k s m : ℕ} {B : Finset (Fin n)}

private theorem original_load (a : Fin N) {t : Transfer} (root : Root t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (atom : ∀ h, Atom D.E (f h))
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, if P.signal (.inl a) (f h) = t then w h else 0) ≤ 1 := by
  refine (sum_le_sum ?_).trans (load a)
  intro h _
  split
  · rename_i trace
    have nz : f h (D.π a) ≠ 0 := by
      intro zero
      apply root.2.2
      rw [← trace]
      funext i
      fin_cases i <;> simp [signal, clip, zero]
    have lo := (work h).pos a
    have hi := (abs_le.mp ((atom h).unit (D.π a))).2
    have one : f h (D.π a) = 1 := by omega
    simp [one]
  · exact mul_nonneg (nn h) (by exact_mod_cast (work h).pos a)

theorem low_load (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (bound : B.card ≤ s) (cap : D.Cap P.R k) (r : Fin N ⊕ Fin l) (A : Arm G)
    (spec : ∀ t a v, A.Attains t a v ↔ P.realize r t a v)
    (t : Transfer) (root : Root t) (low : ¬ A.High m t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (atom : ∀ h, Atom D.E (f h))
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, if P.signal r (f h) = t then w h else 0) ≤
      ((d * ((s + 2) * (C + 1) + k + m) + 1 : ℕ) : ℝ) := by
  rcases r with a | j
  · refine (P.original_load a root f w work atom nn load).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (by positivity)
  · refine (P.branch_load hd center sealed bound cap j A spec t root low f w work nn load).trans ?_
    exact Nat.cast_le.mpr (Nat.le_succ _)

end GroupOptimization.DeltaModularIP.Shared.Packing.Node

/-!
# Reading every pair of an occurrence

For three cyclic positions, every distinct pair is consecutive in one
of the two directions. Choose the trace index once for that pair. The
same index then bounds the difference for every displayed signal.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

variable (h : D.Valid (.cographic v G) K P) (base : Fin v)
include h base

private theorem pair_index (i : I) (x y : Fin v) :
    ∃ j : Fin 3, x ∈ occ D G base i → y ∈ occ D G base i →
      ∀ p : Fin v → ℤ, |p y - p x| ≤ |D.read (tension G p) i j| := by
  by_cases hx : x ∈ occ D G base i
  case neg => exact ⟨0, fun h ↦ (hx h).elim⟩
  by_cases hy : y ∈ occ D G base i
  case neg => exact ⟨0, fun _ h ↦ (hy h).elim⟩
  obtain ⟨s, _, rfl⟩ := mem_image.mp hx
  obtain ⟨t, _, rfl⟩ := mem_image.mp hy
  have cycle : ∀ j l : Fin 3, j = l ∨ j = l - 1 ∨ l = j - 1 := by decide
  rcases cycle s t with eq | eq | eq
  · subst s
    exact ⟨0, fun _ _ p ↦ by rw [sub_self, abs_zero]; exact abs_nonneg _⟩
  · refine ⟨t, fun _ _ p ↦ ?_⟩
    rw [read_tension h base, eq, abs_sub_comm]
  · refine ⟨s, fun _ _ p ↦ ?_⟩
    rw [read_tension h base, eq]

private theorem charge {y : Fin n → ℝ} {z : Fin a → ℤ}
    (tiny : ∀ i, Tiny (D.read z i)) (paid : ∀ i j, D.read z i j ≠ 0 → |y (D.tag i j)| = 1)
    {p : Fin v → ℤ} (eq : ∀ i, D.read (tension G p) i = D.read z i)
    (i : I) (x w : Fin v) (hx : x ∈ occ D G base i) (hw : w ∈ occ D G base i) :
    (p w : ℝ) - p x ≤ |y (D.tag i (pair_index h base i x w).choose)| := by
  let j := (pair_index h base i x w).choose
  have b : |p w - p x| ≤ |D.read (tension G p) i j| :=
    (pair_index h base i x w).choose_spec hx hw p
  rw [eq] at b
  have le : (p w : ℝ) - p x ≤ ((|D.read z i j| : ℤ) : ℝ) := by
    exact_mod_cast (le_abs_self _).trans b
  apply le.trans
  by_cases hz : D.read z i j = 0
  · rw [hz, abs_zero, Int.cast_zero]
    exact abs_nonneg _
  · rw [paid i j hz]
    exact_mod_cast tiny i j

theorem signals :
    ∃ tag : I → Fin v → Fin v → Fin n,
      ∀ y, P y → ∃ p : Fin v → ℤ, @Increases _ (order D G) p ∧
        ∀ i, ∀ x ∈ occ D G base i, ∀ w ∈ occ D G base i, (p w : ℝ) - p x ≤ |y (tag i x w)| := by
  refine ⟨fun i x w ↦ D.tag i (pair_index h base i x w).choose, ?_⟩
  intro y hy
  obtain ⟨z, feasible, tiny, paid⟩ := h.visible y hy
  obtain ⟨i, cost⟩ := h.nontrivial z feasible
  obtain ⟨q, hq⟩ := feasible.1
  have hz : z = tension G q := funext hq
  obtain ⟨p, tie, same⟩ := normalize h base q
  rw [← hz] at same
  have fit : Fits D G p := by
    refine ⟨tie, fun l ↦ ?_⟩
    rw [same]
    exact ⟨feasible.2.1 l, tiny l⟩
  rw [← same] at cost
  refine ⟨p, ⟨fun _ _ le ↦ le p fit, paid_increase h base fit cost⟩, ?_⟩
  exact fun l x hx w hw ↦ charge h base tiny paid same l x w hx hw

end GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

/-!
# From cographic ports to an order display

Use the comparison preorder on the existing vertices and one occurrence
per slot. Tied centers do not introduce extra extreme classes. If there
are no signals to display, the empty preorder suffices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Assembly StarRefinement OrderPort

private theorem empty_order_display {K n : ℕ} {P : (Fin n → ℝ) → Prop}
    (empty : ¬ ∃ y, P y) : OrderDisplay K P := by
  refine ⟨0, 0, inferInstance, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · intro m U up _
    by_cases pos : 0 < m
    · obtain ⟨x, _⟩ := (up ⟨0, pos⟩).2.1
      exact Fin.elim0 x
    omega
  · exact ⟨∅, ∅, by simp, by simp, fun x ↦ Fin.elim0 x⟩
  · exact fun y hy ↦ (empty ⟨y, hy⟩).elim

theorem orderPorts : OrderPorts := by
  intro I _ a n v K D G P h
  by_cases seen : ∃ y, P y
  case neg => exact empty_order_display seen
  obtain ⟨y, hy⟩ := seen
  obtain ⟨z, feasible, _⟩ := h.visible y hy
  obtain ⟨i, nonzero⟩ := feasible.2.2
  have vertex : Nonempty (Fin v) := by
    unfold Ports.read at nonzero
    cases eq : D.slot i with
    | empty => rw [eq] at nonzero; exact (nonzero rfl).elim
    | single e => exact ⟨G.tail e⟩
    | triple f => exact ⟨G.tail (f 0)⟩
  obtain ⟨base⟩ := vertex
  obtain ⟨tag, signal⟩ := signals h base
  let f := (Fintype.equivFin I).symm
  refine ⟨v, Fintype.card I, order D G, occ D G base ∘ f, tag ∘ f, ?_, extremes h base, ?_⟩
  · intro m U proper unique
    apply cut_bound h base m U proper
    intro l
    obtain ⟨j, rfl⟩ := f.surjective l
    exact unique j
  · intro w hw
    obtain ⟨p, inc, read⟩ := signal w hw
    exact ⟨p, inc, fun j ↦ read (f j)⟩

end GroupOptimization.DeltaModularIP.Shared.Packing
