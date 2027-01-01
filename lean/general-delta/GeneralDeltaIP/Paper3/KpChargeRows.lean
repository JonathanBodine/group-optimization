import GeneralDeltaIP.Paper3.KpChargeModel

/-!
# A relation on territory prices and the remaining hub dimension
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i : E} {w : Bits E} {a : M}


open Signed Routing

variable {m : ℕ} {P : Fin m → Set (M ⊕ E)} {r : M ⊕ E → Fin m}
    {c : ∀ i, Choice X t f g R Y i}

variable {W : Space E} {s : ∀ i, Legs c r i} {x : Bits E} {p : Bits M} {u : Bits (Fin k)}

variable {q : Arc (Fin m) → E} {J : Set E}

/-- Include all potentials compatible with the physical complete graph.
Allowing a common additive constant costs at most one extra dimension. -/
def rows (W : Space E) (J : Set E) (q : Arc (Fin m) → E) : Relations.Rel E (Fin m) where
  carrier := {z | phys E _ z ∈ center W J ∧ prices q (phys E _ z) (marks E _ z)}
  zero_mem' := by
    refine ⟨by simp,?_⟩
    intro d
    simp
  add_mem' := by
    intro z z' h h'
    refine ⟨by rw [map_add]; exact Submodule.add_mem _ h.1 h'.1,?_⟩
    intro d
    rw [map_add,map_add,Pi.add_apply,h.2 d,h'.2 d,Pi.add_apply,Pi.add_apply,add_add_add_comm]
  smul_mem' := by
    intro a z h
    refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ h.1,?_⟩
    intro d
    rw [map_smul,map_smul,Pi.smul_apply,h.2 d,Pi.smul_apply,Pi.smul_apply,smul_add]

omit [Fintype E] in
theorem mem_rows {z : Bits (E ⊕ Fin m)} :
    z ∈ rows W J q ↔ phys E _ z ∈ center W J ∧ prices q (phys E _ z) (marks E _ z) := Iff.rfl

theorem potentials (dualEq : dual W = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (lab : displays s P q) :
    Potentials (center W (pins s)) (rows W (pins s) q) q := by
  refine ⟨?_,?_,fun _ h ↦ (mem_rows.mp h).2⟩
  · apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (mem_rows.mp hz).1
    intro x hx
    obtain ⟨v,read⟩ := realize_prices dualEq part lab hx
    exact ⟨Sum.elim x v,mem_rows.mpr ⟨hx,read⟩,rfl⟩
  refine mem_rows.mpr ⟨Submodule.zero_mem _,?_⟩
  intro d
  change (0 : ZMod 2) = 1 + 1
  decide

theorem realize (vis : Visible X t f g R Y)
    (dualEq : dual W = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (lab : displays s P q) (v : Bits (Fin m)) :
    ∃ x ∈ rows W (pins s) q, marks E _ x = v ∧
      ∀ h, h ⬝ᵥ phys E _ x = output c r h ⬝ᵥ v := by
  let y := play c r v
  have prices : prices q y v := display_read part lab (play_reads s v) (Set.eqOn_refl ..)
  exact ⟨Sum.elim y v,mem_rows.mpr ⟨play_center vis dualEq s v,prices⟩,rfl,play_dot _ _ _⟩

theorem trace_diff {x' : Bits E} {p' : Bits M}
    (tr : Traced X f g x p u) (tr' : Traced X f g x' p' u) :
    Traced X f g (x - x') (p - p') 0 := by
  intro z hz
  rw [dotProduct_sub,dotProduct_sub,tr _ hz,tr' _ hz,add_sub_add_right_eq_sub,dotProduct_zero,
    add_zero]

def kernel (W : Space E) (J : Set E) (q : Arc (Fin m) → E) :=
  rows W J q ⊓ LinearMap.ker (marks E (Fin m))

omit [Fintype E] in
theorem kernel_off (z : kernel W J q) :
    phys E _ z.val ∈ center W J ∧ ∀ d, phys E _ z.val (q d) = 0 := by
  obtain ⟨h,off⟩ := z.property
  obtain ⟨mem,read⟩ := mem_rows.mp h
  refine ⟨mem,?_⟩
  intro d
  rw [read d,LinearMap.mem_ker.mp off,Pi.zero_apply,Pi.zero_apply,zero_add]

omit [Fintype E] in
theorem kernel_ext (z z' : kernel W J q) (eq : phys E _ z.val = phys E _ z'.val) : z = z' := by
  have same : marks E _ z.val = marks E _ z'.val :=
    (LinearMap.mem_ker.mp z.property.2).trans (LinearMap.mem_ker.mp z'.property.2).symm
  apply Subtype.ext
  funext b
  rcases b with e|i
  · exact congrFun eq e
  exact congrFun same i

/-- Two zero-price rows with the same hub prices and the same price at
one ordinary vertex agree. No linear choices of prices are needed. -/
theorem kernel_embedding (vis : Visible X t f g R Y)
    (dualEq : dual W = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (lab : displays s P q) (ha : a ∈ R) :
    Nonempty (kernel W (pins s) q ↪ (ZMod 2 × Bits Y × Bits (Fin k))) := by
  let D := kernel W (pins s) q
  let y (z : D) := phys E (Fin m) z.val
  have mem (z : D) := Wing.mem_center_iff.mp (kernel_off z).1
  choose p u tr using fun z : D ↦ (mem_iff_traced dualEq).mp (mem z).1
  let code (z : D) := (p z a,(fun b : Y ↦ p z b.val),u z)
  refine ⟨⟨code,?_⟩⟩
  intro z z' eq
  obtain ⟨base,rest⟩ := Prod.mk.inj eq
  obtain ⟨hub,gain⟩ := Prod.mk.inj rest
  have other := tr z'
  rw [← gain] at other
  apply kernel_ext
  apply sub_eq_zero.mp
  apply zero_row vis part lab _ (trace_diff (tr z) other) _ ha _ _
  · intro e he
    exact sub_eq_zero.mpr (((mem z).2 _ he).trans ((mem z').2 _ he).symm)
  · exact fun b hb ↦ sub_eq_zero.mpr (congrFun hub ⟨b,hb⟩)
  · exact sub_eq_zero.mpr base
  intro d
  exact sub_eq_zero.mpr (((kernel_off z).2 d).trans ((kernel_off z').2 d).symm)

theorem kernel_rank (vis : Visible X t f g R Y)
    (dualEq : dual W = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (lab : displays s P q) (ha : a ∈ R) :
    finrank (ZMod 2) (kernel W (pins s) q) ≤ 1 + Y.ncard + k := by
  obtain ⟨e⟩ := kernel_embedding vis dualEq part lab ha
  have bound := Fintype.card_le_of_injective e e.injective
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(kernel W (pins s) q)),
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,ZMod.card,
    Fintype.card_fin] at bound
  have same : Fintype.card Y = Y.ncard := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [same,← pow_add,← pow_succ'] at bound
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (by convert bound using 2; omega)

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
