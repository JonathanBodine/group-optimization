import GeneralDeltaIP.Paper3.KpChargeEdges

/-!
# Physical edges of the complete graph and their territory prices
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

variable {q : Arc (Fin m) → E} {h : Bits (M ⊕ E)}

def displays (s : ∀ i, Legs c r i) (P : Fin m → Set (M ⊕ E)) (q : Arc (Fin m) → E) :=
  ∀ d, ∃ a ∈ P d.val.1, ∃ b ∈ P d.val.2, ∃ l,
    (stars (sees X t f R)).adj a b l ∧ arm s a b = some (q d)

def prices (q : Arc (Fin m) → E) (x : Bits E) (v : Bits (Fin m)) :=
  ∀ d, x (q d) = v d.val.1 + v d.val.2

theorem labels (s : ∀ i, Legs c r i)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r) :
    ∃ q, displays s P q := by
  have one (d : Arc (Fin m)) : ∃ e, ∃ a ∈ P d.val.1, ∃ b ∈ P d.val.2, ∃ l,
      (stars (sees X t f R)).adj a b l ∧ arm s a b = some e := by
    obtain ⟨l,a,ha,b,hb,edge⟩ := part.full.2.2.2 _ _ d.property
    cases lab : arm s a b with
    | some e => exact ⟨e,a,ha,b,hb,l,edge,lab⟩
    | none =>
      have eq := play_reads s (Pi.single d.val.1 1) _ (part.inside _ ha) _ (part.inside _ hb) l edge
      rw [lab,Function.comp_apply,Function.comp_apply,part.branch _ _ ha,part.branch _ _ hb,
        Pi.single_eq_same,Pi.single_eq_of_ne d.property.symm,add_zero] at eq
      exact (zero_ne_one eq).elim
  exact Classical.axiomOfChoice one

theorem territory_prices (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (off : ∀ e ∈ pins s, x e = 0) (edges : Reads s x h) :
    ∃ v, Set.EqOn h (v ∘ r) (body (sees X t f R) R) := by
  choose a ha using part.full.1
  refine ⟨fun i ↦ h (a i),?_⟩
  intro b hb
  let j := r b
  let S := {y ∈ P j | h y = h (a j)}
  have path := part.full.2.2.1 j _ (ha j) _ (part.owner _ hb)
  have step : ∀ y ∈ S, ∀ z ∈ P j, ∀ l, (stars (sees X t f R)).adj y z l → z ∈ S := by
    intro y hy z hz l edge
    have ys := part.inside _ hy.1
    have zs := part.inside _ hz
    have eq := (edges _ ys _ zs l edge).symm.trans (zero_inside s off ys zs edge
      ((part.branch j _ hy.1).trans (part.branch j _ hz).symm))
    exact ⟨hz,((by decide : ∀ x y : ZMod 2, x+y = 0 → y = x) _ _ eq).trans hy.2⟩
  exact (Toggle.traverse path (show a j ∈ S from ⟨ha j,rfl⟩) step).2

theorem display_read (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (lab : displays s P q) (edges : Reads s x h) {v : Bits (Fin m)}
    (eq : Set.EqOn h (v ∘ r) (body (sees X t f R) R)) : prices q x v := by
  intro d
  obtain ⟨a,ha,b,hb,l,edge,label⟩ := lab d
  have ys := part.inside _ ha
  have zs := part.inside _ hb
  have read := edges _ ys _ zs l edge
  rw [label,eq ys,eq zs,Function.comp_apply,Function.comp_apply,part.branch _ _ ha,
    part.branch _ _ hb] at read
  exact read

theorem realize_prices (dualEq : dual W = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (lab : displays s P q) (hx : x ∈ center W (pins s)) : ∃ v, prices q x v := by
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
  obtain ⟨p,u,tr⟩ := (mem_iff_traced dualEq).mp mem
  obtain ⟨h,edges,_⟩ := reads s tr (fun _ he ↦ off _ (pin_sub s he))
  obtain ⟨v,eq⟩ := territory_prices part off edges
  exact ⟨v,display_read part lab edges eq⟩

theorem zero_row (vis : Visible X t f g R Y)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (lab : displays s P q) (off : ∀ e ∈ pins s, x e = 0)
    (tr : Traced X f g x p 0) (zero : Set.EqOn p 0 Y) (ha : a ∈ R) (base : p a = 0)
    (none : ∀ d, x (q d) = 0) : x = 0 := by
  have pinsOff := fun e he ↦ off e (pin_sub s he)
  obtain ⟨h,edges,uses⟩ := reads s tr pinsOff
  obtain ⟨v,eq⟩ := territory_prices part off edges
  have read := display_read part lab edges eq
  have mem : Sum.inl a ∈ body (sees X t f R) R := ha
  have root : v (r (.inl a)) = 0 := (eq mem).symm.trans ((uses _).trans base)
  have zeroV (j) : v j = 0 := by
    by_cases same : j = r (.inl a)
    · exact same.symm ▸ root
    let d : Arc (Fin m) := ⟨(j,r (.inl a)),same⟩
    have eq : v j + v (r (.inl a)) = 0 := (read d).symm.trans (none d)
    rwa [root,add_zero] at eq
  exact recover_zero vis s tr pinsOff zero edges uses
    (fun _ hy ↦ (eq hy).trans (zeroV _))

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
