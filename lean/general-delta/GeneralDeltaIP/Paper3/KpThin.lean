import GeneralDeltaIP.Paper3.KpQuotient

/-! # Keeping the specified clique in a bounded extension of the row space -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {j l n s : ℕ} {A R V₀ V₁ : Space E} {Q P : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin j)}
    {e : Edge n → E}

open Replication

omit [Fintype E] in
theorem read_edges (spec : Specified U e P) (x : Bits E) (hx : x ∈ center U P) :
    ∃ p, ∀ i, x (e i) = difference n p i := by
  have mem : read (ZMod 2) e x ∈ copies (center U P) e := mem_copies.mpr ⟨x,hx,rfl⟩
  obtain ⟨p,eq⟩ := spec.2.2.le mem
  exact ⟨p,fun i ↦ (congrFun eq i).symm⟩

omit [Fintype E] in
theorem lift_edges (spec : Specified U e P) (p : Bits (Fin n)) :
    ∃ x ∈ center U P, ∀ i, x (e i) = difference n p i := by
  have mem : difference n p ∈ copies (center U P) e := spec.2.2.ge ⟨_,rfl⟩
  obtain ⟨x,hx,eq⟩ := mem_copies.mp mem
  exact ⟨x,hx,fun i ↦ congrFun eq i⟩

/- A common additive shift on the edges of a clique vanishes on pinning a
triangle. Arbitrary potentials on the remaining vertices still extend. -/
omit [Fintype E] in
theorem fixed_triangle {q : Edge (s+3) → E} (spec : Specified U q P) (le : U ≤ V₀)
    (constant : ∀ x ∈ center V₀ P, ∃ p c, ∀ i, x (q i) = difference (s+3) p i + c) :
    ∃ J, Specified V₀ (q ∘ onEdges (Fin.castAddOrderEmb 3 (n := s))) J := by
  let a := Fin.castAddOrderEmb 3 (n := s)
  let b := Fin.natAddOrderEmb s (m := 3)
  let J := P ∪ Set.range (q ∘ onEdges b)
  refine ⟨J,specified_of ?_ ?_⟩
  · intro x hx
    have val := ((mem_center_iff ..).mp hx).2
    obtain ⟨p,c,eq⟩ := constant x ((mem_center_iff ..).mpr ⟨hx.1,fun i hi ↦ val i (.inl hi)⟩)
    have zero (i j : Fin 3) (lt : i < j) : p (b i) - p (b j) + c = 0 := by
      let e := onEdges b ⟨(i,j),lt⟩
      exact (eq e).symm.trans (val _ (.inr ⟨⟨(i,j),lt⟩,rfl⟩))
    have vanish : c = 0 := by
      linear_combination zero 0 1 (by decide) + zero 1 2 (by decide) - zero 0 2 (by decide)
    refine ⟨p ∘ a,fun i ↦ ?_⟩
    rw [Function.comp_apply,eq,vanish,add_zero]
    rfl
  intro p
  let u := extend a p 0
  have off (i) : u (b i) = 0 := by
    apply extend_apply'
    rintro ⟨j,eq⟩
    have h : j.val = s + i.val := congrArg Fin.val eq
    omega
  obtain ⟨x,hx,eq⟩ := lift_edges spec u
  refine ⟨x,(mem_center_iff ..).mpr ⟨le hx.1,?_⟩,fun i ↦ ?_⟩
  · rintro j (hj | ⟨i,rfl⟩)
    · exact ((mem_center_iff ..).mp hx).2 j hj
    rw [Function.comp_apply,eq]
    change u (b i.val.1) - u (b i.val.2) = 0
    rw [off,off,sub_zero]
  rw [Function.comp_apply,eq]
  change u (a i.val.1) - u (a i.val.2) = _
  unfold u
  rw [a.injective.extend_apply,a.injective.extend_apply]
  rfl

def thinSize (j s : ℕ) := Elementary.pairs (Fintype.card (Bits (Fin (2^j)))) (s+3)

theorem thin_extension (spec : Specified U e P) (le : U ≤ V₀)
    (near : distance U V₀ ≤ j) (large : thinSize j s ≤ n) :
    ∃ (a : Fin s ↪o Fin n) (J : Set E), Specified V₀ (e ∘ onEdges a) J := by
  let Y := center U P
  let Z := center V₀ P
  have sub : Y ≤ Z := inf_le_inf le le_rfl
  have cost : distance Y Z ≤ j := (distance_inf_le ..).trans near
  obtain ⟨D,dim,sum⟩ := quotient_words (dual_antitone sub)
    (show distance (dual Z) (dual Y) ≤ j by rw [distance_dual,distance_comm]; exact cost)
  have cover : Y ⊔ D = Z := by simpa only [dual_inf,dual_dual] using congrArg dual sum
  obtain ⟨pad⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card (Fin (2^j)) by
      rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) dim)
  let color (i k : Fin n) : Bits (Fin (2^j)) :=
    if lt : i < k then extend pad (fun x : D ↦ x.val (e ⟨(i,k),lt⟩)) 0 else 0
  obtain ⟨a,c,same⟩ := Extraction.select (n := s+2) color large
  have constant (x) (hx : x ∈ center V₀ P) :
      ∃ p b, ∀ i, x ((e ∘ onEdges a) i) = difference (s+3) p i + b := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (cover.ge hx)
    obtain ⟨p,hp⟩ := read_edges spec y hy
    refine ⟨p ∘ a,c (pad ⟨z,hz⟩),fun i ↦ ?_⟩
    have val := congrFun (same _ _ i.property) (pad ⟨z,hz⟩)
    unfold color at val
    rw [dite_eq_left (a.strictMono i.property),pad.injective.extend_apply] at val
    rw [Function.comp_apply,Pi.add_apply,hp]
    exact congrArg (_ + ·) val
  obtain ⟨J,h⟩ := fixed_triangle (spec.thin a) le constant
  exact ⟨(Fin.castAddOrderEmb 3).trans a,J,h⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
