import GeneralDeltaChallenges.CliqueScalar

/-! # Recording the gain with a public trace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Scalar

open Relations Module Function
open scoped Classical

variable {E M : Type} {X : Space E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] ZMod 2}

/-- If the gain annihilates the kernel on the component, it is given by
a potential on the public coordinates. -/
theorem potential [Fintype M] (kill : ∀ x ∈ X, f x = 0 → g x = 0) :
    ∃ σ : Bits M, ∀ x ∈ X, g x = f x ⬝ᵥ σ := by
  let r := f.comp X.subtype
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  let h := g.comp (X.subtype.comp q)
  have dot (v : Bits M) : h v = v ⬝ᵥ (fun i ↦ h (Pi.single i 1)) := by
    have expand : v = ∑ i, v i • (Pi.single i 1 : Bits M) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [expand,map_sum]
    simp only [map_smul,smul_eq_mul,dotProduct]
  refine ⟨fun i ↦ h (Pi.single i 1),fun x hx ↦ ?_⟩
  rw [← dot]
  have comp : f (q (f x)) = f x := by
    let a : X := ⟨x,hx⟩
    change r (q (r a)) = r a
    rw [show q (r a) = p (r.rangeRestrict a) from DFunLike.congr_fun hq (r.rangeRestrict a)]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict a))
  have zero := kill (x - q (f x)) (X.sub_mem hx (q _).property)
    (by rw [map_sub,comp,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

def tuple (y : Bits M) (b : ZMod 2) : Bits (Option M) := fun i ↦ i.elim b y

def record (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2) :
    Bits E →ₗ[ZMod 2] Bits (Option M) where
  toFun x := tuple (f x) (g x)
  map_add' x y := by funext i; cases i <;> simp [tuple]
  map_smul' c x := by funext i; cases i <;> simp [tuple]

theorem tuple_eq {y z : Bits M} {b c : ZMod 2} (eq : tuple y b = tuple z c) :
    y = z ∧ b = c :=
  ⟨funext fun i ↦ congrFun eq (some i),congrFun eq none⟩

theorem tuple_ne {y : Bits M} (ny : y ≠ 0) (b : ZMod 2) : tuple y b ≠ 0 :=
  fun eq ↦ ny (funext fun i ↦ congrFun eq (some i))

theorem both {u : Bits E} (hu : u ∈ X) (fu : f u = 0) (gu : g u ≠ 0)
    {y : Bits M} (hy : y ∈ X.map f) (b : ZMod 2) : tuple y b ∈ X.map (record f g) := by
  obtain ⟨x,hx,rfl⟩ := hy
  have one : g u = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ gu
  refine ⟨x + (b - g x) • u,X.add_mem hx (X.smul_mem _ hu),?_⟩
  change tuple (f _) (g _) = _
  rw [map_add,map_smul,fu,smul_zero,add_zero,map_add,map_smul,one,smul_eq_mul,mul_one,
    add_sub_cancel]

theorem rank [Fintype M] (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] ZMod 2) :
    finrank (ZMod 2) (X.map (record f g)) ≤ finrank (ZMod 2) (X.map f) + 1 := by
  let Y := X.map (record f g)
  have mem (z : Y) : z.val ∘ some ∈ X.map f := by
    obtain ⟨x,hx,eq⟩ := z.property
    exact ⟨x,hx,funext fun i ↦ congrFun eq (some i)⟩
  let split (z : Y) : ↥(X.map f) × ZMod 2 := (⟨z.val ∘ some,mem z⟩,z.val none)
  have inj : Injective split := by
    intro a b eq
    apply Subtype.ext
    funext i
    cases i with
    | none => exact congrArg Prod.snd eq
    | some i => exact congrFun (congrArg Subtype.val (congrArg Prod.fst eq)) i
  have size := Fintype.card_le_of_injective split inj
  rw [Fintype.card_prod,Module.card_eq_pow_finrank (K := ZMod 2) (V := Y),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(X.map f)),ZMod.card,← pow_succ] at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size

end GroupOptimization.GeneralDeltaIP.Clique.Scalar
