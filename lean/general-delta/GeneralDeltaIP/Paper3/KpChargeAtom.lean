import GeneralDeltaIP.Paper3.KpChargeSteer

/-!
# Retaining one physical label on an elementary word
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} {k : ℕ} {X Z : Space E} {D : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R T Y : Set M} {i e : E} {x y w : Bits E} {a b c : M}

theorem elementary_values (ex : Pair.Elementary X x) (mem : y ∈ center X (support x)ᶜ) :
    y = 0 ∨ y = x := by
  by_cases ny : y = 0
  · exact .inl ny
  obtain ⟨hy,sub⟩ := Section.mem.mp mem
  exact .inr (bits_equal (Set.Subset.antisymm sub (ex.2.2 y hy ny sub)))

theorem residual_slots (hx : x ∈ X) (nz : x ≠ 0) (sub : support w ⊆ support x)
    (active : w ∉ center X (support x)ᶜ) :
    ∃ e ∈ support x, ∃ d ∈ support x, w e ≠ w d := by
  by_contra! same
  obtain ⟨e,he⟩ := Function.ne_iff.mp nz
  change x e ≠ 0 at he
  have eq : w = w e • x := by
    ext i
    by_cases hi : x i ≠ 0
    · rw [Pi.smul_apply,smul_eq_mul,nz_one hi,mul_one,same i hi e he]
    have off : w i = 0 := not_ne_iff.mp (fun h ↦ hi (sub h))
    simp [off,not_ne_iff.mp hi]
  exact active (Section.mem.mpr ⟨eq.symm ▸ X.smul_mem _ hx,sub⟩)

def atom (R : Set M) (f : Bits E →ₗ[ZMod 2] Bits M) (x : Bits E) (e : E) :
    Bits E →ₗ[ZMod 2] Bits (M ⊕ E) :=
  (LinearMap.proj e).smulRight (ordinary R f x)

theorem atom_eq (w : Bits E) : atom R f x e w = w e • ordinary R f x := rfl

theorem atom_slot : atom R f x e (Pi.single e 1) = ordinary R f x := by
  rw [atom_eq,Pi.single_eq_same,one_smul]

theorem atom_other {d : E} (ne : d ≠ e) : atom R f x e (Pi.single d 1) = 0 := by
  rw [atom_eq,Pi.single_eq_of_ne ne.symm,zero_smul]

theorem ordinary_pair (ha : a ∈ R) (hb : b ∈ R) (fx : f x = pair a b) :
    ordinary R f x = pair (.inl a) (.inl b) := by
  have sub : support (pair a b) ⊆ R := by
    intro v hv
    rcases mem_pair.mp hv with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ha
    exact hb
  rw [ordinary_eq,fx,Set.indicator_eq_self.mpr sub]
  ext z
  cases z <;> simp [pair,Pi.single_apply]

variable [Fintype E] [Fintype M]

theorem atom_price (hx : x ∈ X) (he : e ∈ support x)
    {p : Bits M} {u : Bits (Fin k)} (tr : Traced (center X (support x)ᶜ) f g y p u)
    (off : ∀ a ∈ support x \ {e}, y a = 0) :
    y e = f x ⬝ᵥ p + g x ⬝ᵥ u := by
  rw [← tr _ (Section.mem.mpr ⟨hx,Set.Subset.rfl⟩)]
  unfold dotProduct
  rw [Fintype.sum_eq_single e]
  · rw [nz_one he,one_mul]
  intro d ne
  by_cases hd : d ∈ support x
  · rw [off d ⟨hd,ne⟩,mul_zero]
  rw [show x d = 0 from not_ne_iff.mp hd,zero_mul]

def CleanWord (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R : Set M) (i : E) (x : Bits E) :=
  ∀ a ∈ sees X t f R i, ∀ b ∈ sees X t f R i, a ≠ b →
    sees X t f R i = {a,b} ∧ f x = pair a b ∧ g x = 0

def atomCore (vis : Visible X t f g R Y) (ex : Pair.Elementary (privateSpace X t i) x)
    (he : e ∈ support x) (clean : CleanWord X t f g R i x) :
    Core (center (privateSpace X t i) (support x)ᶜ) (support x) f g R Y i (sees X t f R i) where
  pins := support x \ {e}
  inside := Set.sdiff_subset
  resp := atom R f x e
  support := by
    intro w d nz
    apply ordinary_support ex.1
    intro zero
    apply nz
    rw [atom_eq,Pi.smul_apply,zero,smul_zero]
  kills := fun _ h ↦ atom_other h.2
  read := by
    intro p zero y tr off
    refine ⟨0,?_⟩
    intro d hd
    by_cases eq : d = e
    · subst d
      rw [atom_slot,ordinary_dot vis zero _ (Section.mem.mp ex.1).1]
      exact atom_price ex.1 he tr off
    rw [atom_other eq,zero_dotProduct]
    exact off d ⟨hd,eq⟩
  conserve := by
    intro y hy
    rcases elementary_values ex hy with rfl|rfl
    · rw [map_zero,map_zero]
    rw [atom_eq,nz_one he,one_smul]
  graph := by
    right
    refine ⟨fun w ↦ ?_,?_⟩
    · rw [atom_eq,ordinary_eq,Pi.smul_apply,Sum.elim_inr,Pi.zero_apply,smul_zero]
    intro a ha b hb ne
    obtain ⟨eq,fx,gx⟩ := clean a ha b hb ne
    refine ⟨eq,e,he,atom_slot.trans (ordinary_pair ha.2 hb.2 fx),?_⟩
    intro p u y tr off
    rw [atom_price ex.1 he tr off,fx,gx,pair_dot,zero_dotProduct,add_zero]

def atomChoice (vis : Visible X t f g R Y) (ex : Pair.Elementary (privateSpace X t i) x)
    (p : Pivot (privateSpace X t i) (t ⁻¹' {i}) (support x))
    (clean : CleanWord X t f g R i x) (he : e ∈ support x) : Choice X t f g R Y i :=
  expand p (atomCore vis ex he clean) vis (Section.mem.mp ex.1).2

theorem atomChoice_eq (vis : Visible X t f g R Y) (ex : Pair.Elementary (privateSpace X t i) x)
    (p : Pivot (privateSpace X t i) (t ⁻¹' {i}) (support x))
    (clean : CleanWord X t f g R i x) (he : e ∈ support x) (w : Bits E) :
    (atomChoice vis ex p clean he).resp w =
      ordinary R f (p.lift w) + p.residue w e • ordinary R f x := rfl

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
