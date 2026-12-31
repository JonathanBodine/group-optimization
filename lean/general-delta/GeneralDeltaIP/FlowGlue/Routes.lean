import GeneralDeltaIP.FlowGlue.Linear

/-! # Feasibility and relative price of integral routes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

def weights (D : Fin s → Gadget) := pack D fun i ↦ (D i).cost

def Realizes (D : Fin s → Gadget) (T : Fin s → Menu G) (u : E D → ℤ) (x : Pick T) :=
  ∀ i, (D i).Allowed (part u i) ∧ (D i).key (part u i) = (T i).q (x i)

def Read (D : Gadget) (M : Menu G) (u : Fin D.m → ℤ) (j : Fin M.size) :=
  D.key u = M.q j ∧ M.c j ≤ D.price u

structure Base (D : Fin s → Gadget) (T : Fin s → Menu G) (u : E D → ℤ) (x : Pick T) : Prop where
  valid : Realizes D T u x
  cheap : ∀ i, (T i).c (x i) ≤ (D i).price (part u i)

theorem bit_iff {z : ℤ} : Bit z ↔ z = 0 ∨ z = 1 := by unfold Bit; omega

omit [AddCommGroup G] in
theorem Realizes.binary (h : Realizes D T u x) : bits u := by
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := (blocks (widths D)).e.symm.surjective j
  exact bit_iff.mp ((h i).1.1 k)

theorem Setup.allowed (p : Setup A D) (bit : bits u) (ok : flux p.graph u = target A D d)
    (i) : (D i).Allowed (part u i) :=
  ⟨fun _ ↦ bit_iff.mpr (bit _),private_net p ok i⟩

theorem Realizes.at_node (h : Realizes D T u x) (ok : Valid A T r) (i) :
    piece A D i (part u i) + boundary A D i (D i).base =
      extend D (emit (A i) ((T i).q (x i))) := by
  rw [piece_allowed _ (h i).1,(h i).2]
  exact place_extend fun k e ↦ ok.missing _ _ e _

theorem Realizes.equations (h : Realizes D T u x) (p : Setup A D) (ok : Valid A T r) :
    flux p.graph u = target A D d ↔ total A T x = d := by
  rw [target,eq_sub_iff_add_eq,global,← sum_add_distrib]
  simp_rw [h.at_node ok]
  rw [extend_sum,(extend_inj D).eq_iff]
  rfl

omit [AddCommGroup G] in
theorem route (ok : ∀ i, (D i).Valid (T i)) (y : Pick T) :
    ∃ v : E D → ℤ, Realizes D T v y ∧ ∀ i, (D i).price (part v i) ≤ (T i).c (y i) := by
  choose f a b c using fun i ↦ (ok i).route (y i)
  exact ⟨pack D f,fun i ↦ by rw [part_pack]; exact ⟨a i,b i⟩,fun i ↦ by rw [part_pack]; exact c i⟩

theorem prices (D : Fin s → Gadget) (u : E D → ℤ) :
    ∑ i, (D i).price (part u i) = (∑ i, (D i).offset) + weights D ⬝ᵥ u := by
  rw [dotProduct,edges D]
  have he (i j) : weights D (addr D i j) = (D i).cost j :=
    congrFun (part_pack (fun i ↦ (D i).cost) i) j
  simp only [Gadget.price,part,he,sum_add_distrib]

omit [AddCommGroup G] in
theorem Base.compare (base : Base D T u x)
    (le : ∀ i, (D i).price (part v i) ≤ (T i).c (y i)) :
    weights D ⬝ᵥ v - weights D ⬝ᵥ u ≤ cost T y - cost T x := by
  have a := sum_le_sum (s := univ) fun i _ ↦ base.cheap i
  have b := sum_le_sum (s := univ) fun i _ ↦ le i
  rw [prices] at a b
  unfold cost
  omega

theorem piece_change (h : Realizes D T u x) (g : Realizes D T v y) (ok : Valid A T r) (i) :
    piece A D i (part v i) - piece A D i (part u i) =
      extend D (emit (A i) ((T i).q (y i) - (T i).q (x i))) := by
  have he := congrArg₂ (· - ·) (g.at_node ok i) (h.at_node ok i)
  rw [add_sub_add_right_eq_sub] at he
  rw [he]
  ext j
  simp only [emit,extend,Pi.sub_apply,sub_smul,sum_sub_distrib]
  cases (full n (sizes D)).e j <;> simp

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
