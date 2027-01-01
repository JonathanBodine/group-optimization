import GeneralDeltaIP.Paper3.KpCharge

/-!
# Marking disjoint targets with a single family of physical choices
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

def cell (t : E → E) (i : E) : Bits E →ₗ[ZMod 2] Bits E :=
  Pair.Presentation.mask (t ⁻¹' {i})

def response (c : ∀ i, Choice X t f g R Y i) :=
  ∑ i, (c i).resp.comp (cell t i)

def target (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (R : Set M) (w : Bits E) : Set (M ⊕ E) :=
  {x | Sum.elim (fun a ↦ a ∈ locations X t f R w ∧ ∀ i ∈ busy X t w,
      a ∈ sees X t f R i → ¬(sees X t f R i).Nontrivial)
    (fun i ↦ i ∈ busy X t w ∧ (sees X t f R i).Nontrivial) x}

def key (T : E → Set M) (i : E) : M ⊕ E :=
  if h : (T i).Nonempty ∧ ¬(T i).Nontrivial then .inl h.1.choose else .inr i

omit [Fintype M] [Fintype E] in
theorem key_single {T : E → Set M} (ha : a ∈ T i) (h : ¬(T i).Nontrivial) :
    key T i = .inl a := by
  have hh : (T i).Nonempty ∧ ¬(T i).Nontrivial := ⟨⟨a,ha⟩,h⟩
  simp only [key,dite_eq_left hh]
  exact congrArg Sum.inl ((Set.not_nontrivial_iff.mp h) hh.1.choose_spec ha)

omit [Fintype M] [Fintype E] in
theorem key_many {T : E → Set M} (h : (T i).Nontrivial) : key T i = .inr i := by
  simp [key,h]

omit [Fintype E] in
theorem cell_sub : support (cell t i w) ⊆ t ⁻¹' {i} := Set.support_indicator_subset ..

omit [Fintype E] in
theorem cell_mem (hi : i ∉ busy X t w) : cell t i w ∈ privateSpace X t i :=
  Section.mem.mpr ⟨not_not.mp hi,cell_sub⟩

omit [Fintype E] in
theorem cell_active (hi : i ∈ busy X t w) : cell t i w ∉ privateSpace X t i :=
  fun h ↦ hi (Section.mem.mp h).1

theorem ordinary_off (c : Choice X t f g R Y i) (ha : a ∉ sees X t f R i) :
    c.resp w (.inl a) = 0 := by
  by_contra nz
  rcases c.support _ nz with ⟨b,hb,e⟩|bad
  · exact ha (Sum.inl.inj e ▸ hb)
  exact Sum.inl_ne_inr bad

theorem center_off (c : Choice X t f g R Y i) {j : E} (ne : j ≠ i) :
    c.resp w (.inr j) = 0 := by
  by_contra nz
  rcases c.support _ nz with ⟨b,_,e⟩|eq
  · exact Sum.inl_ne_inr e
  exact ne (Sum.inr.inj eq)

theorem center_read (c : ∀ i, Choice X t f g R Y i) (w : Bits E) (i : E) :
    response c w (.inr i) = (c i).resp (cell t i w) (.inr i) := by
  simp only [response,LinearMap.sum_apply,LinearMap.comp_apply,Finset.sum_apply]
  exact Fintype.sum_eq_single _ (fun j ne ↦ center_off _ ne.symm)

theorem key_eq (c d : ∀ i, Choice X t f g R Y i) {v : M ⊕ E}
    (hv : v ∈ target X t f R w)
    (same : ∀ i, key (sees X t f R) i = v → c i = d i) :
    response c w v = response d w v := by
  rcases v with a|i
  · simp only [response,LinearMap.sum_apply,LinearMap.comp_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases active : i ∈ busy X t w
    · by_cases hit : a ∈ sees X t f R i
      · rw [same i (key_single hit (hv.2 i active hit))]
      rw [ordinary_off _ hit,ordinary_off _ hit]
    rw [(c i).conserve _ (cell_mem active),(d i).conserve _ (cell_mem active)]
  rw [center_read,center_read,same i (key_many hv.2)]

theorem quiet_price (c : ∀ i, Choice X t f g R Y i) (ha : a ∈ R)
    (no : ∀ i ∈ busy X t w, a ∉ sees X t f R i) :
    response c w (.inl a) = f (quiet X t w) a := by
  have eq := congrArg f (Pair.CellGraph.splitCells t (quiet X t w))
  rw [← eq,map_sum,Finset.sum_apply]
  simp only [response,LinearMap.sum_apply,LinearMap.comp_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases active : i ∈ busy X t w
  · have zero : (t ⁻¹' {i}).indicator (quiet X t w) = 0 := by
      ext e
      by_cases hit : t e = i <;> simp [hit,quiet,active]
    rw [ordinary_off _ (no _ active),zero,map_zero,Pi.zero_apply]
  have keep : (t ⁻¹' {i}).indicator (quiet X t w) = cell t i w := by
    change _ = (t ⁻¹' {i}).indicator w
    ext e
    by_cases hit : t e = i <;> simp [hit,quiet,active]
  rw [(c i).conserve _ (cell_mem active),keep]
  exact Set.indicator_of_mem ha _

theorem change_one (c : ∀ i, Choice X t f g R Y i) (d e : Choice X t f g R Y i)
    {v : M ⊕ E} (diff : d.resp (cell t i w) v ≠ e.resp (cell t i w) v) :
    response (Function.update c i d) w v ≠ response (Function.update c i e) w v := by
  simp only [response,LinearMap.sum_apply,LinearMap.comp_apply,Finset.sum_apply]
  apply sub_ne_zero.mp
  rw [← Finset.sum_sub_distrib,Fintype.sum_eq_single i,Function.update_self,Function.update_self]
  · exact sub_ne_zero.mpr diff
  intro j ne
  simp [ne]

theorem can_mark (vis : Visible X t f g R Y) {v : M ⊕ E} (hv : v ∈ target X t f R w) :
    ∃ c : ∀ i, Choice X t f g R Y i, response c w v ≠ 0 := by
  let c := fun i ↦ Classical.choice (nonempty vis i)
  rcases v with a|i
  · by_cases no : ∀ i ∈ busy X t w, a ∉ sees X t f R i
    · refine ⟨c,?_⟩
      rcases hv.1 with h|h
      · rw [quiet_price c h.2 no]
        exact h.1
      obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp h
      exact (no i hi hit).elim
    push Not at no
    obtain ⟨i,hi,hit⟩ := no
    have mark := charge vis i _ cell_sub (cell_active hi) a hit
    rw [ite_eq_right (hv.2 i hi hit)] at mark
    obtain ⟨d,e,diff⟩ := mark
    by_contra! all
    exact change_one c d e diff ((all _).trans (all _).symm)
  obtain ⟨a,ha⟩ := hv.2.nonempty
  have mark := charge vis i _ cell_sub (cell_active hv.1) a ha
  rw [ite_eq_left hv.2] at mark
  obtain ⟨d,hit⟩ := mark
  refine ⟨Function.update c i d,?_⟩
  rw [center_read,Function.update_self,hit]
  exact one_ne_zero

theorem mark_all {A : Type} (vis : Visible X t f g R Y) (h : A → Bits E)
    (z : A → M ⊕ E) (inj : Injective z) (ht : ∀ a, z a ∈ target X t f R (h a)) :
    ∃ c : ∀ i, Choice X t f g R Y i, ∀ a, response c (h a) (z a) ≠ 0 := by
  choose d hit using fun a ↦ can_mark vis (ht a)
  have all : ∃ q : M ⊕ E → ∀ i, Choice X t f g R Y i, ∀ a, q (z a) = d a := by
    let default := fun i ↦ Classical.choice (nonempty vis i)
    refine ⟨Function.extend z d (fun _ ↦ default),?_⟩
    exact fun a ↦ inj.extend_apply _ _ _
  obtain ⟨q,hq⟩ := all
  let c := fun i ↦ q (key (sees X t f R) i) i
  refine ⟨c,?_⟩
  intro a
  rw [key_eq c (d a) (ht a) (fun i eq ↦ by simp [c,eq,hq])]
  exact hit a

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
