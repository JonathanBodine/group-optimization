import GeneralDeltaChallenges.TableCommon
import GeneralDeltaIP.Paper3.BlocksWitness

/-!
# Reachable sets and block tags after termination
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


variable {K E W : Type} [Field K] {P H S T : Set E}
  {D L : Set W} {s : W → Set E} {a b : E → E → K}

def label (X : Set W) : Option W :=
  if h : ∃ i, X = {i} then some h.choose else none

theorem label_single (i : W) : label {i} = some i := by
  have h : ∃ j, ({i} : Set W) = {j} := ⟨i,rfl⟩
  rw [label,dite_eq_left h,Set.singleton_eq_singleton_iff.mp h.choose_spec.symm]

theorem label_empty : label (∅ : Set W) = none := by simp [label]

def origins (P H : Set E) (s : W → Set E) (L D : Set W)
    (a b : E → E → K) (e : E) : Set W :=
  {i | i ∈ L ∧ i ∉ D ∧ (e ∈ s i ∨ Reaches P H (s i) a b e)}

structure Propagates (Q H : Set E) (a b : E → E → K) (R : E → Set W) : Prop where
  left : ∀ e ∈ Q, ∀ x ∈ H, a x e ≠ 0 → R e ⊆ R x
  right : ∀ e ∈ Q, ∀ x ∈ H, b x e ≠ 0 → R x ⊆ R e

theorem mark_origin (lay : Layout P s) (stop : Stopped P H S T s L a b)
    {i j : W} (fresh : j ∉ touched s S T) {e : E} (hit : e ∈ s j)
    (fromI : i ∈ origins P H s L (touched s S T) a b e) : i = j := by
  by_contra ne
  rcases fromI with ⟨hi,fi,h|h⟩
  · exact Set.disjoint_left.mp (lay.apart _ _ ne) h hit
  exact stop i hi fi j ne fresh _ hit h

theorem tag_mark (lay : Layout P s) (stop : Stopped P H S T s L a b)
    {j : W} (fresh : j ∉ touched s S T) {e : E} (hit : e ∈ s j) :
    label (origins P H s L (touched s S T) a b e) = Test.desired L j := by
  let R := origins P H s L (touched s S T) a b e
  by_cases hj : j ∈ L
  · have eq : R = {j} := Set.ext fun i ↦
      ⟨fun hi ↦ mark_origin lay stop fresh hit hi,fun h ↦ by
        obtain rfl := (show i = j from h)
        exact ⟨hj,fresh,Or.inl hit⟩⟩
    change label R = _
    rw [eq,label_single,Test.desired,ite_eq_left hj]
  have eq : R = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦
    hj (mark_origin lay stop fresh hit hi ▸ hi.1)
  change label R = _
  rw [eq,label_empty,Test.desired,ite_eq_right hj]

variable {I : Type} [Fintype E] {M : Matrix I E K}

theorem propagate (lay : Layout P s) (stop : Stopped P H S T s L a b) (sub : H ⊆ P)
    (cb : Coeff M (H ∪ T) b) :
    Propagates (checked P s (touched s S T)) H a b
      (origins P H s L (touched s S T) a b) := by
  constructor
  · intro e he x hx ae i hi
    have self : b x x ≠ 0 := (cb.unit x (Or.inl hx) x (Or.inl hx)).mpr rfl
    have direct (mem : e ∈ s i) : Reaches P H (s i) a b x :=
      ⟨0,fun _ ↦ x,fun _ ↦ e,⟨mem,fun _ _ ↦ hx,by simp,fun _ _ ↦ ae,by simp⟩,self⟩
    refine ⟨hi.1,hi.2.1,Or.inr ?_⟩
    rcases he with physical | mark
    · rcases hi.2.2 with mem|⟨n,p,c,w,last⟩
      · exact direct mem
      obtain ⟨p',c',w',endp⟩ := w.extend x e hx physical last ae
      exact ⟨_,_,_,w',by rwa [endp]⟩
    obtain ⟨j,fresh,hit⟩ := Set.mem_iUnion₂.mp mark
    obtain rfl := mark_origin lay stop fresh hit hi
    exact direct hit
  intro e _ x hx be i hi
  refine ⟨hi.1,hi.2.1,Or.inr ?_⟩
  rcases hi.2.2 with mark|⟨n,p,c,w,last⟩
  · exact (Set.disjoint_left.mp lay.privateMarks (sub hx) (Set.mem_iUnion.mpr ⟨i,mark⟩)).elim
  have eq : p n = x := (cb.unit _ (Or.inl (w.pins _ le_rfl)) _ (Or.inl hx)).mp last
  exact ⟨_,_,_,w,by rwa [eq]⟩

/-- Multiple origins form the common closed overlap. -/
def many (X : Set W) := ¬ X.Subsingleton

def upper (C : Set (Option W)) (X : Set W) := many X ∨ label X ∈ C

theorem many_mono : Monotone (many (W := W)) :=
  fun _ _ h hn sub ↦ hn (fun _ hx _ hy ↦ sub (h hx) (h hy))

theorem upper_mono {C : Set (Option W)} (empty : none ∉ C) : Monotone (upper C) := by
  intro X Y h hX
  rcases hX with hit|tag
  · exact Or.inl (many_mono h hit)
  by_cases multi : many Y
  · exact Or.inl multi
  right
  have one : ∃ i, X = {i} := by
    by_contra hn
    rw [label,dite_eq_right hn] at tag
    exact empty tag
  obtain ⟨i,rfl⟩ := one
  have sub : Y.Subsingleton := not_not.mp multi
  have : Y = {i} := Set.Subset.antisymm
    (fun _ hy ↦ sub hy (h (Set.mem_singleton _))) h
  rwa [this]

theorem lower_iff {C : Set (Option W)} (empty : none ∉ C) (X : Set W) :
    label X ∈ C ↔ upper C X ∧ ¬ many X := by
  constructor
  · intro ht
    refine ⟨Or.inr ht,fun hm ↦ ?_⟩
    have hn : ¬∃ i, X = {i} := by
      rintro ⟨i,rfl⟩
      exact hm (Set.subsingleton_singleton)
    rw [label,dite_eq_right hn] at ht
    exact empty ht
  exact fun h ↦ h.1.resolve_left h.2

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
