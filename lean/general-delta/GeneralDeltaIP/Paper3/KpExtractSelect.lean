import GeneralDeltaIP.Paper3.KpExtractDomain

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k n : ℕ} {U V R A : Space E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {T : E → Set M} {good : E → (M → Word k) → Prop} {Γ : Space (Fin k)}
  {h : E → M → Word k} {p : M ⊕ E → Word k} {r : E → M}
  {J : E → Set E} {slot : E → M → E}

variable {W : Set (M ⊕ E)} {i : E} {v : M}


variable [Fintype E] [Fintype M]

theorem select (dr : dual R = A ⊓ LinearMap.ker f) (join : U ⊔ R = V) (near : distance U V ≤ k)
    (ins : Installed A tag f g T r h J slot)
    (indep : ∀ x ∈ A, support x ⊆ {e | e ∈ J (tag e)} → x = 0)
    (W : Fin (k+1) → Set (M ⊕ E)) (apart : Pairwise fun i j ↦ Disjoint (W i) (W j)) :
    ∃ i, ∀ x ∈ V, ∃ y ∈ U, Set.EqOn y x (domain tag T r J slot (W i)) := by
  apply one_group join near
  intro i x hx
  obtain ⟨a,_,rx⟩ := (readPins A R ∅ f dr).1 x
    (Wing.mem_center_iff.mpr ⟨hx,by simp⟩)
  let X := {e | Sum.inr (tag e) ∈ W i}
  let Y := {v | Sum.inl v ∈ W i}
  obtain ⟨y,hy,ry,eq⟩ := realize dr indep (X.indicator x) (Y.indicator a)
  refine ⟨y,hy,same_domain ins ry rx ?_ ?_,?_⟩
  · intro e he
    exact (eq he.1).trans (Set.indicator_of_mem (show e ∈ X from he.2) x)
  · intro v hv
    exact Set.indicator_of_mem (show v ∈ Y from hv) a
  intro j ne
  have zero : Reads A f 0 0 := fun _ _ ↦ by rw [dotProduct_zero,dotProduct_zero]
  have same : Set.EqOn y 0 (domain tag T r J slot (W j)) := by
    apply same_domain ins ry zero
    · intro e he
      have out : e ∉ X := fun mem ↦ Set.disjoint_left.mp (apart ne) mem he.2
      exact (eq he.1).trans (Set.indicator_of_notMem out x)
    intro v hv
    exact Set.indicator_of_notMem (show v ∉ Y from fun mem ↦
      Set.disjoint_left.mp (apart ne) mem hv) a
  exact fun _ he ↦ same he

/-- Read and realize precisely the links whose two contacts and center
belong to the selected group. -/
theorem local_list (dv : dual V = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (uv : U ≤ V) (ins : Installed A tag f g T r h J slot)
    (indep : ∀ x ∈ A, support x ⊆ {e | e ∈ J (tag e)} → x = 0)
    (all : ∀ x ∈ V, ∃ y ∈ U, Set.EqOn y x (domain tag T r J slot W)) :
    GraphList (center U (pins tag J W))
      (fun z : {z : E × M // Used T r W z.1 z.2} ↦ r z.val.1)
      (fun z ↦ z.val.2) (fun z ↦ h z.val.1 (r z.val.1) + h z.val.1 z.val.2) := by
  let P := pins tag J W
  obtain ⟨read,real⟩ := tracePins V A P f g dv
    (fun x hx sub ↦ indep _ hx (fun _ he ↦ (sub he).1))
  let q := fun z : {z : E × M // Used T r W z.1 z.2} ↦ slot z.val.1 z.val.2
  have value (x) (hx : x ∈ center V P) (a u) (tr : Traced A f g x a u)
      (z : {z : E × M // Used T r W z.1 z.2}) :
      x (q z) = a (r z.val.1) + a z.val.2 +
        (h z.val.1 (r z.val.1) + h z.val.1 z.val.2) ⬝ᵥ u := by
    obtain ⟨w,loc,fw,gw⟩ := link ins z.property
    exact (loc.dot hx).symm.trans ((tr w loc.1).trans (by rw [fw,gw,ScalarChoices.pair_dot]))
  refine ⟨q,?_,?_⟩
  · intro x hx
    have mem : x ∈ center V P := ⟨uv hx.1,hx.2⟩
    obtain ⟨a,u,tr⟩ := read _ mem
    exact ⟨a,u,value x mem a u tr⟩
  intro a u
  obtain ⟨x,hx,tr⟩ := real a u
  obtain ⟨y,hy,eq⟩ := all x hx.1
  refine ⟨y,Wing.mem_center_iff.mpr ⟨hy,?_⟩,?_⟩
  · intro e he
    exact (eq (Or.inl he)).trans ((Wing.mem_center_iff.mp hx).2 e he)
  intro z
  exact (eq (Or.inr ⟨_,_,z.property,rfl⟩)).trans (value x hx a u tr z)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract
