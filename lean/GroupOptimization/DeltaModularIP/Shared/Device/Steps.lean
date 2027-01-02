import GroupOptimization.DeltaModularIP.Shared.Device.Extract
import GroupOptimization.DeltaModularIP.Shared.Pair.Refine

/-! # Internally four-connected tests shared by devices and join cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem internal :
    ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C) (a b : ℕ),
      (∀ c, cutOrder U (t ⁻¹' {c}) ≤ 2) →
      (∀ c, regularDistance (project U (t ⁻¹' {c})) ≤ a) →
      ThinTest U t b → InternalTest U (max (a+5) b) := by
  intro E C _ U t a b order cost small I _ V minor four
  obtain ⟨P,l,inj,off,rfl⟩ := (Grid.readMinor U V).mp minor.has
  have away : Disjoint P (Set.range l) := Set.disjoint_left.mpr (by
    rintro _ mem ⟨i,rfl⟩
    exact off i mem)
  by_cases few : ∀ c, ((t ∘ l) ⁻¹' {c}).ncard ≤ 3
  · exact le_max_of_le_right (small P l inj away four few)
  push Not at few
  obtain ⟨c,many⟩ := few
  obtain ⟨ord,dist⟩ := track U P l inj away (t ⁻¹' {c})
  have low := ord.trans (order c)
  have hi := (four.2 (l ⁻¹' (t ⁻¹' {c}))).2
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at hi
  have tiny : (l ⁻¹' (t ⁻¹' {c}))ᶜ.ncard ≤ 3 :=
    Nat.le_of_not_gt (fun high ↦ (by decide : ¬ (3 : ℕ) ≤ 2)
      ((hi many high).trans low))
  exact le_max_of_le_left (dist.trans ((Nat.add_le_add (Nat.add_le_add (cost c) (order c))
    tiny).trans (by omega)))

theorem joinTest :
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (a : ℕ),
      Pair.Join U S →
        (∀ A : Set E, cutOrder U A ≤ 2 → (A ⊆ S ∨ A ⊆ Sᶜ) →
          regularDistance (project U A) ≤ a) →
      InternalTest U (a+6) := by
  intro E _ U S a h localCost
  obtain ⟨C,M,_,_,t,Y,f,refines,rfl,cells⟩ := Pair.refineJoin U S h
  have bounds : InternalTest (Y ⊓ LinearMap.ker f) (max (a+5) 6) :=
    internal (Y ⊓ LinearMap.ker f) t a 6 (fun c ↦ cells.cutOrder_le c) (fun c ↦
    localCost _ (cells.cutOrder_le c) (by
      by_cases sub : t ⁻¹' {c} ⊆ S
      · exact .inl sub
      obtain ⟨i,hi,out⟩ := Set.not_subset.mp sub
      right
      intro j hj hit
      have same := refines i j ((show t i = c from hi).trans (show t j = c from hj).symm)
      simp [Pair.shore,out,hit] at same)) (cellTest t Y f cells)
  intro I _ V minor four
  exact (bounds V minor four).trans (by omega)

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Restoration through one simultaneous compression -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem restore :
    ∀ k h a : ℕ, ∃ b : ℕ, ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → nonregularity U ≤ k →
      regularDistance (U.map f) ≤ h →
      (∀ c, regularDistance (project U (t ⁻¹' {c})) ≤ a) → regularDistance U ≤ b := by
  intro k h a
  obtain ⟨b,test⟩ := GroupOptimization.DeltaModularIP.Shared.Flag.internalBound k (max (a+5) (4*h))
  refine ⟨b,?_⟩
  intro E M C _ _ _ t s Y f fr U hu flags packed blocks
  apply test U flags
  apply internal U t a (4*h) (deviceCut t s Y f fr U hu) blocks
  intro I _ P l _ _ four thin
  exact (smallSurvival t s Y f fr U hu P l four thin).trans (Nat.mul_le_mul_left _ packed)

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Bounding a join with two large shores -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Function
open GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

namespace Last

variable {E : Type} [Fintype E] {U J W : Space E} {A S : Set E} {b h : ℕ}

theorem subset (near : Near (project U S) b) (sub : A ⊆ S) : Near (project U A) b := by
  let l : A → S := fun i ↦ ⟨i.val,sub i.property⟩
  have inj : Injective l := fun _ _ eq ↦ Subtype.ext (congrArg (Subtype.val : S → E) eq)
  have eq : Replication.copies (project U S) l = project U A := by
    rw [Replication.copies,project,← Submodule.map_comp]
    rfl
  exact eq ▸ near.copies inj

theorem small (g : ℕ → ℕ) (mono : Monotone g) (cuts : localCuts U g)
    (left : ¬ Near (project U S) (g b)) (right : ¬ Near (project U Sᶜ) (g b))
    (ord : cutOrder U A ≤ b) (side : A ⊆ S ∨ A ⊆ Sᶜ) :
    Near (project U A) (g b) := by
  have grow {T : Set E} (h : Near (project U T) (g (cutOrder U A))) :
      Near (project U T) (g b) := by
    obtain ⟨R,p,le⟩ := h
    exact ⟨R,p,le.trans (mono ord)⟩
  rcases cuts A with ok|bad
  · exact grow ok
  exfalso
  rcases side with sub|sub
  · exact right (subset (grow bad) (Set.compl_subset_compl.mpr sub))
  apply left
  exact subset (grow bad) (fun _ mem hit ↦ sub hit mem)

theorem bound (pol : Polarity U W) (edit : distance W J ≤ h) (near : Near (project U A) b) :
    regularDistance (project J A) ≤ b + cutOrder U A + h := by
  have cost : regularDistance (project W A) ≤ b + cutOrder U A := by
    rcases pol with rfl|rfl
    · exact near.distance.trans (Nat.le_add_right _ _)
    have kept := near.dual.distance
    rw [dual_project] at kept
    have step := regularDistance_triangle (project (dual U) A) (sectionSpace (dual U) A)
    rw [distance_comm,← cutOrder_eq_distance,cutOrder_dual] at step
    exact step.trans ((Nat.add_le_add_left kept _).trans_eq (Nat.add_comm ..))
  have step := regularDistance_triangle (project J A) (project W A)
  rw [distance_comm] at step
  exact step.trans ((Nat.add_le_add ((distance_project_le W J A).trans edit) cost).trans_eq
    (Nat.add_comm ..))

end Last

theorem largeJoin :
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E), nonregularity U ≤ k → localCuts U g →
        WideJoin U h (g (2+2*h)) → regularDistance U ≤ a := by
  intro k h g mono
  let w := 2 + 2*h
  let a := g w + w + h
  obtain ⟨b,test⟩ := GroupOptimization.DeltaModularIP.Shared.Flag.internalBound (k+2*h) (a+6)
  refine ⟨h+b,?_⟩
  rintro E _ U flags cuts ⟨W,J,S,pol,edit,join,left,right⟩
  have same : nonregularity W = nonregularity U ∧ regularDistance W = regularDistance U := by
    rcases pol with rfl|rfl
    · exact ⟨rfl,rfl⟩
    exact ⟨dual_eq U,regularDistance_dual U⟩
  have price : nonregularity J ≤ k + 2*h := by
    have le := codimSum_le_twice_distance J W
    rw [distance_comm] at le
    exact (lipschitz J W).trans (Nat.add_le_add (same.1.trans_le flags)
      (le.trans (Nat.mul_le_mul_left _ edit)))
  rw [← same.2]
  refine (regularDistance_triangle W J).trans (Nat.add_le_add edit (test J price ?_))
  apply joinTest J S a join
  intro A low side
  have ord : cutOrder U A ≤ w := by
    have eq : cutOrder W A = cutOrder U A := by
      rcases pol with rfl|rfl
      · rfl
      exact cutOrder_dual U A
    rw [← eq]
    exact (cutOrder_le_add_two_mul_distance W J A).trans
      (Nat.add_le_add low (Nat.mul_le_mul_left _ edit))
  have near := Last.small g mono cuts left right ord side
  exact (Last.bound pol edit near).trans (Nat.add_le_add_right (Nat.add_le_add_left ord _) _)

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Restoring the two pre-compression distances -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem undoFirst :
    ∀ (k h a : ℕ) (g : ℕ → ℕ), Monotone g → ∃ b : ℕ,
      ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
        nonregularity U ≤ k → Minimum.Controlled U g → Step U V h →
        ¬ Tight V (moved g h 2 + 3) → regularDistance V ≤ a → regularDistance U ≤ b := by
  intro k h a g mono
  obtain ⟨b,bound⟩ := restore (k+2*h) a (moved g h 2)
  refine ⟨h+b,?_⟩
  rintro E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,real,rfl⟩ big low
  apply pol.restore dist
  apply bound _ _ _ _ fr _ real (pol.flags dist flags) low
  have size := sizeEdit U W Z g h mono cuts pol dist
  intro c
  have small := (size (t ⁻¹' {c})).trans (moved_mono mono h (deviceCut _ _ _ _ fr _ real c))
  have dim (A : Set E) (ha : Nat.card A ≤ moved g h 2) :
      finrank (ZMod 2) (project Z A) ≤ moved g h 2 := by
    rw [Nat.card_eq_fintype_card] at ha
    exact (project Z A).finrank_le.trans (by rwa [finrank_pi])
  rcases min_le_iff.mp small with left|right
  · exact (regularDistance_le_finrank _).trans (dim _ left)
  exact (big (.inl ((shortOutside _ _ _ _ fr _ real c _).1 (dim _ right)))).elim

theorem undoSecond :
    ∀ (k h a : ℕ) (g : ℕ → ℕ), Monotone g → ∃ b : ℕ,
      ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
        nonregularity U ≤ k → OnCuts (@Tight) U g → Step U V h →
        ¬ Near V (moved g h 2 + 3) → regularDistance V ≤ a → regularDistance U ≤ b := by
  intro k h a g mono
  obtain ⟨b,bound⟩ := restore (k+2*h) a (moved g h 2)
  refine ⟨h+b,?_⟩
  rintro E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,real,rfl⟩ big low
  apply pol.restore dist
  apply bound _ _ _ _ fr _ real (pol.flags dist flags) low
  have rank := rankEdit U W Z g h mono cuts pol dist
  intro c
  have small := moved_mono mono h (deviceCut _ _ _ _ fr _ real c)
  rcases rank (t ⁻¹' {c}) with left|right
  · exact (left.mono small).near.distance
  exact (big ((shortOutside _ _ _ _ fr _ real c _).2 (right.mono small))).elim

theorem Step.near [Fintype E] [Fintype M] {h a : ℕ} (step : Step U V' h)
    (small : Tight U a) : Near V' (a+h) := by
  obtain ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,real,rfl⟩ := step
  apply fr.near real
  apply Tight.edit _ dist
  rcases pol with rfl | rfl
  · exact small
  exact small.dual

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # A width bound for joins after any two simultaneous compressions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

theorem twoSteps :
    ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a b : ℕ,
      ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
        (U : Space E) (V : Space M) (W : Space I),
        nonregularity U ≤ k → Minimum.Controlled U g → Step U V h → Step V W h →
        WideJoin W h b → regularDistance U ≤ a := by
  intro k h g mono
  let g₁ := budget g h
  let g₂ := budget g₁ h
  have one := budget_mono mono h
  obtain ⟨b₂,last⟩ := largeJoin (k+2*h+2*h) h g₂ (budget_mono one h)
  obtain ⟨b₁,back₂⟩ := undoSecond (k+2*h) h b₂ g₁ one
  obtain ⟨b₀,back₁⟩ := undoFirst k h b₁ g mono
  let w := (g₂ (2+2*h)) + (moved g₁ h 2 + 3) + (moved g h 2 + 3 + h)
  refine ⟨b₀,w,?_⟩
  intro E M I _ _ _ U V W flags cuts step₁ step₂ join
  obtain ⟨flags₁,cuts₁⟩ := first k h g mono U V flags cuts step₁
  obtain ⟨flags₂,cuts₂⟩ := second _ h g₁ one V W flags₁ cuts₁ step₂
  apply back₁ U V flags cuts step₁
  · exact fun small ↦ (join.mono (a := moved g h 2 + 3 + h) (by unfold w; omega)).far
      (step₂.near small)
  exact back₂ V W flags₁ cuts₁ step₂
    (join.mono (by unfold w; omega)).far (last W flags₂ cuts₂ (join.mono (by unfold w; omega)))

theorem twoCompressions :
    ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a b : ℕ,
      ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
        (U : Space E) (V : Space M) (W : Space I),
        nonregularity U ≤ k → Minimum.Controlled U g → Step U V h → Step V W h →
        WidthJoin W h b → regularDistance U ≤ a := by
  intro k h g mono
  obtain ⟨a,b,step⟩ := twoSteps k h g mono
  refine ⟨a,6*b+9,?_⟩
  rintro E M I _ _ _ U V W flags cuts step₁ step₂ ⟨R,J,S,p,d,join,left,right⟩
  apply step U V W flags cuts step₁ step₂
  exact ⟨R,J,S,p,d,join,fun near ↦ left.not_ge (productWidth _ b near),
    fun near ↦ right.not_ge (productWidth _ b near)⟩

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # From arbitrary two-input relations to the split form -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

theorem Inputs.map_feed (h : Inputs t u R) (Q : Space I)
    (eq : ∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) :
    (feed R Q).map f = Q.map (LinearMap.pi g) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,⟨hv,mem⟩,rfl⟩,rfl⟩
    exact ⟨_,Submodule.mem_comap.mp mem,(eq v hv).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨v,hv,rfl⟩ := h.choose z
  exact ⟨_,⟨v,⟨hv,hz⟩,rfl⟩,eq v hv⟩

theorem realizes_feed (Q : Space I)
    (ker : R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R) :
    Realizes (R.map (phys E I)) f (feed R Q) := by
  refine ⟨Submodule.map_mono inf_le_left,?_⟩
  rw [ker]
  rintro _ ⟨x,⟨hx,zero⟩,rfl⟩
  exact ⟨x,⟨hx,Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp zero]; exact Q.zero_mem)⟩,rfl⟩

theorem normalize :
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      Compression U V → ∃ (C : Type) (_ : Fintype C) (t : E → C) (s : M → C)
        (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
        Frame t s Y f ∧ Realizes Y f U ∧ U.map f = V := by
  rintro E M _ _ _ V ⟨I,C,_,_,t,u,R,s,g,h,L,le,rfl⟩
  obtain ⟨f,list,eq,ker⟩ := inputList _ _ _ _ _ h L
  obtain ⟨t',fr⟩ := splitFrame _ _ _ _ list
  refine ⟨C × Option M,inferInstance,t',split s,_,f,fr,realizes_feed _ ker,?_⟩
  rw [h.map_feed _ eq,Submodule.map_comap_eq,inf_eq_right.mpr le]

theorem singleStep :
    ∀ {E M : Type} [Fintype E] [Fintype M] (U W Z : Space E) (V : Space M) h,
      Polarity U W → distance W Z ≤ h → Compression Z V → Step U V h := by
  intro E M _ _ U W Z V h pol edit raw
  obtain ⟨C,_,t,s,Y,f,fr,mem,eq⟩ := normalize _ _ raw
  exact ⟨C,‹_›,t,s,Y,W,Z,f,fr,pol,edit,mem,eq⟩

theorem emptyStep :
    ∀ {E : Type} [Fintype E] (U W Z : Space E) h,
      Polarity U W → distance W Z ≤ h → Step U Z h := by
  intro E _ U W Z h pol edit
  exact singleStep U W Z Z h pol edit (ordinary Z)

theorem oneCompression :
    ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a b : ℕ,
      ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
        nonregularity U ≤ k → Minimum.Controlled U g → Step U V h →
        WidthJoin V h b → regularDistance U ≤ a := by
  intro k h g mono
  obtain ⟨a,b,bound⟩ := twoCompressions k h g mono
  refine ⟨a,b,?_⟩
  intro E M _ _ U V flags cuts step join
  exact bound U V V flags cuts step
    (emptyStep V V V h (.inl rfl) (by rw [distance_self]; exact Nat.zero_le _)) join

end GroupOptimization.DeltaModularIP.Shared.Device

end
