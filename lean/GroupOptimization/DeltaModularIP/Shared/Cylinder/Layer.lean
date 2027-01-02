import GroupOptimization.DeltaModularIP.Shared.Cylinder.Fold
import GroupOptimization.DeltaModularIP.Shared.LinkedTest.LinkedDisk

/-! # The cyclic and radial steps of a clamped square layer -/

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open PairRepair SquareTest LinkedTest

variable {m : ℕ}

private theorem step {i j : Fin (m+1)} (h : i.val + 1 = j.val) : after m i = j := by
  cases i using Fin.lastCases with
  | last => simp at h; omega
  | cast i => simp [after, Fin.ext_iff, ← h]

private theorem next_label (a : Fin 4) (t : Fin (m+1)) :
    after (4*m+3) (label a t.castSucc) = label (m := m) a t.succ := by
  simp only [label, Fin.lastCases_castSucc]
  cases t using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, Fin.lastCases_last]
    have turn : cornerStep a = after 3 a :=
      (by decide : ∀ i, cornerStep i = after 3 i) a
    rw [turn]
    cases a using Fin.lastCases with
    | last =>
      have last : slot (Fin.last 3) (Fin.last m) = Fin.last (4*m+3) := by
        apply Fin.ext
        rw [(rimLabels.2 _ _).2.2]
        simp
        omega
      rw [last]
      simp only [after, Fin.lastCases_last]
      symm
      apply Fin.ext
      rw [(rimLabels.2 _ _).2.2]
      simp
    | cast a =>
      apply step
      change (slot a.castSucc (Fin.last m)).val + 1 =
        (slot (after 3 a.castSucc) (0 : Fin (m+1))).val
      rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
      simp [after, Nat.add_mul, Nat.add_assoc]
  | cast t =>
    rw [← Fin.castSucc_succ, Fin.lastCases_castSucc]
    apply step
    change (slot a t.castSucc).val + 1 = (slot a t.succ).val
    rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
    simp [Nat.add_assoc]

theorem aroundStep :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Exterior Readout in
    open Grid Interior WallGraph in
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ) := by
  intro m d a t
  exact ⟨.inl (place d a t.castSucc), Set.mem_univ _,
    .inl ⟨rfl, Prod.ext rfl (next_label a t)⟩⟩

theorem inward :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Exterior Readout in
    open Grid Interior WallGraph in
    ∀ {m : ℕ} (d : Fin (m+1)) (a : Fin 4) (t : Layer m),
      Adj origin dest Set.univ (place d.castSucc a t) (place d.succ a t) := by
  intro m d a t
  exact ⟨.inr (d,label a t), Set.mem_univ _, .inl ⟨rfl,rfl⟩⟩

private theorem outer (a : Fin 4) (t : Layer m) :
    boundary (label a t) = face 0 a t := by
  cases t using Fin.lastCases with
  | last =>
    fin_cases a <;>
      simp [boundary, label, cornerStep, slot, Function.uncurry, start, face]
  | cast t =>
    fin_cases a <;>
      simp [boundary, label, slot, Function.uncurry, start, face, Fin.ext_iff, Fin.val_rev] <;>
      omega

private theorem clip_rev {d : Layer m} (hd : d ≤ d.rev) (t : Layer m) :
    clip d t.rev = (clip d t).rev := by
  unfold clip
  apply Fin.ext
  simp only [Fin.val_max, Fin.val_min, Fin.val_rev]
  rw [Fin.le_def, Fin.val_rev] at hd
  omega

theorem belongs :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Exterior Readout in
    open Grid Interior WallGraph in
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t)) := by
  intro m d hd a t
  refine ⟨hd, ?_⟩
  change clamp d (boundary (label a t)) = face d a (clip d t)
  rw [outer]
  have lo : clip d 0 = d := by simp [clip]
  have hi : clip d (Fin.last (m+1)) = d.rev := by
    rw [clip, min_eq_left (Fin.le_last _), max_eq_right hd]
  fin_cases a <;> simp [clamp, face, lo, hi, clip_rev hd]

end GroupOptimization.DeltaModularIP.Shared.Cylinder

/-! # A square of side m+1 from a cylinder of circumference 4(m+1) -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem folded :
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open Grid Interior WallGraph in
    ∀ {m : ℕ} (v : Vertex (m+1)), Tied origin dest Set.univ (shell v) := foldedOf aroundStep belongs spanEq coincide allSlots

theorem gridLinks :
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open Grid Interior WallGraph in
    ∀ {m : ℕ} (e : Edge (m+1)), meeting (left e) (right e) := gridLinksOf aroundStep inward belongs

theorem shellModel :
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open Grid Interior WallGraph in
    ∀ m : ℕ, Model origin dest Set.univ left right (shell (m := m)) ∧
      ∀ i : Rim m, contacts (m+1) i ∈ shell (boundary i) := shellModelOf gridLinks folded

end GroupOptimization.DeltaModularIP.Shared.Cylinder

end

/-! # Identifications and grounding the apex of a graph test -/

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Relations PairRepair Exterior LinkedTest Grid Interior Readout

theorem identify :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest in
    open WallGraph in
    ∀ {E M N I V : Type} [Fintype E] [Fintype I] (T : Relations.Rel E M) (a b : I → V)
      (u : N → V) (v : M → N) (k : ℕ),
      graphTest T a b (u ∘ v) k → graphTest (restrictTo v T) a b u k := by
  intro E M N I V _ _ T a b u v k small
  have mem (z : Bits E) (x : Bits V) :
      Sum.elim z (x ∘ u) ∈ restrictTo v T ↔ Sum.elim z (x ∘ (u ∘ v)) ∈ T := by
    have eq : boundaryMap E (Replication.read (ZMod 2) v) (Sum.elim z (x ∘ u)) =
        Sum.elim z (x ∘ (u ∘ v)) := by
      funext i
      cases i <;> rfl
    rw [restrictTo,Submodule.mem_comap,eq]
  refine inheritFlags _ _ ?_ k small
  refine ⟨∅,id,?_,?_⟩
  · rintro ⟨⟨z,x⟩,good⟩ _
    exact ⟨⟨(z,x),(mem z x).mpr good⟩,rfl⟩
  · rintro ⟨⟨z,x⟩,good⟩
    exact ⟨⟨(z,x),(mem z x).mp good⟩,fun _ h ↦ h.elim,rfl⟩

private theorem fanCuts {n : ℕ} (x : Bits (Option (Vertex n))) :
    Clique.cuts src dst x = spokeGrid (fun v ↦ x none + x (some v)) := by
  funext e
  rcases e with i | e
  · rfl
  · change x (some (left e)) + x (some (right e)) =
      difference n (fun v ↦ x none + x (some v)) e
    rw [Interior.value,add_add_add_comm (x none),CharTwo.add_self_eq_zero,zero_add]

theorem fanTest :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest in
    open WallGraph in
    ∀ {E M : Type} [Fintype E] {n k : ℕ} (T : Relations.Rel E M)
      (j : M → Option (Fin (n+1))), translation T →
      graphTest T src dst (post ∘ j) k → limit T (axle j) spokeGrid k := by
  intro E M _ n k T j trans small
  refine inheritFlags _ _ ?_ k small
  refine ⟨∅,id,?_,?_⟩
  · rintro ⟨⟨z,x⟩,good⟩ _
    let y : Bits (Vertex n) := fun v ↦ x none + x (some v)
    have mem : Sum.elim z (axle j y) ∈ T := by
      have eq : Sum.elim z (axle j y) =
          x none • Sum.elim (0 : Bits E) (1 : Bits M) + Sum.elim z (x ∘ (post ∘ j)) := by
        funext i
        rcases i with e | m
        · simp
        · cases h : j m <;> simp [axle,zeroAtApex,post,h,y,CharTwo.add_self_eq_zero]
      rw [eq]
      exact T.add_mem (T.smul_mem _ trans) good
    refine ⟨⟨(z,y),mem⟩,?_⟩
    exact congrArg (Sum.elim z) (fanCuts x)
  · rintro ⟨⟨z,y⟩,good⟩
    let x : Bits (Option (Vertex n)) := fun v ↦ v.elim 0 y
    have marks : x ∘ (post ∘ j) = axle j y := by
      funext m
      cases h : j m <;> simp [x,post,axle,zeroAtApex,h]
    have mem : Sum.elim z (x ∘ (post ∘ j)) ∈ T := marks.symm ▸ good
    have eq : Clique.cuts src dst x = spokeGrid y := by
      rw [fanCuts]
      simp [x]
    exact ⟨⟨(z,x),mem⟩,fun _ h ↦ h.elim,congrArg (Sum.elim z) eq⟩

theorem flatTest :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest in
    open WallGraph in
    ∀ {E : Type} [Fintype E] {m k : ℕ} (T : Relations.Rel E (Rim m)),
      graphTest T left right (boundary (n := m)) k →
      limit T edges (difference (m+1)) k := by
  intro E _ m k T small
  have eq : Clique.cuts (left (n := m+1)) right = difference (m+1) := by
    apply LinearMap.ext
    intro x
    funext e
    exact (Interior.value x e).symm
  unfold graphTest at small
  rw [eq] at small
  exact small

end GroupOptimization.DeltaModularIP.Shared.Cylinder

/-! # Transferring the exterior test through a graph model -/

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Relations LinkedTest WallGraph
open scoped Classical

variable {I J V H : Type} {a b : I → V} {l r : J → H} {S : Set I} {R : H → Set V}

private theorem read_edges (model : Model a b S l r R) :
    ∃ d : J → I, ∀ (x : Bits V) (y : Bits H), (∀ h, ∀ v ∈ R h, x v = y h) →
      Clique.cuts a b x ∘ d = Clique.cuts l r y := by
  have cross (j : J) : ∃ i, (a i ∈ R (l j) ∧ b i ∈ R (r j)) ∨
      (a i ∈ R (r j) ∧ b i ∈ R (l j)) := by
    obtain ⟨u,hu,v,hv,i,_,h⟩ := model.crosses j
    refine ⟨i, ?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hv,hu⟩
  choose d hd using cross
  refine ⟨d, fun x y flat ↦ ?_⟩
  funext j
  change x (a (d j)) + x (b (d j)) = y (l j) + y (r j)
  rcases hd j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [flat _ _ ha,flat _ _ hb]
  · rw [flat _ _ ha,flat _ _ hb,add_comm]

private theorem descend (model : Model a b S l r R) (x : Bits V)
    (pin : ∀ i h, a i ∈ R h → b i ∈ R h → Clique.cuts a b x i = 0) :
    ∃ y : Bits H, ∀ h, ∀ v ∈ R h, x v = y h := by
  choose c hc using model.live
  refine ⟨x ∘ c, fun h v hv ↦ model.tied h x ?_ v hv (c h) (hc h)⟩
  rintro u hu w hw ⟨i,_,hit⟩
  have eq : ∀ t s : ZMod 2, t + s = 0 → t = s := by decide
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eq _ _ (pin i h hu hw)
  · exact (eq _ _ (pin i h hw hu)).symm

private theorem extend (model : Model a b S l r R) (y : Bits H) :
    ∃ x : Bits V, ∀ h, ∀ v ∈ R h, x v = y h := by
  refine ⟨fun v ↦ if h : ∃ t, v ∈ R t then y h.choose else 0, ?_⟩
  intro h v hv
  have mem : ∃ t, v ∈ R t := ⟨h,hv⟩
  simp only [dite_eq_left mem]
  exact congrArg y (model.apart _ _ v mem.choose_spec hv)

theorem transfer :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair SquareTest Exterior Readout in
    open Grid Interior in
    ∀ {E I M J V H : Type} [Fintype E] [Fintype I] [Fintype J]
      (T : Relations.Rel E M) (a b : I → V) (S : Set I)
      (l r : J → H) (R : H → Set V) (u : M → V) (v : M → H) (k : ℕ),
      Model a b S l r R → (∀ i, u i ∈ R (v i)) → graphTest T a b u k → graphTest T l r v k := by
  intro E I M J V H _ _ _ T a b S l r R u v k model own lim
  obtain ⟨d,read⟩ := read_edges model
  let A : Set (E ⊕ I) := {z | ∃ i h, z = .inr i ∧ a i ∈ R h ∧ b i ∈ R h}
  have attach (x : Bits V) (y : Bits H) (flat : ∀ h, ∀ w ∈ R h, x w = y h) :
      x ∘ u = y ∘ v := funext fun i ↦ flat _ _ (own i)
  apply Readout.inheritFlags _ _ _ k lim
  refine ⟨A, Sum.map id d, ?_, ?_⟩
  · rintro ⟨⟨z,x⟩,ok⟩ zero
    obtain ⟨y,flat⟩ := descend model x (fun i h ha hb ↦ zero _ ⟨i,h,rfl,ha,hb⟩)
    change Sum.elim z (x ∘ u) ∈ T at ok
    rw [attach x y flat] at ok
    refine ⟨⟨(z,y),ok⟩, ?_⟩
    funext e
    cases e with
    | inl => rfl
    | inr j => exact congrFun (read x y flat) j
  · rintro ⟨⟨z,y⟩,ok⟩
    obtain ⟨x,flat⟩ := extend model y
    change Sum.elim z (y ∘ v) ∈ T at ok
    rw [← attach x y flat] at ok
    refine ⟨⟨(z,x),ok⟩, ?_, ?_⟩
    · rintro _ ⟨i,h,rfl,ha,hb⟩
      change x (a i) + x (b i) = 0
      rw [flat _ _ ha,flat _ _ hb,CharTwo.add_self_eq_zero]
    · funext e
      cases e with
      | inl => rfl
      | inr j => exact congrFun (read x y flat) j

end GroupOptimization.DeltaModularIP.Shared.Cylinder

/-! # Applying the two linked grid tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

theorem sample :
    ∀ {E : Type} [Fintype E] {d m k : ℕ} (T : Relations.Rel E (Fin (d+1))),
      graphTest T origin dest (contacts (m+1)) k → square T m k := by
  intro E _ d m k T small u
  obtain ⟨p,groups⟩ := groupGaps (m := 4*m+3) u
  refine ⟨p,groups,?_⟩
  have collapse := transfer T _ _ _ _ _ _ _ (contacts (m+1) ∘ p) k
    (grouped (m+1) u p groups) (fun _ ↦ ⟨rfl,rfl⟩) small
  have reduced := identify T _ _ _ p k collapse
  exact flatTest _ (transfer _ _ _ _ _ _ _ _ _ k (shellModel m).1 (shellModel m).2 reduced)

theorem disk :
    ∀ k, ∃ e m : ℕ, 2 ≤ m ∧
      ∀ {E I V : Type} [Fintype E] [Fintype I] {d : ℕ} (T : Relations.Rel E (Fin (d+1)))
        (a b : I → V) (u : Fin (d+1) → V),
      translation T → freeInput T → graphTest T a b u k → linkedDisk a b u m → within T e := by
  intro k
  obtain ⟨e,m,large,ready⟩ := diskRepair k
  refine ⟨e,m,large,?_⟩
  intro E I V _ _ d T a b u inv free small links
  apply ready T inv free
  intro pick
  have size := Fintype.card_le_of_injective pick pick.injective
  simp only [Rim,Fintype.card_fin] at size
  obtain ⟨R,model,root⟩ := links (by omega)
  exact sample (m := m) T (transfer T a b _ _ _ _ u _ k model root small) pick

theorem spoked :
    ∀ k : ℕ, ∃ e : ℕ, ∀ {E M I V : Type} [Fintype E] [Fintype M] [Fintype I]
      (T : Relations.Rel E M) (a b : I → V) (u : M → V),
      translation T → freeInput T → graphTest T a b u k → linkedFan a b u → repair (dual T) e := by
  intro k
  obtain ⟨e,ready⟩ := spokeRepair k
  refine ⟨e,?_⟩
  rintro E M I V _ _ _ T a b u inv free small ⟨n,R,j,inj,model,root⟩
  exact ready T j inj inv free (fanTest _ j inv
    (transfer T a b _ _ _ _ u _ k model root small))

end GroupOptimization.DeltaModularIP.Shared.Cylinder

end
