import GroupOptimization.DeltaModularIP.Shared.Brick.Hex
import GroupOptimization.DeltaModularIP.Shared.Fringe.Rim

/-! # Translated subwalls with all steps of each path retained -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

structure Placed (x y : ℕ) (p : Site s → Site r) (l : Link s → Link r) : Prop where
  parity : (x+y)%2 = 0
  sites : Injective p
  links : Injective l
  column : ∀ u, col (p u) = x + col u
  level : ∀ u, row (p u) = y + row u
  left : ∀ i, lo r (l i) = p (lo s i)
  right : ∀ i, hi r (l i) = p (hi s i)

def step (D : Link r → ℕ) (l : Link s → Link r) : Steps (D ∘ l) → Steps D :=
  fun i ↦ ⟨l i.1,i.2⟩

def node (D : Link r → ℕ) (p : Site s → Site r) (l : Link s → Link r) :
    Mark (D ∘ l) → Mark D :=
  Sum.map p (fun i ↦ ⟨l i.1,i.2⟩)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Even translations preserve and reflect the wall steps -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall

private theorem links_iff {r s x y : ℕ} {p : Site s → Site r} (parity : (x+y)%2 = 0)
    (column : ∀ u, col (p u) = x + col u) (level : ∀ u, row (p u) = y + row u)
    (u v : Site s) :
    (∃ i, lo s i = u ∧ hi s i = v) ↔ (∃ e, lo r e = p u ∧ hi r e = p v) := by
  rw [wallSteps,wallSteps,column,column,level,level]
  omega

theorem place :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe in
    ∀ r s x y : ℕ, 1 ≤ x → 1 ≤ y → x+2*s < 2*r → y+s < r → (x+y)%2 = 0 →
      ∃ (p : Site s → Site r) (l : Link s → Link r), Placed x y p l := by
  intro r s x y left bottom right top parity
  have inside (u : Site s) : Point r (x + col u) (y + row u) := by
    have h := (wallPoints s).1 u
    unfold Point at h ⊢
    omega
  choose p column level using fun u ↦ (wallPoints r).2.1 _ _ (inside u)
  have inj : Function.Injective p := by
    intro u v eq
    apply (wallPoints s).2.2
    · exact Nat.add_left_cancel ((column u).symm.trans ((congrArg col eq).trans (column v)))
    exact Nat.add_left_cancel ((level u).symm.trans ((congrArg row eq).trans (level v)))
  choose l low high using fun i : Link s ↦
    (links_iff parity column level (lo s i) (hi s i)).mp ⟨i,rfl,rfl⟩
  refine ⟨p,l,parity,inj,?_,column,level,low,high⟩
  intro i j eq
  exact Brick.unique s i j
    (inj ((low i).symm.trans ((congrArg (lo r) eq).trans (low j))))
    (inj ((high i).symm.trans ((congrArg (hi r) eq).trans (high j))))

theorem fill :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe in
    ∀ r s x y (p : Site s → Site r) (l : Link s → Link r), Placed x y p l →
      (∀ P : Site r, x+2 ≤ col P → col P < x+2*s → y+2 ≤ row P → row P < y+s →
        P ∈ Set.range p) ∧
      (∀ e : Link r, lo r e ∈ Set.range p → hi r e ∈ Set.range p → e ∈ Set.range l) := by
  intro r s x y p l h
  constructor
  · intro P left right bottom top
    have inside : Point s (col P - x) (row P - y) := by
      unfold Point
      omega
    obtain ⟨u,hx,hy⟩ := (wallPoints s).2.1 _ _ inside
    refine ⟨u,(wallPoints r).2.2 _ _ ?_ ?_⟩
    · rw [h.column,hx]
      omega
    rw [h.level,hy]
    omega
  rintro e ⟨u,low⟩ ⟨v,high⟩
  obtain ⟨i,hu,hv⟩ := (links_iff h.parity h.column h.level u v).mpr ⟨e,low.symm,high.symm⟩
  exact ⟨i,Brick.unique r _ _ (by rw [h.left,hu,low]) (by rw [h.right,hv,high])⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # The fringe and the middle square of a translated wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

def middleBox (r x y t : ℕ) := square r (x+9*t) (y+3*t) (6*t)

def fringe (D : Link r → ℕ) (t : ℕ) (l : Link (12*t) → Link r) :=
  step D l '' (pathsAt (D ∘ l) (square (12*t) (10*t) (4*t) (4*t)))ᶜ

def strip (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) :=
  roomLabels q (touched D T q (middleBox r x y t)) (Set.range (step D l))

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Exact wall projection and regularity inside the shielded rectangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

def label (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) :
    Steps (D ∘ l) → ↥(strip D T q x y t l) :=
  fun i ↦ ⟨.inr (step D l i),Or.inr ⟨_,⟨i,rfl⟩,rfl⟩⟩

def rectangle [Fintype F] (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) :=
  project (wallSpace D T) (strip D T q x y t l)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Restricting subdivided paths to a translated wall -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Function Replication Subdivision Wall

private theorem index_inj {A B : Type} (d : B → ℕ) {l : A → B} (inj : Injective l) :
    Injective (fun i : (Σ a, Fin (d (l a))) ↦ (⟨l i.1,i.2⟩ : Σ b, Fin (d b))) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have h : l a = l b := congrArg Sigma.fst eq
  obtain rfl := inj h
  have same : i = j := eq_of_heq (Sigma.mk.inj eq).2
  rw [same]

theorem restrict :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations PotentialTable TableRegion Tracks PortCut Perimeter in
    open Patchwork Fringe in
    ∀ r s x y (D : Link r → ℕ) (p : Site s → Site r) (l : Link s → Link r),
      Placed x y p l →
        Injective (step D l) ∧ Injective (node D p l) ∧
        (∀ i, source (lo r) D (step D l i) = node D p l (source (lo s) (D ∘ l) i)) ∧
        (∀ i, target (hi r) D (step D l i) = node D p l (target (hi s) (D ∘ l) i)) ∧
        copies (paths (ZMod 2) (lo r) (hi r) D) (step D l) =
          paths (ZMod 2) (lo s) (hi s) (D ∘ l) := by
  intro r s x y D p l place
  have nodes : Injective (node D p l) := place.sites.sumMap (index_inj D place.links)
  have left (i) : source (lo r) D (step D l i) =
      node D p l (source (lo s) (D ∘ l) i) := by
    obtain ⟨e,j⟩ := i
    cases j using Fin.cases <;> simp [source,step,node,place.left]
  have right (i) : target (hi r) D (step D l i) =
      node D p l (target (hi s) (D ∘ l) i) := by
    obtain ⟨e,j⟩ := i
    cases j using Fin.lastCases <;> simp [target,step,node,place.right]
  refine ⟨index_inj (fun i ↦ D i + 1) place.links,nodes,left,right,?_⟩
  have agree (u : Nodes (Site r) D → ZMod 2) :
      read (ZMod 2) (step D l) (diff (ZMod 2) (source (lo r) D) (target (hi r) D) u) =
      diff (ZMod 2) (source (lo s) (D ∘ l)) (target (hi s) (D ∘ l)) (u ∘ node D p l) := by
    funext i
    change u (target (hi r) D (step D l i)) - u (source (lo r) D (step D l i)) = _
    rw [left,right]
    rfl
  apply le_antisymm
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,(agree u).symm⟩
  rintro _ ⟨v,rfl⟩
  let u := Function.extend (node D p l) v 0
  have eq : u ∘ node D p l = v := funext fun i ↦ nodes.extend_apply v 0 i
  exact ⟨_,⟨u,rfl⟩,by rw [agree,eq]⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # The translated wall contains every step near its middle square -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall PortCut Subdivision

variable {r x y t k : ℕ} {p : Site (12*t) → Site r} {l : Link (12*t) → Link r}
    {P : Site r}

private theorem near_site (h : Placed x y p l) (size : k+2 ≤ t)
    (hit : P ∈ middleBox r x y t) {Q : Site r} (near : far k P Q) :
    Q ∈ Set.range p := by
  simp only [middleBox,square,Set.mem_ofPred_eq,far,within,close] at hit near
  apply (fill _ _ _ _ p l h).1 <;> omega

private theorem near_link (h : Placed x y p l) (size : k+3 ≤ t)
    (hit : P ∈ middleBox r x y t) {e : Link r} (near : far k P (lo r e)) :
    e ∈ Set.range l := by
  apply (fill _ _ _ _ p l h).2
  · exact near_site h (by omega) hit near
  apply near_site (k := k+1) h (by omega) hit
  have step := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
  unfold far within close at near ⊢
  omega

theorem inside :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe in
    ∀ r x y t k (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
      k+20 ≤ t → Placed x y p l → ∀ P ∈ middleBox r x y t, ∀ v : Mark D,
      far k P (owner D v) → v ∈ Set.range (node D p l) := by
  rintro r x y t k D p l size h P hit (Q|⟨e,i⟩) near
  · change far k P Q at near
    obtain ⟨u,rfl⟩ := near_site h (by omega) hit near
    exact ⟨.inl u,rfl⟩
  change far k P (lo r e) at near
  obtain ⟨j,rfl⟩ := near_link h (by omega) hit near
  exact ⟨.inr ⟨j,i⟩,rfl⟩

theorem omitted :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe in
    ∀ r x y t (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
      20 ≤ t → Placed x y p l → ∀ e ∉ Set.range (step D l),
      owner D (source (lo r) D e) ∉ middleBox r x y t ∧
      owner D (target (hi r) D e) ∉ middleBox r x y t := by
  intro r x y t D p l size h e absent
  have out : e.1 ∉ Set.range l := by
    rcases e with ⟨i,j⟩
    change i ∉ Set.range l
    rintro ⟨a,rfl⟩
    exact absent ⟨⟨a,j⟩,rfl⟩
  obtain ⟨first,last,_⟩ := Patchwork.pathEnds r 0 0 0 0 D e
  rw [first]
  constructor
  · intro hit
    exact out (near_link (k := 0) h (by omega) hit (by simp [far,within,close]))
  intro hit
  apply out
  apply near_link (k := 1) h (by omega) hit
  unfold far within close at last ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion
