import GroupOptimization.DeltaModularIP.Shared.PortCut.Squares

/-! # Simultaneous regularity for a member of a disjoint family -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag

variable {E I : Type} {U : Space E} {n k : ℕ} {S : I → Set E}

def IndependentProjections (U : Space E) (S : I → Set E) :=
  ∀ i x, x ∈ U → ∃ y ∈ U, ∀ j, ∀ e ∈ S j, y e = (S i).indicator x e

def IndependentSections (U : Space E) (S : I → Set E) :=
  ∀ i x, x ∈ U → (∀ e, e ∉ ⋃ j, S j → x e = 0) → (S i).indicator x ∈ U

def Both (U : Space E) (S : Set E) :=
  Regular (project U S) ∧ Regular (sectionSpace U S)

end GroupOptimization.DeltaModularIP.Shared.Patchwork

end

/-! # Separating physical parts and potential differences on disjoint neighborhoods -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision

variable {E I F V H : Type} {a z : E → V} {T : Relations.Rel F V}
    {q : F → H} {o : V} {N : I → Set V} {M : I → Set H} {L : I → Set E}

def labels (q : F → H) (M : I → Set H) (L : I → Set E) (i : I) : Set (F ⊕ E) :=
  Sum.inl '' (q ⁻¹' M i) ∪ Sum.inr '' L i

def Home (T : Relations.Rel F V) (q : F → H) (o : V) (N : I → Set V) (M : I → Set H) :=
  (∀ i, ∀ h ∈ M i, ∀ v, v ≠ o → meets T q h v → v ∈ N i) ∧
  ∀ i j h v w, v ∈ N i → w ∈ N j → v ≠ o → w ≠ o →
    meets T q h v → meets T q h w → i = j

def Edges (a z : E → V) (N : I → Set V) (L : I → Set E) :=
  (∀ i, ∀ e ∈ L i, a e ∈ N i ∧ z e ∈ N i) ∧
  ∀ i j e, a e ∈ N i → z e ∈ N j → i = j

end GroupOptimization.DeltaModularIP.Shared.Patchwork

end

/-! # Grounding the exterior of a row of squares -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

def hood (r x y n k : ℕ) : Set (Site r) :=
  {P | x ≤ col P + (k+5) ∧ col P < x + n + (k+5) ∧
       y ≤ row P + (k+5) ∧ row P < y + n + (k+5)}

def pathsAt (D : Link r → ℕ) (X : Set (Site r)) : Set (Steps D) :=
  {e | lo r e.1 ∈ X}

end GroupOptimization.DeltaModularIP.Shared.Patchwork

end

/-! # A separated row of squares inside one localized patch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

def touched (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (X : Set (Site r)) := {h | ∃ P ∈ X, Active D T q h P}

def region (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (X : Set (Site r)) : Set (F ⊕ Steps D) :=
  Sum.inl '' (q ⁻¹' touched D T q X) ∪ Sum.inr '' pathsAt D X

def Row (r k : ℕ) (X : Set (Site r)) (x : I → ℕ) (y n : ℕ) :=
  (∀ i, room r (x i) y n ∧ hood r (x i) y n k ⊆ X) ∧
    ∀ i j, ∀ P ∈ hood r (x i) y n k, ∀ Q ∈ hood r (x j) y n k,
      far (k+1) P Q → i = j

def units (k m : ℕ) := (m+1) * (4*k+20)

end GroupOptimization.DeltaModularIP.Shared.Patchwork

end

/-! # A row of separated square neighborhoods and the owners of path ends -/

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Subdivision Tracks Wall PortCut

theorem place :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations PotentialTable TableRegion Perimeter in
    ∀ (r k a b s m : ℕ), room r a b s → 2 * units k m ≤ s →
      ∃ (x : Fin m → ℕ) (y n : ℕ), 1 ≤ n ∧ s ≤ 2 * units k m * n ∧
        Row r k (square r a b s) x y n := by
  intro r k a b s m fits large
  let n := s / units k m
  have positive : 0 < units k m := by unfold units; positivity
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le positive).mpr
    ((Nat.mul_le_mul_right _ (show 1 ≤ 2 by decide)).trans large)
  have bound : units k m * n ≤ s := Nat.mul_div_le _ _
  have size : s ≤ 2 * units k m * n := by
    have low : units k m ≤ units k m * n := by simpa using Nat.mul_le_mul_left _ hn
    have rem := Nat.mod_lt s positive
    have eq : s % units k m + units k m * n = s := Nat.mod_add_div _ _
    rw [mul_assoc]
    omega
  let w := (4*k+20)*n
  let x (i : Fin m) := a+k+5 + i.val*w
  have budget : (m+1)*w ≤ s := by simpa only [units,mul_assoc] using bound
  have width : n + 3*(k+5) ≤ w := by
    have h := Nat.mul_le_mul_left (4*k+19) hn
    have eq : w = (4*k+19)*n+n := by unfold w; ring
    omega
  have step (i j : Fin m) (lt : i < j) : x i + w ≤ x j := by
    have le := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from lt)
    rw [Nat.add_mul,one_mul] at le
    unfold x
    omega
  refine ⟨x,b+k+5,n,hn,size,?_,?_⟩
  · intro i
    have le := (Nat.mul_le_mul_right w (show i.val+1 ≤ m+1 by omega)).trans budget
    rw [Nat.add_mul,one_mul] at le
    have lower : a+k+5 ≤ x i := Nat.le_add_right _ _
    have upper : x i + w ≤ a+k+5+s := by unfold x; omega
    constructor
    · unfold room at fits ⊢
      omega
    intro P hp
    simp only [square,hood,Set.mem_ofPred_eq] at hp ⊢
    omega
  intro i j P hp Q hq near
  simp only [hood,Set.mem_ofPred_eq,far,within,close] at hp hq near
  rcases lt_trichotomy i j with lt | eq | gt
  · have := step i j lt
    omega
  · exact eq
  have := step j i gt
  omega

theorem pathEnds :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations PotentialTable TableRegion Perimeter in
    ∀ (r k a b s : ℕ) (D : Link r → ℕ) (e : Steps D),
      owner D (source (lo r) D e) = lo r e.1 ∧
      far 1 (lo r e.1) (owner D (target (hi r) D e)) ∧
      (lo r e.1 ∈ square r a b s →
        owner D (source (lo r) D e) ∈ hood r a b s k ∧
        owner D (target (hi r) D e) ∈ hood r a b s k) := by
  rintro r k a b s D ⟨e,j⟩
  have first : owner D (source (lo r) D ⟨e,j⟩) = lo r e := by
    cases j using Fin.cases <;> simp [source,owner]
  have next : far 1 (lo r e) (owner D (target (hi r) D ⟨e,j⟩)) := by
    have step := (wallSteps r (lo r e) (hi r e)).mp ⟨e,rfl,rfl⟩
    cases j using Fin.lastCases <;> simp [target,owner,far,within,close]
    omega
  refine ⟨first,next,?_⟩
  intro hit
  rw [first]
  simp only [square,hood,Set.mem_ofPred_eq,far,within,close] at hit next ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.Patchwork

/-! # Separation of the labels assigned to a row of squares -/

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open TableRegion Subdivision Tracks Wall Perimeter PortCut

private theorem contained (r x y n k : ℕ) : square r x y n ⊆ hood r x y n k := by
  intro P hp
  simp only [square,hood,Set.mem_ofPred_eq] at hp ⊢
  omega

theorem smaller :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations PotentialTable in
    ∀ {F H : Type} (r k a b s : ℕ) (D : Link r → ℕ)
      (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)) (o : Site r)
      (x y n : ℕ),
      Good D T q B o k a b s → 1 ≤ n → room r x y n → hood r x y n k ⊆ square r a b s →
        Good D T q B o k x y n := by
  rintro F H r k a b s D T q B o x y n
    ⟨faith,even,parts,away,_,_,win,dis,patch⟩ pos fits sub
  have inside := (contained _ _ _ _ _).trans sub
  refine ⟨faith,even,parts,away,pos,fits,inside.trans win,dis.mono_left inside,?_⟩
  rintro h ⟨P,hp,hit⟩
  exact patch h ⟨P,inside hp,hit⟩

theorem compatible :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations PotentialTable in
    ∀ {F H I : Type} (r k a b s : ℕ) (D : Link r → ℕ)
      (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)) (o : Site r)
      (x : I → ℕ) (y n : ℕ),
      Good D T q B o k a b s → Row r k (square r a b s) x y n →
      let N := fun i ↦ owner D ⁻¹' hood r (x i) y n k
      let M := fun i ↦ touched D T q (square r (x i) y n)
      let L := fun i ↦ pathsAt D (square r (x i) y n)
      Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧
      Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧
      Home T q (.inl o) N M ∧ Edges (source (lo r) D) (target (hi r) D) N L ∧
      Pairwise (fun i j ↦ Disjoint (labels q M L i) (labels q M L j)) := by
  rintro F H I r k a b s D T q B o x y n ⟨_,_,_,away,_,_,win,_,patch⟩ row
  let N := fun i ↦ owner D ⁻¹' hood r (x i) y n k
  let M := fun i ↦ touched D T q (square r (x i) y n)
  let L := fun i ↦ pathsAt D (square r (x i) y n)
  have apart : Pairwise (fun i j ↦ Disjoint (N i) (N j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun v hi hj ↦ ne (row.2 i j (owner D v) hi (owner D v) hj ?_)
    unfold far within close
    omega
  have witness (i : I) (h : H) (hit : h ∈ M i) :
      ∃ v ∈ N i, v ≠ Sum.inl o ∧ meets T q h v ∧ owner D v ∈ square r (x i) y n := by
    obtain ⟨_,hp,v,rfl,contact⟩ := hit
    have hv := contained _ _ _ _ k hp
    refine ⟨v,hv,?_,contact,hp⟩
    rintro rfl
    exact away.2.2 (win ((row.1 i).2 hv))
  have related (i : I) (h : H) (v w : Mark D) (hv : v ∈ N i)
      (nv : v ≠ .inl o) (nw : w ≠ .inl o) (cv : meets T q h v) (cw : meets T q h w) :
      far k (owner D v) (owner D w) :=
    patch h ⟨_,(row.1 i).2 hv,v,rfl,cv⟩ _ _ ⟨v,nv,rfl,cv⟩ ⟨w,nw,rfl,cw⟩
  have home : Home T q (.inl o) N M := by
    constructor
    · intro i h hit w nw cw
      obtain ⟨v,hv,nv,cv,hp⟩ := witness i h hit
      have near := related i h v w hv nv nw cv cw
      change owner D w ∈ hood r (x i) y n k
      simp only [square,hood,Set.mem_ofPred_eq,far,within,close] at hp near ⊢
      omega
    intro i j h v w hv hw nv nw cv cw
    have near := related i h v w hv nv nw cv cw
    apply row.2 i j (owner D v) hv (owner D w) hw
    unfold far within close at near ⊢
    omega
  have groups : Pairwise (fun i j ↦ Disjoint (M i) (M j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun h hi hj ↦ ?_
    obtain ⟨v,hv,nv,cv,_⟩ := witness i h hi
    exact Set.disjoint_left.mp (apart ne) hv (home.1 j h hj v nv cv)
  have edges : Edges (source (lo r) D) (target (hi r) D) N L := by
    refine ⟨fun i e he ↦ (pathEnds r k (x i) y n D e).2.2 he,?_⟩
    intro i j e ha hz
    obtain ⟨eq,near,_⟩ := pathEnds r k (x i) y n D e
    apply row.2 i j (owner D (source (lo r) D e)) ha (owner D (target (hi r) D e)) hz
    rw [eq]
    unfold far within close at near ⊢
    omega
  refine ⟨apart,groups,home,edges,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro (f | e) hi hj
  · simp only [labels,Set.mem_union,Set.mem_image,Set.mem_preimage,Sum.inl.injEq,
      reduceCtorEq,and_false,exists_false,or_false,exists_eq_right] at hi hj
    exact Set.disjoint_left.mp (groups ne) hi hj
  simp only [labels,Set.mem_union,Set.mem_image,Sum.inr.injEq,
    reduceCtorEq,and_false,exists_false,false_or,exists_eq_right] at hi hj
  exact Set.disjoint_left.mp (apart ne) (edges.1 i e hi).1 (edges.1 j e hj).1

end GroupOptimization.DeltaModularIP.Shared.Patchwork
