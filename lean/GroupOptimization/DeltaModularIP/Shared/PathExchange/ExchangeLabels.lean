import GroupOptimization.DeltaModularIP.Shared.Detour.Wall

/-! # Separating the vertices and steps of one path from the rest of a graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ}

def shorten (D : E → ℕ) (f : E) (i : E) := if i = f then 0 else D i

def direct (D : E → ℕ) (f : E) : Steps (shorten D f) := ⟨f,0⟩

def nodes (V : Type) (D : E → ℕ) (f : E) :
    Nodes V (shorten D f) → Nodes V D :=
  Sum.map id (fun t ↦ ⟨t.1,Fin.castLE (by unfold shorten; split <;> omega) t.2⟩)

def other (D : E → ℕ) (f : E) : Others (direct D f) → Steps D :=
  fun t ↦ ⟨t.val.1,Fin.castLE (by unfold shorten; split <;> omega) t.val.2⟩

def onPath (D : E → ℕ) (f : E) : Fin (D f + 1) → Steps D := fun i ↦ ⟨f,i⟩

def internal (V : Type) (D : E → ℕ) (f : E) : Fin (D f) → Nodes V D :=
  fun i ↦ .inr ⟨f,i⟩

open Tracks Wall Perimeter PortCut

variable {r : ℕ} {l : Link r} {P Q : Site r}

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Reindexing the vertices and links after shortening a path -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Function Subdivision Detour

variable {E V : Type} {D : E → ℕ} {f i : E}

private theorem off (j : Fin (shorten D f i + 1))
    (ne : (⟨i,j⟩ : Steps (shorten D f)) ≠ direct D f) : i ≠ f := by
  rintro rfl
  apply ne
  have h : j = 0 := by
    apply Fin.ext
    have bound := j.isLt
    simp [shorten] at bound
    omega
  rw [h]
  rfl

private theorem elim_bijective {A B C : Type} (p : A → C) (q : B → C)
    (left : Injective p) (right : Injective q) (apart : ∀ x y, p x ≠ q y)
    (onto : Surjective (Sum.elim p q)) : Bijective (Sum.elim p q) := by
  refine ⟨?_,onto⟩
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (left eq)
  · exact (apart x y eq).elim
  · exact (apart y x eq.symm).elim
  exact congrArg Sum.inr (right eq)

private theorem nodes_bijective (V : Type) (D : E → ℕ) (f : E) :
    Bijective (Sum.elim (nodes V D f) (internal V D f)) := by
  apply elim_bijective
  · rintro (x|⟨i,j⟩) (y|⟨k,l⟩) eq
    · exact congrArg Sum.inl (Sum.inl.inj eq)
    · cases eq
    · cases eq
    have sameIndex : i = k := (Sigma.mk.inj (Sum.inr.inj eq)).1
    subst k
    have same : j = l := Fin.ext
      (congrArg (fun p : Σ e, Fin (D e) ↦ p.2.val) (Sum.inr.inj eq))
    rw [same]
  · intro j k eq
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj eq)).2
  · rintro (x|⟨i,j⟩) k eq
    · cases eq
    have same : i = f := (Sigma.mk.inj (Sum.inr.inj eq)).1
    have h := j.isLt
    simp [shorten,same] at h
  rintro (v|⟨i,j⟩)
  · exact ⟨.inl (.inl v),rfl⟩
  by_cases same : i = f
  · subst i
    exact ⟨.inr j,rfl⟩
  let k : Fin (shorten D f i) := ⟨j.val, by simp [shorten,same]⟩
  exact ⟨.inl (.inr ⟨i,k⟩),rfl⟩

private theorem steps_bijective (D : E → ℕ) (f : E) :
    Bijective (Sum.elim (other D f) (onPath D f)) := by
  apply elim_bijective
  · rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ eq
    have sameIndex : i = k := (Sigma.mk.inj eq).1
    subst k
    have same : j = l := Fin.ext (congrArg (fun p : Steps D ↦ p.2.val) eq)
    subst l
    rfl
  · intro j k eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  · rintro ⟨⟨i,j⟩,hi⟩ k eq
    exact off j hi (Sigma.mk.inj eq).1
  rintro ⟨i,j⟩
  by_cases same : i = f
  · subst i
    exact ⟨.inr j,rfl⟩
  let k : Fin (shorten D f i + 1) := ⟨j.val, by simpa [shorten,same] using j.isLt⟩
  have ne : (⟨i,k⟩ : Steps (shorten D f)) ≠ direct D f :=
    fun eq ↦ same (congrArg Sigma.fst eq)
  exact ⟨.inl ⟨⟨i,k⟩,ne⟩,rfl⟩

theorem labels :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E V : Type} (D : E → ℕ) (f : E),
      Bijective (Sum.elim (nodes V D f) (internal V D f)) ∧
      Bijective (Sum.elim (other D f) (onPath D f)) := by
  intro E V D f
  exact ⟨nodes_bijective V D f,steps_bijective D f⟩

theorem ends :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E V : Type} (a z : E → V) (D : E → ℕ) (f : E),
      let g := direct D f
      let a' := source a (shorten D f)
      let z' := target z (shorten D f)
      a' g = .inl (a f) ∧ z' g = .inl (z f) ∧
      ∀ k : Others g, source a D (other D f k) = nodes V D f (a' k.val) ∧
        target z D (other D f k) = nodes V D f (z' k.val) := by
  intro E V a z D f
  refine ⟨rfl,?_,?_⟩
  · have last : (0 : Fin (shorten D f f + 1)) = Fin.last _ := by
      apply Fin.ext
      simp [shorten]
    simp only [direct,target,last,Fin.lastCases_last]
  rintro ⟨⟨i,j⟩,ne⟩
  have len : shorten D f i = D i := by simp [shorten,off j ne]
  constructor
  · cases j using Fin.cases
    · rfl
    · rfl
  cases j using Fin.lastCases with
  | last =>
    have last (h : shorten D f i + 1 ≤ D i + 1) :
        Fin.castLE h (Fin.last (shorten D f i)) = Fin.last (D i) :=
      Fin.ext len
    simp only [target,other,last,Fin.lastCases_last,nodes,Sum.map_inl,id_eq]
  | cast j =>
    have cast (h : shorten D f i + 1 ≤ D i + 1) :
        Fin.castLE h j.castSucc = (Fin.castLE len.le j).castSucc := rfl
    simp only [target,other,cast,Fin.lastCases_castSucc,nodes,Sum.map_inr]

theorem owners :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    open Tracks Wall Perimeter PortCut in
    ∀ r (D : Link r → ℕ) (l : Link r) v,
      owner D (nodes (Site r) D l v) = owner (shorten D l) v := by
  rintro r D l (v|⟨i,j⟩) <;> rfl

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Thinning a pinned trial without losing the other injection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open PotentialTable TableCut Mark Switch

variable {T : Relations.Rel F V} {A B : Set V} {Y : Set W} {own : V → W}

def trial (T : Relations.Rel F V) (A B : Set V) :=
  ∃ H : Set F, let U := Block.center T (Sum.inl '' H)
               finrank (ZMod 2) U = A.ncard ∧ Spans U (Sum.inr '' A) ∧ Spans U (Sum.inr '' B)

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end
