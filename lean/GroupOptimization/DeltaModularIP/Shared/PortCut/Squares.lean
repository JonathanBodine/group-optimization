import GroupOptimization.DeltaModularIP.Shared.Perimeter.Ends

/-! # Erasing the two off-diagonal rectangles of a pivot chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

def cross (p : I → E) (f : Chart I E) (L : Set E) :=
  ((mask L).comp f).comp (mask (p ⁻¹' L)ᶜ)

def rectified (p : I → E) (f : Chart I E) (L R : Set E) :=
  f - (cross p f L + cross p f R)

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

/-! # Bounding the order of a cut from a pinned basis test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

def Sample (F : Type) (own : V → W) (X : Set W) (A : Set (F ⊕ V)) :=
  A ⊆ Sum.inr '' (own ⁻¹' X) ∧
    ∀ u v, Sum.inr u ∈ A → Sum.inr v ∈ A → own u = own v → u = v

def Allowed (F : Type) (own : V → W) (X : Set W) (Y : Set V) (A C : Set (F ⊕ V)) :=
  Sample F own X A ∧ C ⊆ Sum.inr '' Y

def RankTest (T : Relations.Rel F V) (own : V → W) (X : Set W) (Y : Set V) (k : ℕ) :=
  ∀ A C H m, Allowed F own X Y A C → A.ncard = m → C.ncard = m →
    Shows T (physical F V) A C m H → m ≤ k

def Isolates (T : Relations.Rel F V) (own : V → W) (X : Set W) (Y : Set V)
    (k : ℕ) (B : Set W) (L R : Set (F ⊕ V)) :=
  B ⊆ X ∧ B.ncard ≤ k ∧ Disjoint L R ∧ physical F V ⊆ L ∪ R ∧
  (Sum.inr '' (own ⁻¹' (X \ B))) ⊆ L ∧ (Sum.inr '' Y) ⊆ R ∧
    rk T L + rk T R ≤ finrank (ZMod 2) T + k

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

/-! # Refining a partition along an assigned cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

def Keeps (T T' : Relations.Rel F V) (q : F → H) (t : F → H × Bool) (o : V) :=
  Supports T' t ∧ (∀ e, (t e).1 = q e) ∧
    ∀ j v, v ≠ o → meets T' t j v → meets T q j.1 v

def Separates (T : Relations.Rel F V) (t : F → H × Bool)
    (own : V → W) (X : Set W) (Y : Set V) (o : V) :=
  ∀ j v, v ≠ o → meets T t j v →
    (own v ∈ X → j.2 = true) ∧ (v ∈ Y → j.2 = false)

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

/-! # The rank test along one subdivided link and its union over a small set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

def square (r x y n : ℕ) : Set (Site r) :=
  {P | x ≤ col P ∧ col P < x + n ∧ y ≤ row P ∧ row P < y + n}

def room (r x y n : ℕ) :=
  10 ≤ x ∧ x + n + 10 ≤ 2*r ∧ 10 ≤ y ∧ y + n + 10 ≤ r

def internalMarks (D : Link r → ℕ) (e : Link r) : Set (Mark D) :=
  Set.range (fun j : Fin (D e) ↦ Sum.inr ⟨e,j⟩)

/-- The outer side is a multiple of four. No convention for rounding is needed. -/
def PathTest (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (h : ℕ) :=
  ∀ x y n, 1 ≤ n → room r x y (4*n) → square r x y (4*n) ⊆ window r →
    ∀ e : Link r, lo r e ∉ square r x y (4*n) → hi r e ∉ square r x y (4*n) →
      RankTest T (owner D) (square r (x+n) (y+n) (2*n)) (internalMarks D e) h

def joint (k h : ℕ) := k * 3 * (h + 1)

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

/-! # Choosing a large central square twice while avoiding a short list of sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

def scale (k m : ℕ) := 64000 * (k+1) * (m+1)

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

/-! # Two nested squares avoiding the prescribed sites -/

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Wall Tracks Perimeter

/-- Among consecutive bands of columns there is one missing all the sites. -/
private theorem emptyBand {r k : ℕ} (B : Set (Site r)) (few : B.ncard ≤ k) (a w : ℕ) :
    ∃ x, a ≤ x ∧ x+w ≤ a+(k+1)*w ∧ ∀ P ∈ B, ¬ (x ≤ col P ∧ col P < x+w) := by
  let start (i : Fin (k+1)) := a + i.val*w
  by_contra! miss
  have hit (i : Fin (k+1)) : ∃ P : B, start i ≤ col P.val ∧ col P.val < start i + w := by
    have end_le : start i + w ≤ a+(k+1)*w := by
      rw [show start i + w = a + (i.val+1)*w by simp [start,Nat.add_mul,add_assoc]]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right w i.isLt) _
    obtain ⟨P,hp,left,right⟩ := miss (start i) (Nat.le_add_right _ _) end_le
    exact ⟨⟨P,hp⟩,left,right⟩
  choose p left right using hit
  have apart (i j : Fin (k+1)) (lt : i < j) : p i ≠ p j := by
    have next : start i + w ≤ start j := by
      have le := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from lt)
      rw [Nat.add_mul,one_mul] at le
      unfold start
      omega
    intro eq
    have l := left j
    have u := right i
    rw [eq] at u
    omega
  have inj : Function.Injective p := by
    intro i j eq
    exact le_antisymm (le_of_not_gt (fun h ↦ apart _ _ h eq.symm))
      (le_of_not_gt (fun h ↦ apart _ _ h eq))
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at bound
  omega

private theorem chooseScale (r k m : ℕ) (large : scale k m ≤ r) :
    ∃ s, 1 ≤ s ∧ 32000 * ((k+1)*((m+1)*s)) ≤ r ∧ r ≤ scale k m * s := by
  let d := 32000*(k+1)*(m+1)
  have pos : 0 < d := by unfold d; positivity
  have twice : scale k m = 2*d := by unfold scale d; ring
  rw [twice] at large ⊢
  let s := r/d
  have ones : 1 ≤ s := (Nat.le_div_iff_mul_le pos).mpr
    ((Nat.mul_le_mul_right d (show 1 ≤ 2 by decide)).trans large)
  have lower : d*s ≤ r := Nat.mul_div_le _ _
  have upper := Nat.mod_lt r pos
  have split : r%d + d*s = r := Nat.mod_add_div _ _
  have ds : d ≤ d*s := by simpa using Nat.mul_le_mul_left d ones
  refine ⟨s,ones,?_,?_⟩
  · simpa only [d,mul_assoc] using lower
  rw [mul_assoc]
  omega

theorem twoSquares :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations TableEdit TableCut PotentialTable TableRegion Replication in
    open BoxGrid Subdivision in
    ∀ (r k m : ℕ), scale k m ≤ r → ∀ B : Set (Site r), B.ncard ≤ k →
      ∃ x y n : ℕ, 1 ≤ n ∧ room r x y (4*n) ∧ square r x y (4*n) ⊆ window r ∧
        (∀ P ∈ B, ∀ Q ∈ square r x y (4*n), ¬ far 1 P Q) ∧
        ∀ C : Set (Site r), C.ncard ≤ m →
          ∃ a b s : ℕ, 1 ≤ s ∧ r ≤ scale k m * s ∧ room r a b s ∧
            square r a b s ⊆ square r (x+n) (y+n) (2*n) ∧ Disjoint (square r a b s) C := by
  intro r k m large B few
  obtain ⟨s,positive,budget,scaleBound⟩ := chooseScale r k m large
  let n := (m+1)*s
  change 32000 * ((k+1)*n) ≤ r at budget
  have hn : 1 ≤ n := Nat.mul_pos (Nat.succ_pos _) positive
  have length : n ≤ (k+1)*n := by simpa using Nat.mul_le_mul_right n (Nat.succ_pos k)
  obtain ⟨x,hx,ux,empty⟩ := emptyBand B few r (8*n)
  rw [show (k+1)*(8*n) = 8*((k+1)*n) by ring] at ux
  refine ⟨x+1,r/2,n,hn,?_,?_,?_,?_⟩
  · unfold room
    omega
  · intro P hp
    simp only [square,window,Set.mem_ofPred_eq,close] at hp ⊢
    omega
  · intro P hp Q hq near
    apply empty P hp
    simp only [square,Set.mem_ofPred_eq,far,within,close] at hq near
    omega
  intro C small
  obtain ⟨a,ha,ua,clear⟩ := emptyBand C small (x+1+n) s
  change a+s ≤ x+1+n+n at ua
  refine ⟨a,r/2+n,s,positive,scaleBound,?_,?_,?_⟩
  · unfold room
    omega
  · intro P hp
    simp only [square,Set.mem_ofPred_eq] at hp ⊢
    omega
  exact Set.disjoint_left.mpr fun P hp hc ↦ clear P hc ⟨hp.1,hp.2.1⟩

theorem corner :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations TableEdit TableCut PotentialTable TableRegion Replication in
    open BoxGrid Subdivision in
    ∀ r : ℕ, 10 ≤ r → ∃ o : Site r, col o = 2 ∧ row o = 1 ∧ o ∉ window r := by
  intro r hr
  have point : Point r 2 1 := by unfold Point; omega
  obtain ⟨o,x,y⟩ := (wallPoints r).2.1 _ _ point
  refine ⟨o,x,y,?_⟩
  simp only [window,Set.mem_ofPred_eq,close]
  omega

end GroupOptimization.DeltaModularIP.Shared.PortCut

/-! # Locality outside a single remote branch vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

def remote (o : Site r) := col o = 2 ∧ row o = 1 ∧ o ∉ window r

/-- Only the branch coordinate of the remote site is excluded.
The internal coordinates that it owns are still tested. -/
def used (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (j : H) (o P : Site r) :=
  ∃ v : Mark D, v ≠ .inl o ∧ owner D v = P ∧ meets T q j v

def Patch (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (X : Set (Site r)) (o : Site r) (k : ℕ) :=
  ∀ j, (∃ P ∈ X, Active D T q j P) →
    ∀ P Q, used D T q j o P → used D T q j o Q → far k P Q

def Good (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (B : Set (Site r)) (o : Site r) (k x y n : ℕ) :=
  Faithful T ∧ EvenMarks T ∧ LocalParts D T q B k ∧ remote o ∧
  1 ≤ n ∧ room r x y n ∧ square r x y n ⊆ window r ∧
    Disjoint (square r x y n) B ∧ Patch D T q (square r x y n) o k

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

/-! # Which sites remain active after clearing the exceptional paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

private theorem old (keeps : Keeps T T' q t (.inl o)) {j : H × Bool}
    (act : used D T' t j o P) : Active D T q j.1 P := by
  obtain ⟨v,ne,own,hit⟩ := act
  exact ⟨v,own,keeps.2.2 j v ne hit⟩

private theorem away {j : H × Bool} (ne : P ≠ o) (act : Active D T' t j P) :
    used D T' t j o P := by
  obtain ⟨v,own,hit⟩ := act
  refine ⟨v,?_,own,hit⟩
  rintro rfl
  exact ne own.symm

theorem preserve :
    ∀ {F H : Type} (r k : ℕ) (D : Link r → ℕ) (T T' : Relations.Rel F (Mark D))
      (q : F → H) (t : F → H × Bool) (B X : Set (Site r)) (o : Site r),
      LocalParts D T q B k → remote o → X ⊆ window r → Disjoint X B →
      Keeps T T' q t (.inl o) → Separates T' t (owner D) X (owner D ⁻¹' B) (.inl o) →
        LocalParts D T' t (insert o B) k ∧ Patch D T' t X o k := by
  intro F H r k D T T' q t B X o part corner win clear keeps split
  constructor
  · refine ⟨keeps.1,?_⟩
    rintro j ⟨A,inA,outA,actA⟩ P Q outP outQ actP actQ
    simp only [Set.mem_insert_iff,not_or] at outA outP outQ
    exact part.2 j.1 ⟨A,inA,outA.2,old keeps (away outA.1 actA)⟩
      P Q outP.2 outQ.2 (old keeps (away outP.1 actP)) (old keeps (away outQ.1 actQ))
  rintro j ⟨A,inA,actA⟩ P Q actP actQ
  have hit := away (o := o) (show A ≠ o from fun he ↦ corner.2.2 (he ▸ win inA)) actA
  have left : j.2 = true := by
    obtain ⟨v,ne,rfl,mv⟩ := hit
    exact (split j v ne mv).1 inA
  have off (Z) (act : used D T' t j o Z) : Z ∉ B := by
    obtain ⟨v,ne,rfl,mv⟩ := act
    intro h
    have right := (split j v ne mv).2 h
    simp [left] at right
  exact part.2 j.1 ⟨A,inWindow r (win inA),Set.disjoint_left.mp clear inA,old keeps hit⟩
    P Q (off P actP) (off Q actQ) (old keeps actP) (old keeps actQ)

end GroupOptimization.DeltaModularIP.Shared.PortCut

end
