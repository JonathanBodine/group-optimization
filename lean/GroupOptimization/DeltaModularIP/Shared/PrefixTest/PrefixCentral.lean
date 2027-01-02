import GroupOptimization.DeltaModularIP.Shared.Laminar.Collapse

/-! # Removing one position from a compatible split -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J K X Y E M F : Type} {d k m n p r s t l b : ℕ}

def compatible (x y : Bits I) :=
  ¬ ∀ a b : ZMod 2, ∃ i, x i = a ∧ y i = b

def family (A : Set (Bits I)) := ∀ x ∈ A, ∀ y ∈ A, compatible x y

def apart (x : Bits I) (u v : I) := x u ≠ x v

def change (x : Bits I) (u : I) : Bits I := fun i ↦ if i = u then x i + 1 else x i

def alone (x : Bits I) (u : I) := ∀ i, x i = x u → i = u

def thick (x : Bits I) := ∀ (u v : I), ∃ i, i ≠ u ∧ i ≠ v ∧ x i = x u

def witnessed (A : Set (Bits I)) (u v : I) :=
  ∃ x ∈ A, apart x u v ∧ thick x ∧ change x u ∈ A ∧ change x v ∈ A

def same (x y : Bits I) := ∀ i j, x i = x j ↔ y i = y j

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

end

/-! # Repeated corrections to three adjacent prefixes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J K X Y E M F : Type} {d k m n p r s t l b : ℕ}

def initial (n k : ℕ) : Bits (Fin (n+1)) := fun i ↦ if i.val < k then 1 else 0

def spaced (v : Fin 11 → Fin n) :=
  ∀ i j, i < j → (v i).val + 1 < (v j).val

def row (v : Fin 11 → Fin n) (T : Fin 3 → Bits (Fin (n+1))) (i : Fin 11) (d : Fin 3) :=
  initial n ((v i).val + d.val) + T d

structure Sample (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
    (T : Fin 3 → Bits (Fin (n+1))) : Prop where
  gap : spaced v
  base : ∀ i d, T d (v i).castSucc = 0
  mem : ∀ i d, row v T i d ∈ A

def Prefixes (A : Set (Bits (Fin (n+1)))) (k : ℕ) :=
  ∃ B : Set (Bits (Fin (n+1))), B.ncard ≤ 2^k ∧
    ∀ c : Fin (n+2), ∃ y ∈ B, initial n c.val + y ∈ A

def closed (A : Set (Bits I)) := ∀ u ∈ A, ∀ b : ZMod 2, (fun i ↦ u i + b) ∈ A

def exceptions (k : ℕ) := 20 * (2^k * 2)^3

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

end

/-! # Bounded rank corrections with all prefix rows present -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J K X Y E M F : Type} {d k m n p r s t l b : ℕ}

def corrections (f : J → Bits I) (k : ℕ) (A : Set (Bits I)) :=
  ∃ V : Space I, finrank (ZMod 2) V ≤ k ∧ ∀ j, ∃ v ∈ V, f j - v ∈ A

def containsAll (f : J → Bits (Fin (n+1))) :=
  ∀ c : Fin (n+2), ∃ j, f j = initial n c.val

def adjacent (n : ℕ) : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Fin n) where
  toFun x i := x i.castSucc + x i.succ
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; ac_rfl
  map_smul' _ _ := by funext i; simp [mul_add]

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

end

/-! # The two adjacent changes at the central sampled prefix -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Relations

variable {n : ℕ} {A : Set (Bits (Fin (n+1)))} {v : Fin 11 → Fin n}
    {T : Fin 3 → Bits (Fin (n+1))}

private theorem leftValue (s : Sample A v T) (i j : Fin 11) (lt : j < i) :
    row v T i 1 (v j).castSucc = 1 := by
  have gap := s.gap j i lt
  simp [row,initial,s.base,show (v j).val < (v i).val + 1 by omega]

private theorem rightValue (s : Sample A v T) (i j : Fin 11) (lt : i < j) :
    row v T i 1 (v j).castSucc = 0 := by
  have gap := s.gap i j lt
  simp [row,initial,s.base,show ¬(v j).val < (v i).val + 1 by omega]

private theorem successor (fam : family A) (s : Sample A v T) : T 1 (v 5).succ = 0 := by
  by_contra ne
  have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ ne
  have lo := s.gap 1 5 (by decide)
  have hi := s.gap 5 9 (by decide)
  apply fam _ (s.mem 1 1) _ (s.mem 9 1)
  intro a b
  have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl
  · exact ⟨(v 10).castSucc,rightValue s _ _ (by decide),rightValue s _ _ (by decide)⟩
  · exact ⟨(v 5).castSucc,rightValue s _ _ (by decide),leftValue s _ _ (by decide)⟩
  · refine ⟨(v 5).succ, ?_, ?_⟩
    · simp [row,initial,one,show ¬ (v 5).val < (v 1).val by omega]
    · simp [row,initial,one,show (v 5).val < (v 9).val by omega, CharTwo.add_self_eq_zero]
  · exact ⟨(v 0).castSucc,leftValue s _ _ (by decide),leftValue s _ _ (by decide)⟩

private theorem thickCenter (s : Sample A v T) : thick (row v T 5 1) := by
  intro u w
  have pick (a b c : Fin 11) (ab : a < b) (bc : b < c)
      (eq : ∀ j, j = a ∨ j = b ∨ j = c → row v T 5 1 (v j).castSucc = row v T 5 1 u) :
      ∃ i, i ≠ u ∧ i ≠ w ∧ row v T 5 1 i = row v T 5 1 u := by
    have first : (v a).castSucc < (v b).castSucc := Nat.lt_of_succ_lt (s.gap a b ab)
    have second : (v b).castSucc < (v c).castSucc := Nat.lt_of_succ_lt (s.gap b c bc)
    by_cases ha : (v a).castSucc = u ∨ (v a).castSucc = w
    · by_cases hb : (v b).castSucc = u ∨ (v b).castSucc = w
      · exact ⟨(v c).castSucc,by omega,by omega,eq c (.inr (.inr rfl))⟩
      exact ⟨(v b).castSucc,by omega,by omega,eq b (.inr (.inl rfl))⟩
    exact ⟨(v a).castSucc,by omega,by omega,eq a (.inl rfl)⟩
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (row v T 5 1 u) with zero | one
  · apply pick 6 7 8 (by decide) (by decide)
    rintro j (rfl | rfl | rfl) <;> exact (rightValue s _ _ (by decide)).trans zero.symm
  · apply pick 0 1 2 (by decide) (by decide)
    rintro j (rfl | rfl | rfl) <;> exact (leftValue s _ _ (by decide)).trans one.symm

private theorem changeInitial (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    change (initial n i.val + x) i = initial n (i.val+1) + x := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [change,initial,add_comm]
  · have cmp : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [change,eq,initial,cmp]

theorem centralOf (equal : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
      (T : Fin 3 → Bits (Fin (n+1))), family A → Sample A v T → ∀ d e, T d = T e)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
      (T : Fin 3 → Bits (Fin (n+1))), family A → Sample A v T →
      witnessed A (v 5).castSucc (v 5).succ := by
  intro n A v T fam s
  have sameT := equal A v T fam s
  refine ⟨row v T 5 1, s.mem 5 1, ?_, thickCenter s, ?_, ?_⟩
  · simp [apart,row,initial,s.base,successor fam s]
  · have flip : change (row v T 5 0) (v 5).castSucc = row v T 5 1 := by
      unfold row
      rw [sameT 0 1]
      exact changeInitial _ (v 5).castSucc
    rw [← flip]
    have twice (x : Bits (Fin (n+1))) (i : Fin (n+1)) : change (change x i) i = x := by
      funext j
      by_cases e : j = i <;> simp [change,e,add_assoc,CharTwo.add_self_eq_zero]
    rw [twice]
    exact s.mem 5 0
  · have flip : change (row v T 5 1) (v 5).succ = row v T 5 2 := by
      unfold row
      rw [sameT 1 2]
      exact changeInitial _ (v 5).succ
    rw [flip]
    exact s.mem 5 2

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # Compatible splits after changing one position -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Relations

variable {I : Type} {x y : Bits I} {u v : I}

private theorem eitherBit {a b : ZMod 2} (ne : a ≠ b) (c : ZMod 2) : c = a ∨ c = b :=
  (by decide : ∀ a b c : ZMod 2, a ≠ b → c = a ∨ c = b) a b c ne

private theorem flipBit {a b : ZMod 2} (ne : a ≠ b) : a + 1 = b :=
  (by decide : ∀ a b : ZMod 2, a ≠ b → a+1 = b) a b ne

private theorem four (ok : compatible x y) {a b c d : ZMod 2} (ab : a ≠ b) (cd : c ≠ d)
    (ac : ∃ i, x i = a ∧ y i = c) (ad : ∃ i, x i = a ∧ y i = d)
    (bc : ∃ i, x i = b ∧ y i = c) (bd : ∃ i, x i = b ∧ y i = d) : False := by
  apply ok
  intro s t
  rcases eitherBit ab s with rfl | rfl <;> rcases eitherBit cd t with rfl | rfl
  · exact ac
  · exact ad
  · exact bc
  · exact bd

private theorem isolated (hx : apart x u v) (hy : apart y u v)
    (ok : compatible x y) (flip : compatible (change x u) y)
    (i : I) (xi : x i = x u) (yi : y i = y v) : alone y u := by
  intro j yj
  by_contra ju
  have iu : i ≠ u := fun eq ↦ hy ((congrArg y eq.symm).trans yi)
  have vu : v ≠ u := fun eq ↦ hx (congrArg x eq.symm)
  rcases eitherBit hx (x j) with xj | xj
  · exact four flip hx hy ⟨j, by simpa [change,ju] using xj, yj⟩
      ⟨i, by simpa [change,iu] using xi, yi⟩ ⟨u, by simpa [change] using flipBit hx, rfl⟩
      ⟨v, by simp [change,vu], rfl⟩
  · exact four ok hx hy ⟨u,rfl,rfl⟩ ⟨i,xi,yi⟩ ⟨j,xj,yj⟩ ⟨v,rfl,rfl⟩

theorem separate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {I : Type} (x y : Bits I) (u v : I),
      apart x u v → apart y u v → compatible x y → compatible (change x u) y →
      compatible (change x v) y → alone y u ∨ alone y v ∨ same x y := by
  intro I x y u v hx hy ok flipU flipV
  by_cases au : alone y u
  · exact .inl au
  by_cases av : alone y v
  · exact .inr (.inl av)
  have sides (i : I) : (x i = x u ∧ y i = y u) ∨ (x i = x v ∧ y i = y v) := by
    rcases eitherBit hx (x i) with xi | xi <;> rcases eitherBit hy (y i) with yi | yi
    · exact .inl ⟨xi,yi⟩
    · exact (au (isolated hx hy ok flipU i xi yi)).elim
    · exact (av (isolated (u := v) (v := u) (Ne.symm hx) (Ne.symm hy) ok flipV i xi yi)).elim
    · exact .inr ⟨xi,yi⟩
  refine .inr (.inr ?_)
  intro i j
  unfold apart at hx hy
  rcases sides i with ⟨xi,yi⟩ | ⟨xi,yi⟩ <;> rcases sides j with ⟨xj,yj⟩ | ⟨xj,yj⟩ <;>
    simp [xi,yi,xj,yj,hx,hy,Ne.symm hx,Ne.symm hy]

theorem uniqueRemoval :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {I : Type} (x y : Bits I) (u v : I), same x y → thick x →
      (∃ w, x w ≠ x u) → x u = x v → compatible (change x u) (change y v) → u = v := by
  rintro I x y u v sameXY large ⟨w,hw⟩ uv ok
  by_contra ne
  obtain ⟨i,iu,iv,hi⟩ := large u v
  have wu : w ≠ u := fun eq ↦ hw (congrArg x eq)
  have wv : w ≠ v := fun eq ↦ hw ((congrArg x eq).trans uv.symm)
  have yw : y u ≠ y w := fun eq ↦ hw ((sameXY u w).mpr eq).symm
  have yv := (sameXY u v).mp uv
  apply four ok (Ne.symm hw) yw
  · exact ⟨i, by simp [change,iu,hi], by simp [change,iv,(sameXY i u).mp hi]⟩
  · exact ⟨v, by simp [change,Ne.symm ne,uv], by simp [change,← yv,flipBit yw]⟩
  · exact ⟨u, by simp [change,flipBit (Ne.symm hw)], by simp [change,ne]⟩
  · exact ⟨w, by simp [change,wu], by simp [change,wv]⟩

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # The adjacent pairs separated by one split have a common endpoint -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Relations

private theorem covers {I : Type} {y : Bits I} {u i j : I}
    (single : alone y u) (split : apart y i j) : u = i ∨ u = j := by
  have alt : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c := by decide
  exact (alt _ _ (y u) split).imp (fun e ↦ (single _ e).symm) (fun e ↦ (single _ e).symm)

theorem touchOf (sep : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {I : Type} (x y : Bits I) (u v : I),
      apart x u v → apart y u v → compatible x y → compatible (change x u) y →
      compatible (change x v) y → alone y u ∨ alone y v ∨ same x y)) (uniq : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {I : Type} (x y : Bits I) (u v : I), same x y → thick x →
      (∃ w, x w ≠ x u) → x u = x v → compatible (change x u) (change y v) → u = v)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {I : Type} (A : Set (Bits I)), family A → ∀ y ∈ A, ∀ u v i j,
      witnessed A u v → witnessed A i j → apart y u v → apart y i j →
      u = i ∨ u = j ∨ v = i ∨ v = j := by
  rintro I A fam y hy u v i j ⟨x,hx,uv,thickX,xu,xv⟩ ⟨z,hz,ij,_,zi,zj⟩ first second
  rcases sep x y u v uv first (fam _ hx _ hy) (fam _ xu _ hy) (fam _ xv _ hy) with su | sv | xy
  · exact (covers su second).imp_right Or.inl
  · exact Or.inr (Or.inr (covers sv second))
  rcases sep z y i j ij second (fam _ hz _ hy) (fam _ zi _ hy) (fam _ zj _ hy) with si | sj | zy
  · rcases covers si first with h | h
    · exact .inl h.symm
    · exact .inr (.inr (.inl h.symm))
  · rcases covers sj first with h | h
    · exact .inr (.inl h.symm)
    · exact .inr (.inr (.inr h.symm))
  have xz : same x z := fun a b ↦ (xy a b).trans (zy a b).symm
  have alt : ∀ a b c : ZMod 2, b ≠ c → a = b ∨ a = c := by decide
  have diff : x i ≠ x j := fun e ↦ ij ((xz i j).mp e)
  have other : ∃ w, x w ≠ x u := ⟨v,Ne.symm uv⟩
  rcases alt (x u) (x i) (x j) diff with eq | eq
  · exact .inl (uniq x z u i xz thickX other eq (fam _ xu _ zi))
  · exact .inr (.inl (uniq x z u j xz thickX other eq (fam _ xu _ zj)))

theorem twoOf (touch : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {I : Type} (A : Set (Bits I)), family A → ∀ y ∈ A, ∀ u v i j,
      witnessed A u v → witnessed A i j → apart y u v → apart y i j →
      u = i ∨ u = j ∨ v = i ∨ v = j)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))), family A → ∀ y ∈ A,
      {i : Fin n | witnessed A i.castSucc i.succ ∧ apart y i.castSucc i.succ}.ncard ≤ 2 := by
  intro n A fam y hy
  let B := {i : Fin n | witnessed A i.castSucc i.succ ∧ apart y i.castSucc i.succ}
  change B.ncard ≤ 2
  rcases B.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  obtain ⟨i,hi,first⟩ := Set.exists_min_image B Fin.val B.toFinite ne
  have sub : Fin.val '' B ⊆ {i.val,i.val+1} := by
    rintro _ ⟨j,hj,rfl⟩
    have eq := touch A fam y hy _ _ _ _ hi.1 hj.1 hi.2 hj.2
    have le := first j hj
    simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at eq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  rw [← Set.ncard_image_of_injective (s := B) Fin.val_injective]
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
  simp

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # Correcting the adjacent differences of every row at once -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

theorem jointOf (recov : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {J : Type} {n k : ℕ} (f : J → Bits (Fin (n+1))) (A : Set (Bits (Fin (n+1)))),
      containsAll f → corrections f k A → Prefixes A k)) (missing : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {n k : ℕ} (A : Set (Bits (Fin (n+1)))), family A → closed A → Prefixes A k →
      {i : Fin n | ¬ witnessed A i.castSucc i.succ}.ncard ≤ exceptions k)) (twice : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))), family A → ∀ y ∈ A,
      {i : Fin n | witnessed A i.castSucc i.succ ∧ apart y i.castSucc i.succ}.ncard ≤ 2)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {J : Type} [Fintype J] {n k : ℕ} (f : J → Bits (Fin (n+1))) (A : Set (Bits (Fin (n+1)))),
      containsAll f → family A → closed A → corrections f k A →
        ∃ B : Set (Fin n), B.ncard ≤ exceptions k ∧ cost (adjacent n ∘ f) Set.univ Bᶜ k := by
  intro J _ n k f A contains fam closedA corr
  let B := {i : Fin n | ¬ witnessed A i.castSucc i.succ}
  refine ⟨B, missing A fam closedA (recov f A contains corr), ?_⟩
  obtain ⟨V, rank, fits⟩ := corr
  refine ⟨V.map (adjacent n), (Submodule.finrank_map_le _ _).trans rank, ?_⟩
  intro j _
  obtain ⟨v, hv, good⟩ := fits j
  refine ⟨adjacent n v, Submodule.mem_map_of_mem hv, ?_⟩
  rw [Function.comp_apply, ← map_sub]
  refine le_trans (Set.ncard_le_ncard ?_) (twice A fam _ good)
  rintro i ⟨hit, outside⟩
  refine ⟨not_not.mp outside, ?_⟩
  change (f j - v) i.castSucc + (f j - v) i.succ ≠ 0 at hit
  intro eq
  exact hit (by rw [eq,CharTwo.add_self_eq_zero])

theorem withPrefixesOf (res : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : J → Bits I) (p : K → I) (k : ℕ),
      laminarCost f Set.univ k → ∃ A : Set (Bits K), family A ∧ closed A ∧
        corrections (fun j ↦ f j ∘ p) k A)) (joint : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {J : Type} [Fintype J] {n k : ℕ} (f : J → Bits (Fin (n+1))) (A : Set (Bits (Fin (n+1)))),
      containsAll f → family A → closed A → corrections f k A →
        ∃ B : Set (Fin n), B.ncard ≤ exceptions k ∧ cost (adjacent n ∘ f) Set.univ Bᶜ k)) (ext : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (B : Set I) (k : ℕ),
      cost f Set.univ Bᶜ k → editRows f Set.univ (k+B.ncard))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {I J : Type} [Fintype I] [Fintype J] {n k : ℕ}
      (f : J → Bits I) (p : Fin (n+1) → I), containsAll (fun j ↦ f j ∘ p) →
      laminarCost f Set.univ k →
      editRows (fun j ↦ adjacent n (f j ∘ p)) Set.univ (k + exceptions k) := by
  intro I J _ _ n k f p contains cost
  obtain ⟨A, fam, closedA, corr⟩ := res f p k cost
  obtain ⟨B, bound, limited⟩ := joint _ A contains fam closedA corr
  obtain ⟨V, rank, fits⟩ := ext _ B k limited
  exact ⟨V, rank.trans (Nat.add_le_add_left bound k), fits⟩

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # Repeating a normalized triple of corrections at separated gaps -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Finset Relations
open scoped Classical

private theorem spacedFiber {n : ℕ} {C : Type} [Fintype C]
    (B : Set (Fin n)) (f : Fin n → C) (big : Fintype.card C * 20 < B.ncard) :
    ∃ (v : Fin 11 → Fin n) (a : C), spaced v ∧ ∀ i, v i ∈ B ∧ f (v i) = a := by
  rw [Set.ncard_eq_toFinset_card',← card_univ] at big
  obtain ⟨a,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) big
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  let e := S.orderEmbOfFin num
  let even := fun i : Fin 11 ↦ (⟨2*i.val,by omega⟩ : Fin 21)
  refine ⟨fun i ↦ e (even i),a,?_,?_⟩
  · intro i j lt
    let t : Fin 21 := ⟨2*i.val+1,by omega⟩
    have left : (e (even i)).val < (e t).val := e.strictMono (Nat.lt_succ_self _)
    have right : (e t).val < (e (even j)).val := e.strictMono (by
      simp only [Fin.lt_def,t,even]
      omega)
    exact lt_of_le_of_lt (Nat.succ_le_of_lt left) right
  · intro i
    obtain ⟨mem,eq⟩ := mem_filter.mp (sub (S.orderEmbOfFin_mem num (even i)))
    exact ⟨Set.mem_toFinset.mp mem,eq⟩

theorem missingOf (middle : (
    open Matrix Module Binary Function Cap Saturation in
    open Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
      (T : Fin 3 → Bits (Fin (n+1))), family A → Sample A v T →
      witnessed A (v 5).castSucc (v 5).succ)) :
    open Matrix Module Binary Function Cap Saturation in
    open Block PairRepair Interpolation in
    ∀ {n k : ℕ} (A : Set (Bits (Fin (n+1)))), family A → closed A → Prefixes A k →
      {i : Fin n | ¬ witnessed A i.castSucc i.succ}.ncard ≤ exceptions k := by
  rintro n k A fam flip ⟨B,size,prefixes⟩
  choose y mem ok using prefixes
  let cut (i : Fin n) (d : Fin 3) : Fin (n+2) := ⟨i.val+d.val,by omega⟩
  let f (i : Fin n) (d : Fin 3) : B × ZMod 2 :=
    (⟨y (cut i d),mem (cut i d)⟩,y (cut i d) i.castSucc)
  have bound : Fintype.card (Fin 3 → B × ZMod 2) * 20 ≤ exceptions k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,mul_comm,exceptions]
    gcongr
  by_contra! many
  obtain ⟨v,a,space,hit⟩ := spacedFiber _ f (bound.trans_lt many)
  let T (d : Fin 3) : Bits (Fin (n+1)) := fun j ↦ (a d).1.val j + (a d).2
  have sample : Sample A v T := by
    refine ⟨space,?_,?_⟩
    · intro i d
      unfold T
      rw [← congrFun (hit i).2 d]
      exact (by decide : ∀ x : ZMod 2, x + x = 0) _
    · intro i d
      unfold row T
      rw [← congrFun (hit i).2 d]
      simpa only [cut,f,Pi.add_apply,add_assoc] using! flip _ (ok (cut (v i) d))
        (y (cut (v i) d) (v i).castSucc)
  exact (hit 5).1 (middle A v T fam sample)

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # Restricting laminar corrections and recovering the prefix templates -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Relations PairRepair
open scoped Classical

theorem restrictRows :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Interpolation in
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : J → Bits I) (p : K → I) (k : ℕ),
      laminarCost f Set.univ k → ∃ A : Set (Bits K), family A ∧ closed A ∧
        corrections (fun j ↦ f j ∘ p) k A := by
  rintro I J K _ _ _ f p k ⟨g, lam, rank⟩
  let A : Set (Bits K) := {x | ∃ j b, x = fun t ↦ g j (p t) + b}
  refine ⟨A, ?_, ?_, ?_⟩
  · rintro _ ⟨i, a, rfl⟩ _ ⟨j, b, rfl⟩ full
    have four (u v : ZMod 2) : ∃ t, g i t = u ∧ g j t = v := by
      obtain ⟨t, first, second⟩ := full (u+a) (v+b)
      exact ⟨p t, add_right_cancel first, add_right_cancel second⟩
    rcases lam i trivial j trivial with sub | sub | dis
    · obtain ⟨t, one, zero⟩ := four 1 0
      exact sub (show t ∈ Function.support (g i) by simp [Function.mem_support, one]) zero
    · obtain ⟨t, zero, one⟩ := four 0 1
      exact sub (show t ∈ Function.support (g j) by simp [Function.mem_support, one]) zero
    · obtain ⟨t, first, second⟩ := four 1 1
      exact Set.disjoint_left.mp dis
        (show t ∈ Function.support (g i) by simp [Function.mem_support, first])
        (by simp [Function.mem_support, second])
  · rintro _ ⟨i,a,rfl⟩ b
    exact ⟨i, a+b, funext fun _ ↦ add_assoc _ _ _⟩
  · let V := rows (f-g) Set.univ
    refine ⟨V.map (Replication.read (ZMod 2) p), (Submodule.finrank_map_le _ _).trans rank, ?_⟩
    intro j
    have mem : (f-g) j ∈ V := Submodule.subset_span ⟨j, trivial, rfl⟩
    refine ⟨(f-g) j ∘ p, ⟨_, mem, rfl⟩, j, 0, ?_⟩
    funext i
    simp

theorem recover :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Interpolation in
    ∀ {J : Type} {n k : ℕ} (f : J → Bits (Fin (n+1))) (A : Set (Bits (Fin (n+1)))),
      containsAll f → corrections f k A → Prefixes A k := by
  rintro J n k f A all ⟨V, rank, rows⟩
  have size : Fintype.card V ≤ 2^k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  refine ⟨V, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact size
  intro c
  obtain ⟨j, eq⟩ := all c
  obtain ⟨y, mem, hy⟩ := rows j
  exact ⟨-y, V.neg_mem mem, by rw [← eq, ← sub_eq_add_neg]; exact hy⟩

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # Correcting the exceptional columns at a cost of one per column -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Relations Block PairRepair Laminar.RestoreProof

theorem extra :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Interpolation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (B : Set I) (k : ℕ),
      cost f Set.univ Bᶜ k → editRows f Set.univ (k+B.ncard) := by
  rintro I J _ _ f B k ⟨V,rank,fit⟩
  refine ⟨V ⊔ center (⊤ : Space I) Bᶜ,rank_sum le_rfl rank (supported B),?_⟩
  intro j hj
  obtain ⟨x,hx,few⟩ := fit j hj
  let y := B.indicator (f j - x)
  have hy : y ∈ center (⊤ : Space I) Bᶜ :=
    mem_cut.mpr ⟨trivial,fun _ off ↦ Set.indicator_of_notMem off _⟩
  refine ⟨x + y,Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
  unfold wt
  unfold size at few
  refine (Set.ncard_le_ncard ?_).trans few
  intro i hi
  rw [← sub_sub] at hi
  by_cases h : i ∈ B
  · simp [y,h] at hi
  · exact ⟨by simpa [y,h] using hi,h⟩

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # A repeated template cannot depend on the chosen offset -/

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

theorem sameTemplate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
      (T : Fin 3 → Bits (Fin (n+1))), family A → Sample A v T → ∀ d e, T d = T e := by
  intro n A v T fam sample d e
  have before (a i : Fin 11) (u : Fin 3) (lt : a < i) :
      row v T i u (v a).castSucc = 1 := by
    have gap := sample.gap a i lt
    simp [row, sample.base, initial, show (v a).val < (v i).val + u.val by omega]
  have after (a i : Fin 11) (u : Fin 3) (lt : i < a) :
      row v T i u (v a).castSucc = 0 := by
    have gap := sample.gap i a lt
    simp [row, sample.base, initial, show ¬(v a).val < (v i).val + u.val by omega]
  funext z
  have agree (a i b j c : Fin 11) (ai : a < i) (ib : i < b) (bj : b < j) (jc : j < c)
      (bit : ZMod 2) (hi : ∀ u, row v T i u z = bit + T u z)
      (hj : ∀ u, row v T j u z = bit + T u z) : T d z = T e z := by
    have avoid (u w : Fin 3) : ¬(bit + T u z = 1 ∧ bit + T w z = 0) := by
      intro bad
      apply fam _ (sample.mem i u) _ (sample.mem j w)
      intro x y
      have binary : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl
      · exact ⟨_, after c i u (ib.trans (bj.trans jc)), after c j w jc⟩
      · exact ⟨_, after b i u ib, before b j w bj⟩
      · exact ⟨z, (hi u).trans bad.1, (hj w).trans bad.2⟩
      · exact ⟨_, before a i u ai, before a j w (ai.trans (ib.trans bj))⟩
    exact add_left_cancel ((by decide : ∀ x y : ZMod 2,
      ¬(x = 1 ∧ y = 0) → ¬(y = 1 ∧ x = 0) → x = y) _ _ (avoid d e) (avoid e d))
  by_cases left : z.val ≤ (v 5).val
  · have one (i : Fin 11) (lt : 5 < i) (u : Fin 3) : row v T i u z = 1 + T u z := by
      have gap := sample.gap _ _ lt
      simp [row, initial, show z.val < (v i).val + u.val by omega]
    exact agree 6 7 8 9 10 (by decide) (by decide) (by decide) (by decide) 1
      (one 7 (by decide)) (one 9 (by decide))
  · have zero (i : Fin 11) (lt : i < 5) (u : Fin 3) : row v T i u z = 0 + T u z := by
      have gap := sample.gap _ _ lt
      simp [row, initial, show ¬z.val < (v i).val + u.val by omega]
    exact agree 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) 0
      (zero 1 (by decide)) (zero 3 (by decide))

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

/-! # Correcting adjacent changes in the presence of all prefixes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem touch :
    open Relations Block PairRepair Interpolation in
    ∀ {I : Type} (A : Set (Bits I)), family A → ∀ y ∈ A, ∀ u v i j,
      witnessed A u v → witnessed A i j → apart y u v → apart y i j →
      u = i ∨ u = j ∨ v = i ∨ v = j := touchOf separate uniqueRemoval

theorem two :
    open Relations Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))), family A → ∀ y ∈ A,
      {i : Fin n | witnessed A i.castSucc i.succ ∧ apart y i.castSucc i.succ}.ncard ≤ 2 := twoOf touch

theorem central :
    open Relations Block PairRepair Interpolation in
    ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
      (T : Fin 3 → Bits (Fin (n+1))), family A → Sample A v T →
      witnessed A (v 5).castSucc (v 5).succ := centralOf sameTemplate

theorem missing :
    open Relations Block PairRepair Interpolation in
    ∀ {n k : ℕ} (A : Set (Bits (Fin (n+1)))), family A → closed A → Prefixes A k →
      {i : Fin n | ¬ witnessed A i.castSucc i.succ}.ncard ≤ exceptions k := missingOf central

theorem joint :
    open Relations Block PairRepair Interpolation in
    ∀ {J : Type} [Fintype J] {n k : ℕ} (f : J → Bits (Fin (n+1))) (A : Set (Bits (Fin (n+1)))),
      containsAll f → family A → closed A → corrections f k A →
        ∃ B : Set (Fin n), B.ncard ≤ exceptions k ∧ cost (adjacent n ∘ f) Set.univ Bᶜ k := jointOf recover missing two

theorem withPrefixes :
    open Relations Block PairRepair Interpolation in
    ∀ {I J : Type} [Fintype I] [Fintype J] {n k : ℕ}
      (f : J → Bits I) (p : Fin (n+1) → I), containsAll (fun j ↦ f j ∘ p) →
      laminarCost f Set.univ k →
      editRows (fun j ↦ adjacent n (f j ∘ p)) Set.univ (k + exceptions k) := withPrefixesOf restrictRows joint extra

end GroupOptimization.DeltaModularIP.Shared.PrefixTest

end
