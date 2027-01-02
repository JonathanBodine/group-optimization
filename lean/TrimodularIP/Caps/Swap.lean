import TrimodularIP.Caps.Tag

/-! # Persistence of singleton labels under exchange (§7.4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l a b e g : ι}


theorem Core.third (A : Core h S) (i j k : ι) : ∃ l ∈ S, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨l,hl,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j,k} : Finset ι).card < S.card by
      have := A.large
      have := card_insert_le i {j,k}
      have := card_insert_le j {k}
      simp only [card_singleton] at *
      omega)
  exact ⟨l,hl,by simpa using hn⟩

theorem Tag.noCross (t : Tag h S i a) (u : Tag h S j b) (A : Core h S)
    (hx : Excludes D F γ) (hc : Complete h) (hij : i ≠ j)
    (ha : a ∉ S) (hb : b ∉ S) (hk : k ∈ S) (hki : k ≠ i) (hkj : k ≠ j) :
    ¬ Hit h {b,a,k} := by
  intro he
  have hab : a ≠ b := by rintro rfl;exact hij (t.unique u A hc)
  let T := exchange S i a
  have B := t.exchangeCore A hx hc
  have hbt : b ∉ T := by simp [T,exchange,hb,hab.symm]
  have ha' (z) (hz : z ∈ S) : a ≠ z := fun e ↦ ha (e.symm ▸ hz)
  have mem (z) (hz : z ∈ S) (hne : z ≠ i) : z ∈ T :=
    mem_insert_of_mem (mem_erase.mpr ⟨hne,hz⟩)
  let av : T := ⟨a,mem_insert_self _ _⟩
  let kv : T := ⟨k,mem _ hk hki⟩
  have hv : av ≠ kv := mt (congrArg Subtype.val) (ha' _ hk)
  rcases B.shape hx hc u.inside hbt with ⟨z,hs⟩|⟨_,hf⟩
  · obtain ⟨l,hl,hli,hlj,hlk⟩ := A.third i j k
    let jv : T := ⟨j,mem _ u.core hij.symm⟩
    let lv : T := ⟨l,mem _ hl hli⟩
    have hjl : jv ≠ lv := mt (congrArg Subtype.val) hlj.symm
    have h₁ := (hs av kv hv).mp he
    have h₂ := (hs jv lv hjl).mp (u.hits A hc hl hlj)
    have hav : av ≠ jv := mt (congrArg Subtype.val) (ha' _ u.core)
    have hal : av ≠ lv := mt (congrArg Subtype.val) (ha' _ hl)
    have hkv : kv ≠ jv := mt (congrArg Subtype.val) hkj
    have hkl : kv ≠ lv := mt (congrArg Subtype.val) hlk.symm
    grind
  obtain ⟨r,fr,hr⟩ := hit_single h (t.hits A hc hk hki)
  have hu := hf av kv hv he r ⟨fr,hr a (by simp),hr k (by simp)⟩
  apply u.miss _ t.core _ hk hki.symm hij hkj
  have hs : ({b,i,k} : Finset ι) ⊆ insert b S :=
    insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem t.core)
      (singleton_subset_iff.mpr (mem_insert_of_mem hk)))
  exact ((A.addFree hx hc u.inside hb).mono hs).hit h hx
    (hs.trans (insert_subset u.inside A.ordinary.1.inside))
    ⟨r,fr,by simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨hu,hr _ (by simp),hr _ (by simp)⟩⟩

theorem Tag.exchangeDiff (t : Tag h S i a) (u : Tag h S j b) (A : Core h S)
    (hx : Excludes D F γ) (hc : Complete h) (hij : i ≠ j) : Tag h (exchange S i a) j b := by
  by_cases ha : a ∈ S
  · rw [t.eqOfMem A ha,exchange,insert_erase t.core];exact u
  have hj : j ∈ exchange S i a := mem_insert_of_mem (mem_erase.mpr ⟨hij.symm,u.core⟩)
  by_cases hb : b ∈ S
  · rw [u.eqOfMem A hb];exact (t.exchangeCore A hx hc).tagSelf hj
  refine ⟨hj,u.inside,?_⟩
  intro k hk₀ l hl₀ hkl hkj hlj
  rcases mem_insert.mp hk₀ with hka|hk
  · subst k
    obtain ⟨hli,hl⟩ := mem_erase.mp ((mem_insert.mp hl₀).resolve_left hkl.symm)
    exact t.noCross u A hx hc hij ha hb hl hli hlj
  obtain ⟨hki,hk'⟩ := mem_erase.mp hk
  rcases mem_insert.mp hl₀ with hla|hl
  · subst l
    rw [show ({b,k,a} : Finset ι) = {b,a,k} by ext; simp; tauto]
    exact t.noCross u A hx hc hij ha hb hk' hki hkj
  exact u.miss _ hk' _ (mem_erase.mp hl).2 hkl hkj hlj

theorem Tag.mixedHit (t : Tag h S i a) (t' : Tag h S i e) (u : Tag h S j b)
    (A : Core h S) (hx : Excludes D F γ) (hc : Complete h) (hij : i ≠ j) :
    Hit h {e,a,b} := by
  have B := t.exchangeCore A hx hc
  have U := t.exchangeDiff u A hx hc hij
  have haj : a ≠ j := by rintro rfl; exact hij (t.eqOfMem A u.core).symm
  have hba : b ≠ a := by rintro rfl; exact hij (t.unique u A hc)
  have V := U.exchangeDiff (t.exchangeSame t') B hx hc haj.symm
  exact V.hits (U.exchangeCore B hx hc) hc (mem_insert_self _ _) hba

end GroupOptimization.TrimodularIP.Caps
