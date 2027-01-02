import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayProduct
import GroupOptimization.DeltaModularIP.Shared.Shore.Ports

/-! # The partition around a vertex of the decomposition tree -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def region (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) (i : Fin n) : Set (Fin n) :=
  {j | ∃ e, S.incident u e ∧ i ∈ shore S home u e ∧ j ∈ shore S home u e} ∪ {i}

def district (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) : Family n :=
  fun i ↦ if ∀ j ∈ region S home u i, i ≤ j then univ.filter (· ∈ region S home u i) else ∅

end GroupOptimization.DeltaModularIP.Shared.Shore

end

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset GroupConstrainedIP Assembly Packing DisplayTree
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

private theorem on_shore (H : Hub S) {e : Fin k} (he : S.incident H.u e)
    {i : Fin n} (hi : i ∈ shore S home H.u e) :
    region S home H.u i = ↑(shore S home H.u e) := by
  have w := (mem_filter.mp hi).2
  have off : home i ≠ H.u := fun h ↦ H.no_center he (h ▸ w)
  ext j
  constructor
  · rintro (⟨f,hf,mem,hj⟩|rfl)
    · have fe := (H.unique off).unique ⟨hf,(mem_filter.mp mem).2⟩ ⟨he,w⟩
      subst f
      exact hj
    exact hi
  exact fun hj ↦ .inl ⟨e,he,hi,hj⟩

private theorem at_node (H : Hub S) (home : Fin n → Fin b) (i : Fin n) :
    (home i = H.u ∧ region S home H.u i = {i}) ∨
    ∃ e, S.incident H.u e ∧ region S home H.u i = ↑(shore S home H.u e) := by
  by_cases h : home i = H.u
  · refine .inl ⟨h,Set.Subset.antisymm ?_ Set.subset_union_right⟩
    rintro j (⟨e,he,hi,_⟩|hj)
    · exact (H.no_center he (h ▸ (mem_filter.mp hi).2)).elim
    exact hj
  obtain ⟨e,⟨he,w⟩,_⟩ := H.unique h
  exact .inr ⟨e,he,on_shore H he (mem_filter.mpr ⟨mem_univ _,w⟩)⟩

theorem districts :
    open Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open GroupSFM GroupSFM.Machine Stable in
    ∀ {n b k : ℕ} {S : SignedTree n b k} (home : Fin n → Fin b) (u : Fin b), S.Valid →
      Partition (district S home u) ∧ ∀ i, district S home u i = ∅ ∨
        (home i = u ∧ district S home u i = {i}) ∨
        ∃ j, S.incident u j ∧ district S home u i = shore S home u j := by
  intro n b k S home u valid
  obtain ⟨owner,own⟩ := exists_home valid
  let H : Hub S := ⟨u,owner,∅,∅,valid,own,by simp⟩
  let R := region S home u
  have self (i) : i ∈ R i := .inr rfl
  have eq {i j} (mem : j ∈ R i) : R j = R i := by
    rcases at_node H home i with ⟨_,h⟩|⟨e,he,h⟩
    · have ji : j = i := h.le mem
      rw [ji]
    exact (on_shore H he (h.le mem)).trans h.symm
  constructor
  · intro i
    let C := univ.filter (· ∈ R i)
    have live : C.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,self i⟩⟩
    let m := C.min' live
    have hm : m ∈ R i := (mem_filter.mp (C.min'_mem live)).2
    have least (j) (hj : j ∈ R i) : m ≤ j :=
      C.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    refine ⟨m,?_,?_⟩
    · change i ∈ if ∀ j ∈ R m, m ≤ j then univ.filter (· ∈ R m) else ∅
      rw [eq hm,ite_eq_left least]
      exact mem_filter.mpr ⟨mem_univ _,self i⟩
    intro j hj
    change i ∈ if ∀ x ∈ R j, j ≤ x then univ.filter (· ∈ R j) else ∅ at hj
    split at hj
    · rename_i first
      have same := eq (mem_filter.mp hj).2
      exact le_antisymm (first m (same.le hm)) (least j (same.ge (self j)))
    simp at hj
  intro i
  unfold district
  split
  · right
    rcases at_node H home i with ⟨c,h⟩|⟨e,he,h⟩
    · left
      refine ⟨c,?_⟩
      change region S home u i = {i} at h
      ext j
      simp [h]
    right
    refine ⟨e,he,?_⟩
    change region S home u i = ↑(shore S home u e) at h
    ext j
    simp [h]
  exact .inl rfl

end GroupOptimization.DeltaModularIP.Shared.Shore

/-! # Private components before choosing the orientation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def marked (W : Space n) (X : Finset (Fin n)) :=
  PortChart.tagged (segment W X true) (segment W X false)

def cleanNode (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) :=
  ∀ j, S.incident u j → marked W (shore S home u j)

end GroupOptimization.DeltaModularIP.Shared.Shore

end

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Binary PortChart DisplayTree Replication Saturation
open scoped Classical

open private section_eq from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

variable {E : Type} [Fintype E]

private theorem zero_iff (W : PortChart.Space (E ⊕ Fin 3)) (z : E → Bin) :
    z ∈ dual (copies W Sum.inl) ↔ Sum.elim z (0 : Triple) ∈ dual W := by
  have dot (w : E ⊕ Fin 3 → Bin) :
      w ⬝ᵥ Sum.elim z (0 : Triple) = read Bin Sum.inl w ⬝ᵥ z := by
    simp [dotProduct,Fintype.sum_sum_type]
  constructor
  · intro hz w hw
    exact (dot w).trans (mem_dual.mp hz _ ⟨w,hw,rfl⟩)
  rintro hz _ ⟨w,hw,rfl⟩
  exact (dot w).symm.trans (mem_dual.mp hz w hw)

omit [Fintype E] in
private theorem delta_fiber (W : PortChart.Space (E ⊕ Fin 3))
    (free : Sum.elim (0 : E → Bin) (1 : Triple) ∈ W) (z : E → Bin) :
    Sum.elim z (0 : Triple) ∈ W.map (Mark.deltaMap E) ↔ Sum.elim z (0 : Triple) ∈ W := by
  constructor
  · rintro ⟨w,hw,eq⟩
    let c := w (.inr 0)
    have constant (i : Fin 3) : w (.inr i) = c := by
      have a : c + w (.inr 1) = 0 := congrFun eq (.inr 0)
      have b : c + w (.inr 2) = 0 := congrFun eq (.inr 1)
      have force : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
      fin_cases i
      · rfl
      · exact force _ _ a
      exact force _ _ b
    have split : Sum.elim z (0 : Triple) =
        w - c • Sum.elim (0 : E → Bin) (1 : Triple) := by
      funext i
      cases i with
      | inl i =>
        have h : w (.inl i) = z i := congrFun eq (.inl i)
        simp [h]
      | inr i => simp [constant]
    rw [split]
    exact W.sub_mem hw (W.smul_mem _ free)
  intro hz
  refine ⟨_,hz,?_⟩
  funext i
  cases i with
  | inl i => rfl
  | inr i => fin_cases i <;> simp [Mark.deltaMap,Mark.differences]

theorem taggedDual :
    open Finset Matrix Module Function in
    open PortMinor PortMap in
    open PortChart (Bin) in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable in
    ∀ {E : Type} [Fintype E] (U V : PortChart.Space E),
      PortChart.tagged U V → PortChart.tagged (dual V) (dual U) := by
  rintro E _ U V ⟨W,h⟩
  have free : Sum.elim (0 : E → Bin) (1 : Triple) ∈ dual W := by
    apply mem_dual.mpr
    intro w hw
    have he : w (.inr 2) = w (.inr 0) + w (.inr 1) := h.sum w hw
    simp [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_succ,he]
    exact (by decide : ∀ a b : ZMod 2, a + (b + (a + b)) = 0) _ _
  have left : copies W Sum.inl = V := by
    ext z
    rw [h.all]
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w ∘ Sum.inr,?_⟩
      have eq : Sum.elim (read Bin Sum.inl w) (w ∘ Sum.inr) = w := by
        funext j
        cases j <;> rfl
      rwa [eq]
    rintro ⟨t,ht⟩
    exact ⟨_,ht,rfl⟩
  have right : copies (dual W) Sum.inl = dual U := by
    rw [← dual_dual (copies (dual W) Sum.inl)]
    apply congrArg dual
    ext z
    rw [zero_iff,dual_dual,h.fiber]
  refine ⟨(dual W).map (Mark.deltaMap E),Mark.starToTriangle _ h.reg.dual free,?_,?_,?_⟩
  · rintro _ ⟨w,_,rfl⟩
    exact (by decide : ∀ a b c : ZMod 2, b + c = a + b + (a + c))
      (w (.inr 0)) (w (.inr 1)) (w (.inr 2))
  · intro z
    rw [← right]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨Mark.differences (w ∘ Sum.inr),w,hw,rfl⟩
    rintro ⟨t,w,hw,eq⟩
    exact ⟨w,hw,funext fun i ↦ congrFun eq (.inl i)⟩
  intro z
  rw [← left,zero_iff,delta_fiber _ free]

theorem promisingDual :
    open Finset Matrix Module Function in
    open PortMinor PortMap in
    open PortChart (Bin) in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable in
    ∀ {n : ℕ} {S : Family n} (L : Rational n), Promising L S → Promising (dual L) S := by
  intro n S L good i
  obtain ⟨le,capU,capV,marks⟩ := good i
  have a := section_eq (dual L) (S i)
  rw [dual_dual] at a
  have b := congrArg dual (section_eq L (S i))
  rw [dual_dual] at b
  rw [← a,b]
  unfold block
  rw [Cap.rho_dual,Cap.rho_dual,modTwo_dual,modTwo_dual]
  exact ⟨dual_antitone le,capV,capU,taggedDual _ _ marks⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

/-! # Searching both orientations of the rational space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ}

def twoSided (L : Rational n) (S : Family n) (k : ℕ) :=
  covering L S k ∨ covering (dual L) S k

def polar (p : Bool) (L : Rational n) := if p then dual L else L

def nearby (h k : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ (p : Bool) (X : Rational n) (z : Value), distance (polar p L) X ≤ radius h k ∧
    supplied (exponent h k) n X z ∧ y = .pair (.bit p) z

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Applying a conversion independently to all leaves of a product -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def Process (P Q : Gain.Encoding) : Prop :=
  ∀ {Ω : Type} {src z : Ω → Value} {n : Ω → ℕ} {L : ∀ i, Rational (n i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ .idx (n i)) →
    BitData src z → (∀ i, P (n i) (L i) (z i)) → BitRun src (fun i ↦ Q (n i) (L i))

def comparisons (t h : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, products (nearby t (t+5)) h n R y ∧ codimSum L R ≤ loss t h

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Distance and minor spectra of a product of signed spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def signed (q : ℕ) : Gain.Encoding := fun n X y ↦
  ∃ (p : Bool) (z : Value), supplied q n (polar p X) z ∧ y = .pair (.bit p) z

def qBound (t : ℕ) := exponent t (t+5)
def shift (t h : ℕ) := 2^h * (2 * radius t (t+5))
def total (t h : ℕ) := loss t h + shift t h

def target (t h : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, products (signed (qBound t)) h n R y ∧ codimSum L R ≤ total t h

end GroupOptimization.DeltaModularIP.Shared.Shore

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Binary DisplayTree GroupSFM.Machine
open scoped Classical

private theorem shiftLeaf (t h n : ℕ) (L : Rational n) (y : Value)
    (hL : leaf (nearby t (t+5)) n L y) :
    ∃ R, products (signed (qBound t)) h n R y ∧ codimSum L R ≤ shift t h := by
  have includeLeaf (R : Rational n) (a : leaf (signed (qBound t)) n R y) :
      products (signed (qBound t)) h n R y := by
    cases h
    · exact a
    exact .inl a
  rcases hL with empty | ⟨v,⟨p,X,z,dist,supply,eq⟩,hy⟩
  · exact ⟨L,includeLeaf L (.inl empty),by simp⟩
  have rev : polar p (polar p X) = X := by cases p <;> simp [polar]
  have bound : distance L (polar p X) ≤ radius t (t+5) := by
    cases p
    · exact dist
    simpa [polar] using (show distance (dual (dual L)) (dual X) ≤ radius t (t+5) by
      rw [distance_dual]; exact dist)
  refine ⟨polar p X,includeLeaf _ (.inr ⟨v,⟨p,z,?_,eq⟩,hy⟩),
    (codimSum_le_twice_distance _ _).trans ((Nat.mul_le_mul_left 2 bound).trans ?_)⟩
  · rw [rev]
    exact supply
  exact Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^h)

theorem shiftBound :
    open Finset Matrix Module Function in
    open PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open GroupSFM GroupConstrainedIP in
    ∀ t h n L y, products (nearby t (t+5)) h n L y →
      ∃ R, products (signed (qBound t)) h n R y ∧ codimSum L R ≤ shift t h := by
  intro t h
  induction h with
  | zero => exact fun n L y ↦ shiftLeaf t 0 n L y
  | succ h ih =>
    intro n L y ok
    rcases ok with single | ⟨X,V,Y,l,r,rfl,hl,hr,rfl⟩
    · exact shiftLeaf t _ _ _ _ single
    obtain ⟨V',left,cl⟩ := ih _ V l hl
    obtain ⟨Y',right,cr⟩ := ih _ Y r hr
    refine ⟨assemble X V' Y',.inr ⟨X,V',Y',l,r,rfl,left,right,rfl⟩,?_⟩
    rw [assemble,assemble,codimSum_cutSum]
    refine (Nat.add_le_add
      ((codimSum_equiv (X.orderIsoOfFin rfl).toEquiv.symm V V').le.trans cl)
      ((codimSum_equiv (outside X).symm Y Y').le.trans cr)).trans ?_
    unfold shift
    rw [pow_succ,mul_two,add_mul]

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Blocks on at most one coordinate

Use a single generator of the binary projection. Mark it twice if it
lies outside the section, so that pinning the marks recovers the section.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Binary DisplayTree Module Saturation
open PortChart (Bin Triple tagged)
open private twoRows from GroupOptimization.DeltaModularIP.Shared.PortChart.PortNormalize
open scoped Classical

private theorem smallCap {n : ℕ} (hn : n ≤ 1) (L : Rational n) : Cap.rho L = 1 := by
  by_cases h : L = ⊥
  · rw [h, Cap.rho_bot]
  rw [← Submodule.finrank_eq_zero] at h
  have top : L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have bound := L.finrank_le
    rw [finrank_pi, Fintype.card_fin] at bound ⊢
    omega
  rw [top, Cap.rho_top]

private theorem smallTagged {E : Type} [Fintype E] {U V : PortChart.Space E}
    (sub : U ≤ V) (dim : finrank Bin V ≤ 1) : tagged U V := by
  have gen : ∃ x : E → Bin, Submodule.span Bin {x} = V := by
    by_cases h : V = ⊥
    · exact ⟨0, by simp [h]⟩
    obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨x, Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) ?_⟩
    rwa [finrank_span_singleton ne]
  obtain ⟨x, rfl⟩ := gen
  let t : Triple := if x ∈ U then 0 else ![1,0,1]
  let w := Sum.elim x t
  have zero (a : Bin) : a • t = 0 ↔ a • x ∈ U := by
    by_cases ha : a = 0
    · simp [ha]
    rw [U.smul_mem_iff ha]
    by_cases hx : x ∈ U
    · simp [t,hx]
    simp only [t,hx,↓reduceIte,iff_false]
    intro eq
    exact ha (by simpa using congrFun eq 0)
  have mem (z : E → Bin) (s : Triple) :
      Sum.elim z s ∈ Submodule.span Bin {w} ↔ ∃ a : Bin, a • x = z ∧ a • t = s := by
    rw [Submodule.mem_span_singleton]
    refine exists_congr fun a ↦ ⟨fun eq ↦ ⟨funext fun i ↦ congrFun eq (.inl i),
      funext fun j ↦ congrFun eq (.inr j)⟩, ?_⟩
    rintro ⟨rfl,rfl⟩
    funext i
    cases i <;> rfl
  refine ⟨Submodule.span Bin {w}, by simpa using twoRows w w, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    by_cases hx : x ∈ U <;> simp [PortChart.even,w,t,hx]
  · intro z
    simp only [mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,a,rfl,rfl⟩
    rintro ⟨_,a,ha,_⟩
    exact ⟨a,ha⟩
  intro z
  rw [mem]
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (sub hz)
    exact ⟨a,rfl,(zero a).mpr hz⟩
  rintro ⟨a,rfl,ha⟩
  exact (zero a).mp ha

theorem small :
    open Finset Matrix Function in
    open PortMinor PortMap Replication in
    open PortChart (Bin) in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable in
    ∀ {n : ℕ} (L : Rational n) (X : Finset (Fin n)), X.card ≤ 1 →
      block (segment L X true) (segment L X false) := by
  intro n L X size
  have sub : segment L X true ≤ segment L X false :=
    Submodule.map_mono (sectionSpace_le_project L (↑X))
  refine ⟨sub, smallCap size _, smallCap size _, smallTagged (modTwo_mono sub) ?_⟩
  exact (modTwo (segment L X false)).finrank_le.trans (by
    rw [finrank_pi, Fintype.card_fin]
    exact size)

end GroupOptimization.DeltaModularIP.Shared.Shore

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open DisplayTree GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable
open scoped Classical

private theorem cross {n b k : ℕ} (S : SignedTree n b k) (home : Fin n → Fin b)
    (u : Fin b) (j : Fin k) (x y : Fin n) :
    ((S.tree.parent j = u ∧ x ∈ branch S home j ∧ y ∈ branch S home j) ∨
     (S.tree.child j = u ∧ x ∉ branch S home j ∧ y ∉ branch S home j)) ↔
    S.incident u j ∧ x ∈ shore S home u j ∧ y ∈ shore S home u j := by
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · rw [shore_parent]
      exact ⟨.inl rfl,h⟩
    rw [shore_child]
    exact ⟨.inr rfl,Finset.mem_compl.mpr h.1,Finset.mem_compl.mpr h.2⟩
  rintro ⟨rfl|rfl,h⟩
  · rw [shore_parent] at h
    exact .inl ⟨rfl,h⟩
  rw [shore_child] at h
  exact .inr ⟨rfl,Finset.mem_compl.mp h.1,Finset.mem_compl.mp h.2⟩

private theorem regionCode {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}
    {u : ∀ i, Fin (b i)} {x y : ∀ i, Fin (n i)}
    (own : ∀ i, Owns (S i) (home i))
    (size : SP E (fun i ↦ .idx (n i))) (tree : SP E (fun i ↦ (S i).encode))
    (idx : SP E (fun i ↦ .idx (u i).val))
    (a : SP E (fun i ↦ .idx (x i).val)) (d : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (y i ∈ region (S i) (home i) (u i) (x i)))) := by
  refine ((tree.fst.snd.len.any (R := fun i j ↦ (S i).incident (u i) j ∧
    x i ∈ shore (S i) (home i) (u i) j ∧ y i ∈ shore (S i) (home i) (u i) j)
    ?_).disj (d.eqFin a)).iff fun _ ↦ Iff.rfl
  intro F l j
  have mask := branchCode (E := F) (S := fun i ↦ S i.1) (home := fun i ↦ home i.1)
    (j := fun i ↦ i.2) (fun i ↦ own i.1) (size.pull l) (tree.pull l) j
  have left := mask.mem (a.pull l)
  have right := mask.mem (d.pull l)
  have ends := (tree.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have pos := (ends.fst.eqFin (idx.pull l)).conj (left.conj right)
  have neg := (ends.snd.eqFin (idx.pull l)).conj (left.neg.conj right.neg)
  exact (pos.disj neg).iff fun i ↦ cross _ _ _ _ _ _

theorem districtCode :
    open Finset Matrix Module Function in
    open Binary PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    ∀ {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
      {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}
      {u : ∀ i, Fin (b i)}, (∀ i, Owns (S i) (home i)) →
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ (S i).encode) →
      SP E (fun i ↦ .idx (u i).val) →
      SP E (fun i ↦ masks (district (S i) (home i) (u i))) := by
  intro Ω E n b k S home u own size tree idx
  refine size.vec fun F l a ↦ ?_
  let R := fun i : Steps n ↦ region (S i.1) (home i.1) (u i.1) i.2
  have hits : SP F (fun i ↦ .mask (Finset.univ.filter (· ∈ R i))) := by
    refine (size.pull l).mask fun D t d ↦ ?_
    have read := regionCode (E := D) (S := fun i ↦ S i.1.1) (home := fun i ↦ home i.1.1)
      (u := fun i ↦ u i.1.1) (x := fun i ↦ i.1.2) (y := fun i ↦ i.2)
      (fun i ↦ own i.1.1) (size.pull (t.trans l)) (tree.pull (t.trans l))
      (idx.pull (t.trans l)) (a.pull t) d
    exact read.iff fun _ ↦ by simp [R]
  have first : SP F (fun i ↦ .bit (decide (∀ y ∈ R i, i.2 ≤ y))) := by
    refine (size.pull l).all (R := fun i y ↦ y ∈ R i → i.2 ≤ y) fun _ t d ↦ ?_
    exact (((hits.pull t).mem d).imp ((a.pull t).le d)).iff fun _ ↦ by simp
  refine (first.ite hits (size.pull l).empty).congr fun i ↦ ?_
  unfold district
  dsimp only [R]
  split <;> rfl

end GroupOptimization.DeltaModularIP.Shared.Shore
