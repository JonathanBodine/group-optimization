import GroupOptimization.DeltaModularIP.Shared.Mark.Bond
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairDrop

/-! # Composing linear systems along a shared boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

abbrev Inputs (E F M N : Type) := Bits (E ⊕ M) × Bits (F ⊕ (M ⊕ N))

def glue (E F M N : Type) : Inputs E F M N →ₗ[ZMod 2] Bits M :=
  (marks E M).comp (LinearMap.fst ..) -
    ((phys M N).comp (marks F (M ⊕ N))).comp (LinearMap.snd ..)

def readOut (E F M N : Type) : Inputs E F M N →ₗ[ZMod 2] Bits ((E ⊕ F) ⊕ N) :=
  LinearMap.pi (Sum.elim
    (Sum.elim (fun e ↦ (LinearMap.proj (.inl e)).comp (LinearMap.fst ..))
      (fun f ↦ (LinearMap.proj (.inl f)).comp (LinearMap.snd ..)))
    (fun n ↦ (LinearMap.proj (.inr (.inr n))).comp (LinearMap.snd ..)))

def series (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) :=
  (T.prod Q ⊓ LinearMap.ker (glue E F M N)).map (readOut E F M N)

def plug (U : Space M) (V : Space (M ⊕ N)) :=
  (V ⊓ U.comap (phys M N)).map (marks M N)

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Witnesses and edit costs for composition along a shared boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Binary Relations

theorem seriesSpec :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
      (a : Bits E) (b : Bits F) (z : Bits N),
      Sum.elim (Sum.elim a b) z ∈ series T Q ↔
        ∃ y, Sum.elim a y ∈ T ∧ Sum.elim b (Sum.elim y z) ∈ Q := by
  intro E F M N T Q a b z
  constructor
  · rintro ⟨⟨x, w⟩, ⟨⟨hx, hw⟩, zero⟩, eq⟩
    have joint : marks E M x = phys M N (marks F (M ⊕ N) w) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp zero)
    have left : x = Sum.elim a (marks E M x) := by
      funext i
      cases i with
      | inl e => exact congrFun eq (.inl (.inl e))
      | inr m => rfl
    have right : w = Sum.elim b (Sum.elim (marks E M x) z) := by
      funext i
      rcases i with f | m | n
      · exact congrFun eq (.inl (.inr f))
      · exact congrFun joint.symm m
      exact congrFun eq (.inr n)
    exact ⟨marks E M x, left ▸ hx, right ▸ hw⟩
  rintro ⟨y, hy, hw⟩
  refine ⟨(Sum.elim a y, Sum.elim b (Sum.elim y z)), ⟨⟨hy, hw⟩,
    LinearMap.mem_ker.mpr (sub_self y)⟩, ?_⟩
  funext i
  rcases i with (e | f) | n <;> rfl

theorem plugSpec :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {M N : Type} (U : Space M) (V : Space (M ⊕ N)) (z : Bits N),
      z ∈ plug U V ↔ ∃ y ∈ U, Sum.elim y z ∈ V := by
  intro M N U V z
  constructor
  · rintro ⟨w, ⟨hw, hy⟩, rfl⟩
    have eq : Sum.elim (phys M N w) (marks M N w) = w := by
      funext i
      cases i <;> rfl
    exact ⟨phys M N w, hy, eq.symm ▸ hw⟩
  rintro ⟨y, hy, hw⟩
  exact ⟨Sum.elim y z, ⟨hw, hy⟩, rfl⟩

theorem seriesDistance :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T T' : Relations.Rel E M) (Q Q' : Relations.Rel F (M ⊕ N)),
      distance (series T Q) (series T' Q') ≤ distance T T' + distance Q Q' := by
  intro E F M N _ _ _ _ T T' Q Q'
  have bound := distance_triangle (T.prod Q) (T'.prod Q) (T'.prod Q')
  rw [distance_prod_right, distance_prod_left] at bound
  unfold series
  exact (distance_map_le _ _ _).trans ((distance_inf_le _ _ _).trans bound)

end GroupOptimization.DeltaModularIP.Shared.Transport

/-! # Physical deletions and contractions preserve both repair bounds -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

def retain (p : F → E) (T : Relations.Rel E M) :=
  T.map (Replication.read (ZMod 2) (Sum.map p (id : M → M)))

def contract (p : F → E) (T : Relations.Rel E M) :=
  retain p (center T (Sum.inl '' (Set.range p)ᶜ))

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Physical minors of relations and their boundary repairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Binary Function Relations Block PairRepair Replication

variable {E F M N : Type}

private theorem dual_retain [Fintype E] [Fintype F] [Fintype M]
    (p : F → E) (T : Relations.Rel E M) (inj : Injective p) :
    dual (retain p T) = contract p (dual T) := by
  let q := Sum.map p (id : M → M)
  have one : Injective q := by
    rintro (i|i) (j|j) <;> simp [q,inj.eq_iff]
  have rest : (∅ ∪ Set.range q)ᶜ = Sum.inl '' (Set.range p)ᶜ := by
    ext i
    cases i <;> simp [q,Set.mem_range,Sum.exists]
  have eq := Mark.PanelDuality.dual_copies (V := T) (H := ∅) one (by simp)
  rw [cut_empty,rest] at eq
  exact eq

theorem minorDual :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E F M : Type} [Fintype E] [Fintype F] [Fintype M] (p : F → E) (T : Relations.Rel E M),
      Injective p → dual (retain p T) = contract p (dual T) ∧
        dual (contract p T) = retain p (dual T) := by
  intro E F M _ _ _ p T inj
  refine ⟨dual_retain p T inj,?_⟩
  have eq := dual_retain p (dual T) inj
  rw [dual_dual] at eq
  rw [← eq,dual_dual]

private theorem gaps_retain (p : F → E) (T : Relations.Rel E M)
    (d : Bits M →ₗ[ZMod 2] Bits N) :
    gaps (retain p T) d = retain p (gaps T d) := by
  unfold retain gaps
  rw [← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext x i
  cases i <;> rfl

private theorem gaps_cut (S : Set E) (T : Relations.Rel E M)
    (d : Bits M →ₗ[ZMod 2] Bits N) :
    gaps (center T (Sum.inl '' S)) d = center (gaps T d) (Sum.inl '' S) := by
  ext z
  rw [mem_cut]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    refine ⟨⟨x,mem,rfl⟩,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact pin _ ⟨i,hi,rfl⟩
  rintro ⟨⟨x,hx,rfl⟩,pin⟩
  refine ⟨x,mem_cut.mpr ⟨hx,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact pin _ ⟨i,hi,rfl⟩

theorem minorGap :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E F M N : Type} (p : F → E) (T : Relations.Rel E M)
      (d : Bits M →ₗ[ZMod 2] Bits N), gaps (retain p T) d = retain p (gaps T d) ∧
        gaps (contract p T) d = contract p (gaps T d) := by
  intro E F M N p T d
  refine ⟨gaps_retain p T d,?_⟩
  rw [contract,contract,gaps_retain,gaps_cut]

private theorem attain_retain (p : F → E) (T : Relations.Rel E M) (D : Set F) :
    attainable (retain p T) D = attainable T (p '' D) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨y,hy,rfl⟩,pin⟩ := mem_cut.mp hx
    refine ⟨y,mem_cut.mpr ⟨hy,?_⟩,rfl⟩
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact pin _ ⟨i,hi,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hy
  refine ⟨_,mem_cut.mpr ⟨⟨y,mem,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact pin _ ⟨_,⟨i,hi,rfl⟩,rfl⟩

private theorem repair_retain [Fintype E] [Fintype F] [Fintype M]
    (p : F → E) (T : Relations.Rel E M) (k : ℕ) (h : repair T k) :
    repair (retain p T) k := by
  obtain ⟨R,even,gen,cost⟩ := h
  refine ⟨retain p R,?_,?_,(distance_map_le T R _).trans cost⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact even x hx
  intro D
  rw [attain_retain]
  exact gen _

theorem minorRepair :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E F M : Type} [Fintype E] [Fintype F] [Fintype M]
      (p : F → E) (T : Relations.Rel E M) (k : ℕ),
      repair T k → repair (retain p T) k ∧ repair (contract p T) k := by
  intro E F M _ _ _ p T k h
  refine ⟨repair_retain p T k h,repair_retain p _ k ?_⟩
  obtain ⟨R,even,gen,cost⟩ := h
  refine ⟨center R (Sum.inl '' (Set.range p)ᶜ),fun x hx ↦ even x (mem_cut.mp hx).1,
    ?_,(distance_inf_le T R _).trans cost⟩
  intro D
  have h := gen ((Set.range p)ᶜ ∪ D)
  rw [attainable,Set.image_union,cut_union] at h
  exact h

theorem minorBounds :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (p : F → E) (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits N) (k : ℕ),
      Injective p →
      (repair (dual T) k → repair (dual (retain p T)) k ∧ repair (dual (contract p T)) k) ∧
      (repair (gaps T d) k → repair (gaps (retain p T) d) k ∧ repair (gaps (contract p T) d) k) := by
  intro E F M N _ _ _ _ p T d k inj
  rw [(minorDual p T inj).1,(minorDual p T inj).2,(minorGap p T d).1,(minorGap p T d).2]
  exact ⟨fun h ↦ (minorRepair p (dual T) k h).symm,minorRepair p (gaps T d) k⟩

end GroupOptimization.DeltaModularIP.Shared.Transport

/-! # Boundary differences and the two cap equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

def both (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N) :
    Bits (M ⊕ N) →ₗ[ZMod 2] Bits (M ⊕ N) :=
  LinearMap.pi (Sum.elim (fun i ↦ (LinearMap.proj i).comp (d.comp (phys M N)))
    (fun j ↦ (LinearMap.proj j).comp (e.comp (marks M N))))

def cap (F M N : Type) (a b : ZMod 2) : Bits (F ⊕ (M ⊕ N)) :=
  Sum.elim 0 (Sum.elim (fun _ ↦ a) (fun _ ↦ b))

def capped (Q : Relations.Rel F (M ⊕ N)) :=
  Q ⊔ Submodule.span (ZMod 2) {cap F M N 1 0, cap F M N 0 1}

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Dual incidence data for a finite spherical graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

open Clique WallGraph

/-- The zero gradients have one free bit per connected component,
including isolated vertices. -/
def componentCount (a b : E → I) := finrank (ZMod 2) (LinearMap.ker (cuts a b))

def star (a b : E → I) (i : I) := cuts a b (Pi.single i 1)

structure Sphere [Fintype E] [Fintype I] [Fintype J] (a b : E → I) (c d : E → J) : Prop where
  parity : ∀ i j, star a b i ⬝ᵥ star c d j = 0
  count : Fintype.card E + componentCount a b + componentCount c d ≤
    Fintype.card I + Fintype.card J

def starts (a : F → I) (p : M ⊕ N → I) := Sum.elim a p

def ends (b : F → I) (p : M ⊕ N → I) (s : M → M) (t : N → N) :=
  Sum.elim b (p ∘ Sum.map s t)

def faces (c : F → J) (q : M ⊕ N → J) : F ⊕ (M ⊕ N) → J ⊕ Bool :=
  Sum.inl ∘ Sum.elim c q

def caps (M N : Type) (d : F → J) : F ⊕ (M ⊕ N) → J ⊕ Bool :=
  Sum.elim (Sum.inl ∘ d) (Sum.elim (fun _ ↦ Sum.inr false) (fun _ ↦ Sum.inr true))

def Annulus [Fintype F] [Fintype I] {m n : ℕ} (a b : F → I)
    (p : Fin (m+1) ⊕ Fin (n+1) → I) :=
  ∃ (J : Type) (_ : Fintype J) (c d : F → J) (q : Fin (m+1) ⊕ Fin (n+1) → J),
    Sphere (starts a p) (ends b p (after m) (after n)) (faces c q) (caps _ _ d)

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Orthogonality of stars and the dimension count for dual graphs -/

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Matrix Module Binary Relations Clique WallGraph
open scoped Classical

variable {E I : Type}

private theorem expand_stars [Fintype I] (a b : E → I) (u : Bits I) :
    cuts a b u = ∑ i, u i • star a b i := by
  have eq : (∑ i, u i • (Pi.single i 1 : Bits I)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg (cuts a b) eq.symm).trans (by simp only [map_sum,map_smul,star])

private theorem graph_count [Fintype I] (a b : E → I) :
    finrank (ZMod 2) (graph a b) + componentCount a b = Fintype.card I := by
  rw [graph,componentCount,LinearMap.finrank_range_add_finrank_ker,finrank_pi]

theorem sphereDual :
    open Finset Function Cap Saturation in
    open Block PairRepair in
    ∀ {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
      (a b : E → I) (c d : E → J), Sphere a b c d ↔ graph a b = dual (graph c d) := by
  intro E I J _ _ _ a b c d
  have left := graph_count a b
  have right := graph_count c d
  have tot : finrank (ZMod 2) (graph c d) + finrank (ZMod 2) (dual (graph c d)) =
      Fintype.card E := finrank_add_finrank_dual (graph c d)
  have size : Fintype.card E + componentCount a b + componentCount c d ≤
      Fintype.card I + Fintype.card J ↔
      finrank (ZMod 2) (dual (graph c d)) ≤ finrank (ZMod 2) (graph a b) := by omega
  constructor
  · rintro ⟨parity,count⟩
    refine Submodule.eq_of_le_of_finrank_le ?_ (size.mp count)
    rintro _ ⟨u,rfl⟩
    apply mem_dual.mpr
    rintro _ ⟨v,rfl⟩
    rw [dotProduct_comm,expand_stars a b,expand_stars c d,sum_dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    simp [smul_dotProduct,dotProduct_sum,dotProduct_smul,parity]
  intro eq
  refine ⟨fun i j ↦ ?_,size.mpr (by rw [eq])⟩
  have hj : star c d j ∈ graph c d := ⟨_,rfl⟩
  have hi : star a b i ∈ graph a b := ⟨_,rfl⟩
  rw [eq] at hi
  rw [dotProduct_comm]
  exact mem_dual.mp hi _ hj

end GroupOptimization.DeltaModularIP.Shared.Transport

/-! # Boundary functionals and duality for plugging a relation -/

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Relations Binary
open scoped Classical

private theorem coordinate_dot {M : Type} [Fintype M]
    (g : Bits M →ₗ[ZMod 2] ZMod 2) (x : Bits M) :
    g x = x ⬝ᵥ (fun i ↦ g (Pi.single i 1)) := by
  have eq : ∑ i, x i • (Pi.single i 1 : Bits M) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [ne.symm]
    · simp
  calc
    g x = g (∑ i, x i • (Pi.single i 1 : Bits M)) := congrArg g eq.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,dotProduct]

/-- A functional killing the kernel on the specified subspace factors
through the observation map. Extend a linear lift from its image. -/
theorem descendDot :
    open Finset Matrix Module Function Cap Saturation in
    open Block PairRepair in
    ∀ {V M : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype M]
      (U : Submodule (ZMod 2) V) (d : V →ₗ[ZMod 2] Bits M) (f : V →ₗ[ZMod 2] ZMod 2),
      (∀ x ∈ U, d x = 0 → f x = 0) → ∃ y, ∀ x ∈ U, f x = d x ⬝ᵥ y := by
  intro V M _ _ _ U d f kill
  let r := d.comp U.subtype
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  let g := f.comp (U.subtype.comp q)
  refine ⟨fun i ↦ g (Pi.single i 1),?_⟩
  intro x hx
  let a : U := ⟨x,hx⟩
  have right : r (q (r a)) = r a := by
    have eq : q (r a) = p (r.rangeRestrict a) := DFunLike.congr_fun hq (r.rangeRestrict a)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict a))
  have zero := kill ((q (r a)).val - x) (U.sub_mem (q (r a)).property hx)
    (by rw [map_sub]; exact sub_eq_zero.mpr right)
  rw [map_sub] at zero
  exact (sub_eq_zero.mp zero).symm.trans (coordinate_dot g (d x))

private theorem dot_split {M N : Type} [Fintype M] [Fintype N]
    (v : Bits (M ⊕ N)) (y : Bits M) (z : Bits N) :
    v ⬝ᵥ Sum.elim y z = phys M N v ⬝ᵥ y + marks M N v ⬝ᵥ z := by
  rw [dotProduct,Fintype.sum_sum_type]
  rfl

/-- The internal dual boundary is the functional accounting for the
mismatch of the two inputs. Evaluate it on each factor separately. -/
theorem dualPlug_of_spec (spec : (
    open Finset Matrix Module Function Cap Saturation in
    open Block PairRepair in
    ∀ {M N : Type} (U : Space M) (V : Space (M ⊕ N)) (z : Bits N),
      z ∈ plug U V ↔ ∃ y ∈ U, Sum.elim y z ∈ V)) :
    open Finset Matrix Module Function Cap Saturation in
    open Block PairRepair in
    ∀ {M N : Type} [Fintype M] [Fintype N] (U : Space M) (V : Space (M ⊕ N)),
      dual (plug U V) = plug (dual U) (dual V) := by
  intro M N _ _ U V
  ext z
  rw [mem_dual,spec]
  constructor
  · intro ann
    let d : Bits M × Bits (M ⊕ N) →ₗ[ZMod 2] Bits M :=
      LinearMap.fst .. - (phys M N).comp (LinearMap.snd ..)
    let f : Bits M × Bits (M ⊕ N) →ₗ[ZMod 2] ZMod 2 :=
      (dotProductBilin (ZMod 2) (ZMod 2) z).comp ((marks M N).comp (LinearMap.snd ..))
    have kill : ∀ x ∈ U.prod V, d x = 0 → f x = 0 := by
      rintro ⟨u,v⟩ ⟨hu,hv⟩ eq
      have same : u = phys M N v := sub_eq_zero.mp eq
      change z ⬝ᵥ marks M N v = 0
      rw [dotProduct_comm]
      exact ann _ ⟨v,⟨hv,show phys M N v ∈ U from same ▸ hu⟩,rfl⟩
    obtain ⟨y,eval⟩ := descendDot (U.prod V) d f kill
    refine ⟨y,mem_dual.mpr ?_,mem_dual.mpr ?_⟩
    · intro u hu
      have eq := eval (u,0) ⟨hu,V.zero_mem⟩
      change z ⬝ᵥ marks M N 0 = (u - phys M N 0) ⬝ᵥ y at eq
      simpa using eq.symm
    intro v hv
    have eq := eval (0,v) ⟨U.zero_mem,hv⟩
    change z ⬝ᵥ marks M N v = (0 - phys M N v) ⬝ᵥ y at eq
    rw [dotProduct_comm,zero_sub,neg_dotProduct] at eq
    rw [dot_split,eq,add_neg_cancel]
  rintro ⟨y,hy,hv⟩ x hx
  obtain ⟨u,hu,hit⟩ := (spec U V x).mp hx
  have eq := mem_dual.mp hv _ hit
  rw [dot_split] at eq
  change u ⬝ᵥ y + x ⬝ᵥ z = 0 at eq
  rwa [mem_dual.mp hy _ hu,zero_add] at eq

end GroupOptimization.DeltaModularIP.Shared.Transport

/-! # Orthogonality for two systems with a shared boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Relations Binary

variable {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]

/-- The sum of the local tests differs from the exterior test by the
pairing of the mismatch with the shared boundary coefficients. -/
private theorem balance (x : Bits (E ⊕ M)) (y : Bits (F ⊕ (M ⊕ N)))
    (a : Bits E) (b : Bits F) (c : Bits N) (t : Bits M) :
    x ⬝ᵥ Sum.elim a t + y ⬝ᵥ Sum.elim b (Sum.elim t c) =
      readOut E F M N (x,y) ⬝ᵥ Sum.elim (Sum.elim a b) c + glue E F M N (x,y) ⬝ᵥ t := by
  have sub (u v : ZMod 2) : u - v = u + v := by revert u v; decide
  simp [dotProduct,Fintype.sum_sum_type,readOut,glue,marks,phys,Replication.read_apply,
    sub,add_mul,Finset.sum_add_distrib]
  abel

theorem dualSeries_of_spec (spec : (
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
      (a : Bits E) (b : Bits F) (z : Bits N),
      Sum.elim (Sum.elim a b) z ∈ series T Q ↔
        ∃ y, Sum.elim a y ∈ T ∧ Sum.elim b (Sum.elim y z) ∈ Q)) (desc : (
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {V M : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype M]
      (U : Submodule (ZMod 2) V) (d : V →ₗ[ZMod 2] Bits M) (f : V →ₗ[ZMod 2] ZMod 2),
      (∀ x ∈ U, d x = 0 → f x = 0) → ∃ y, ∀ x ∈ U, f x = d x ⬝ᵥ y)) :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)),
      dual (series T Q) = series (dual T) (dual Q) := by
  intro E F M N _ _ _ _ T Q
  ext z
  obtain ⟨a,b,c,rfl⟩ : ∃ (a : Bits E) (b : Bits F) (c : Bits N),
      z = Sum.elim (Sum.elim a b) c := by
    refine ⟨fun e ↦ z (.inl (.inl e)),fun f ↦ z (.inl (.inr f)),fun n ↦ z (.inr n),?_⟩
    funext i
    rcases i with (e|f)|n <;> rfl
  rw [spec]
  let w := Sum.elim (Sum.elim a b) c
  constructor
  · intro hw
    let φ := (dotProductBilin (ZMod 2) (ZMod 2) w).comp (readOut E F M N)
    have eval (v : Inputs E F M N) : φ v = readOut E F M N v ⬝ᵥ w := dotProduct_comm _ _
    have vanish (v) (hv : v ∈ T.prod Q) (zero : glue E F M N v = 0) : φ v = 0 := by
      rw [eval]
      exact mem_dual.mp hw _ ⟨v,⟨hv,LinearMap.mem_ker.mpr zero⟩,rfl⟩
    obtain ⟨t,rep⟩ := desc (T.prod Q) (glue E F M N) φ vanish
    have pair (x) (hx : x ∈ T) (y) (hy : y ∈ Q) :
        x ⬝ᵥ Sum.elim a t + y ⬝ᵥ Sum.elim b (Sum.elim t c) = 0 := by
      rw [balance,← rep (x,y) ⟨hx,hy⟩,eval]
      exact CharTwo.add_self_eq_zero _
    refine ⟨t,mem_dual.mpr ?_,mem_dual.mpr ?_⟩
    · intro x hx
      simpa only [zero_dotProduct,add_zero] using pair x hx 0 Q.zero_mem
    intro y hy
    simpa only [zero_dotProduct,zero_add] using pair 0 T.zero_mem y hy
  rintro ⟨t,ht,hq⟩
  apply mem_dual.mpr
  rintro _ ⟨⟨x,y⟩,⟨⟨hx,hy⟩,glued⟩,rfl⟩
  have eq := balance x y a b c t
  rw [mem_dual.mp ht x hx,mem_dual.mp hq y hy,LinearMap.mem_ker.mp glued,
    zero_dotProduct,add_zero,add_zero] at eq
  exact eq.symm

end GroupOptimization.DeltaModularIP.Shared.Transport

/-! # Gradients on the two sides of the annulus -/

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Relations PairRepair Clique WallGraph
open scoped Classical

variable {F M N J : Type}

/-- The potentials at the two cap vertices contribute independently of
the ordinary face potentials. -/
private theorem face_gradient (c d : F → J) (q : M ⊕ N → J) (v : Bits (J ⊕ Bool)) :
    cuts (faces c q) (caps M N d) v =
      edgeRead c d q Set.univ (v ∘ Sum.inl) +
        (v (.inr false) • cap F M N 1 0 + v (.inr true) • cap F M N 0 1) := by
  funext i
  rcases i with i|(i|i) <;> simp [cuts,faces,caps,edgeRead,cap]

theorem faceGraph :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {F M N J : Type} (c d : F → J) (q : M ⊕ N → J),
      graph (faces c q) (caps M N d) = capped (edgeSide c d q Set.univ) := by
  intro F M N J c d q
  let a := cap F M N 1 0
  let b := cap F M N 0 1
  let L := cuts (faces c q) (caps M N d)
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [face_gradient]
    refine Submodule.mem_sup.mpr ⟨_,⟨v ∘ Sum.inl,rfl⟩,_,?_,rfl⟩
    let S := Submodule.span (ZMod 2) {a,b}
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp [a])))
      (S.smul_mem _ (Submodule.subset_span (by simp [b])))
  apply sup_le
  · rintro _ ⟨u,rfl⟩
    refine ⟨Sum.elim u 0,?_⟩
    rw [face_gradient]
    simp
  apply Submodule.span_le.mpr
  have basis (v : Bits Bool) : L (Sum.elim 0 v) = v false • a + v true • b := by
    unfold L
    rw [face_gradient]
    change edgeRead c d q Set.univ 0 + (v false • a + v true • b) = _
    rw [map_zero,zero_add]
  rintro _ (rfl|h)
  · refine ⟨Sum.elim 0 (fun i ↦ if i then 0 else 1),?_⟩
    change L _ = a
    rw [basis]
    simp
  rw [Set.mem_singleton_iff] at h
  rw [h]
  refine ⟨Sum.elim 0 (fun i ↦ if i then 1 else 0),?_⟩
  change L _ = b
  rw [basis]
  simp

/-- Along a boundary edge the gradient is the difference of adjacent
terminal values, while the physical edge readings are unchanged. -/
theorem rimGraph :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {F M N I : Type} (a b : F → I) (p : M ⊕ N → I) (s : M → M) (t : N → N),
      graph (starts a p) (ends b p s t) =
        gaps (edgeSide a b p Set.univ) (both (cuts id s) (cuts id t)) := by
  intro F M N I a b p s t
  let B := boundaryMap F (both (cuts id s) (cuts id t))
  have eq (u : Bits I) :
      cuts (starts a p) (ends b p s t) u = B (edgeRead a b p Set.univ u) := by
    funext i
    rcases i with i|(i|i)
    · change u (a i) + u (b i) = edgeRead a b p Set.univ u (.inl i)
      simp [edgeRead]
    · rfl
    · rfl
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,(eq u).symm⟩
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨u,eq u⟩

end GroupOptimization.DeltaModularIP.Shared.Transport
