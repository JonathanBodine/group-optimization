import GroupOptimization.DeltaModularIP.Shared.Clique.DoubledCycle
import GroupOptimization.DeltaModularIP.Shared.Grid.Pack

/-! # Stars in any graph realization of the grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

def left : Edge n → Vertex n := Sum.elim
  (fun e ↦ (e.1.castSucc,e.2)) (fun e ↦ (e.1,e.2.castSucc))

def right : Edge n → Vertex n := Sum.elim
  (fun e ↦ (e.1.succ,e.2)) (fun e ↦ (e.1,e.2.succ))

def hits (v : Vertex n) (e : Edge n) := left e = v ∨ right e = v

def near (i : Fin n) (v : Fin (n+1)) := v = i.castSucc ∨ v = i.succ

def deep (v : Vertex n) :=
  2 ≤ v.1.val ∧ v.1.val + 2 ≤ n ∧ 2 ≤ v.2.val ∧ v.2.val + 2 ≤ n

def color (a : Edge n → V) (u : Bits V) := {e | u (a e) = 1}

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # An actual grid on the original marked edges after contraction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

def join (a z : E → V) (e : E) (v w : V) :=
  (a e = v ∧ z e = w) ∨ (a e = w ∧ z e = v)

def Draws (a z : E → V) (m : ℕ) :=
  ∃ (l : Edge m → E) (t : Vertex m → V), Injective l ∧ Injective t ∧
    ∀ e, join a z (l e) (t (left e)) (t (right e))

def ThinGraph (a z : E → V) :=
  (∀ e, a e ≠ z e) ∧ ∀ v, {e | a e = v ∨ z e = v}.ncard ≤ 3

def Embedded (a z : E → V) (X : Space I) :=
  ∃ l : I → E, Injective l ∧ ThinGraph (a ∘ l) (z ∘ l) ∧
    X = LinearMap.range (Clique.cuts (a ∘ l) (z ∘ l))

def Flexible (X : Space I) (m : ℕ) :=
  ∃ l : I → Edge m, Injective l ∧ ThinGraph (left ∘ l) (right ∘ l) ∧
    X = copies (gradient m) l

def signatures (a z : E → V) (P : Set E) (v : V) :
    Bits {u : Bits V // ∀ e ∈ P, Clique.cuts a z u e = 0} := fun u ↦ u.val v

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # Subdivisions by unpinning one edge at a time -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

def Units (U : Space E) (P : Set E) (f : I → E) :=
  ∀ e ∈ P, ∃ x ∈ U, Set.EqOn x (Pi.single e 1) P ∧
    (x ∘ f = 0 ∨ ∃ i, x ∘ f = Pi.single i 1)

def Series [Fintype E] [Fintype I] (U : Space E) (X : Space I) :=
  ∃ (S : Set E) (r : S → I), Surjective r ∧ dual (project U S) = copies (dual X) r

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # A spanning grid with possible chords in the cographic case -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

def contains (a z : E → V) (t : Vertex m → V) :=
  ∃ l : Edge m → E, Injective l ∧ ∀ e, join a z (l e) (t (left e)) (t (right e))

def Spanning (U : Space E) (m : ℕ) :=
  ∃ (a z : E → Vertex m), U = LinearMap.range (Clique.cuts a z) ∧ contains a z (id : Vertex m → Vertex m)

def Chords [Fintype E] (U : Space E) (m : ℕ) :=
  ∃ S : Set E, Spanning (dual (project U S)) m

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # A common color outside a deep vertex star -/

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Grid

variable {n : ℕ} {S : Set (Edge n)}

/-- A coordinate different from the center borders a unit interval
which avoids the center, even at the two ends of the grid. -/
private theorem away {v x : Fin (n+1)} (lo : 2 ≤ v.val) (hi : v.val + 2 ≤ n)
    (ne : x ≠ v) : ∃ k : Fin n, near k x ∧ ¬ near k v := by
  by_cases h : x.val < v.val
  · refine ⟨⟨x.val - 1,by omega⟩,?_⟩
    simp only [near,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    omega
  refine ⟨⟨min x.val (n-1),by omega⟩,?_⟩
  simp only [near,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  omega

private theorem same {i j : Fin n} {e f : Edge n} (pure : ¬ Mixed S i j)
    (he : e ∈ sides i j) (hf : f ∈ sides i j) : e ∈ S ↔ f ∈ S :=
  ⟨fun h ↦ by_contra fun hn ↦ pure ⟨⟨e,he,h⟩,f,hf,hn⟩,
   fun h ↦ by_contra fun hn ↦ pure ⟨⟨f,hf,h⟩,e,he,hn⟩⟩

theorem noSplit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n : ℕ} (v : Vertex n) (S : Set (Edge n)), deep v →
      (∀ i j, Mixed S i j → near i v.1 ∧ near j v.2) →
      ∀ e e', ¬ hits v e → ¬ hits v e' → (e ∈ S ↔ e' ∈ S) := by
  intro n v S depth mixed
  obtain ⟨l₁,h₁,l₂,h₂⟩ := depth
  have row (i) (hi : i ∈ rows S) : near i v.1 := by
    obtain ⟨j,h⟩ := hi
    exact (mixed i j h).1
  have col (j) (hj : j ∈ cols S) : near j v.2 := by
    obtain ⟨i,h⟩ := hj
    exact (mixed i j h).2
  let a : Fin n := ⟨0,by omega⟩
  have ha : a ∉ rows S := by
    intro h
    have := row a h
    simp only [near,a,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at this
    omega
  have hb : a ∉ cols S := by
    intro h
    have := col a h
    simp only [near,a,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at this
    omega
  have horizontal (i : Fin n) (j : Fin (n+1)) (hi : i ∉ rows S) :
      Sum.inl (i,j) ∈ S ↔ Sum.inl (a,0) ∈ S :=
    (row_color hi j).trans ((common_color hi hb).trans (common_color ha hb).symm)
  have vertical (i : Fin (n+1)) (j : Fin n) (hj : j ∉ cols S) :
      Sum.inr (i,j) ∈ S ↔ Sum.inl (a,0) ∈ S :=
    (col_color hj i).trans (common_color ha hj).symm
  have constant (e : Edge n) (off : ¬ hits v e) : e ∈ S ↔ Sum.inl (a,0) ∈ S := by
    rcases e with ⟨i,j⟩|⟨i,j⟩
    · by_cases hi : i ∈ rows S
      · have ne : j ≠ v.2 := by
          intro eq
          apply off
          rcases row i hi with h|h
          · exact .inl (Prod.ext h.symm eq)
          exact .inr (Prod.ext h.symm eq)
        obtain ⟨k,hk,out⟩ := away l₂ h₂ ne
        have clean : k ∉ cols S := fun hit ↦ out (col k hit)
        have edge : Sum.inl (i,j) ∈ sides i k := by
          rcases hk with rfl|rfl <;> simp [sides]
        exact (same (fun h ↦ clean ⟨i,h⟩) edge (by simp [sides])).trans
          (vertical i.castSucc k clean)
      exact horizontal i j hi
    by_cases hj : j ∈ cols S
    · have ne : i ≠ v.1 := by
        intro eq
        apply off
        rcases col j hj with h|h
        · exact .inl (Prod.ext eq h.symm)
        exact .inr (Prod.ext eq h.symm)
      obtain ⟨k,hk,out⟩ := away l₁ h₁ ne
      have clean : k ∉ rows S := fun hit ↦ out (row k hit)
      have edge : Sum.inr (i,j) ∈ sides k j := by
        rcases hk with rfl|rfl <;> simp [sides]
      exact (same (fun h ↦ clean ⟨j,h⟩) edge (by simp [sides])).trans
        (horizontal k j.castSucc clean)
    exact vertical i j hj
  exact fun e f he hf ↦ (constant e he).trans (constant f hf).symm

end GroupOptimization.DeltaModularIP.Shared.Interior

/-! # Contracting a maximal set of edges without identifying terminals -/

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Binary Function Relations
open scoped Classical

private theorem zero_iff {E V : Type} (a z : E → V) (w : Bits V) (e : E) :
    Clique.cuts a z w e = 0 ↔ w (a e) = w (z e) :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 ↔ x = y) _ _

theorem maxPins :
    open Finset Matrix Module Cap Saturation in
    open Grid Replication in
    ∀ {E V J : Type} [Fintype E] (a z : E → V) (t : J → V), Injective t →
      ∃ P : Set E, (∀ u : Bits J, ∃ w : Bits V, w ∘ t = u ∧ ∀ e ∈ P, w (a e) = w (z e)) ∧
        ∀ w : Bits V, w ∘ t = 0 → (∀ e ∈ P, w (a e) = w (z e)) → Clique.cuts a z w = 0 := by
  intro E V J _ a z t inj
  let family : Set (Set E) := {P | ∀ u : Bits J, ∃ w : Bits V,
    w ∘ t = u ∧ ∀ e ∈ P, w (a e) = w (z e)}
  have empty : ∅ ∈ family := fun u ↦
    ⟨extend t u 0,funext (inj.extend_apply u 0),fun _ h ↦ h.elim⟩
  obtain ⟨P,hP,best⟩ := Set.exists_max_image family Set.ncard family.toFinite ⟨∅,empty⟩
  refine ⟨P,hP,?_⟩
  intro w vanish pin
  funext e
  apply (zero_iff a z w e).mpr
  by_contra ne
  have out : e ∉ P := fun h ↦ ne (pin e h)
  have more : insert e P ∈ family := by
    intro u
    obtain ⟨v,back,flat⟩ := hP u
    by_cases eq : v (a e) = v (z e)
    · exact ⟨v,back,by rintro i (rfl|hi); exact eq; exact flat i hi⟩
    refine ⟨v + w,?_,?_⟩
    · funext j
      exact (congrArg₂ (· + ·) (congrFun back j) (congrFun vanish j)).trans (add_zero _)
    rintro i (rfl|hi)
    · exact (by decide : ∀ b c d f : ZMod 2, b ≠ c → d ≠ f → b + d = c + f)
        _ _ _ _ eq ne
    exact congrArg₂ (· + ·) (flat i hi) (pin i hi)
  have h := best _ more
  rw [Set.ncard_insert_of_notMem out] at h
  omega

theorem rooted :
    open Finset Matrix Module Cap Saturation in
    open Grid Replication in
    ∀ {E V J : Type} [Fintype E] [Nonempty J] (a z : E → V) (t : J → V), Injective t →
      ∃ (P : Set E) (r : V → J), LeftInverse r t ∧ (∀ e ∈ P, r (a e) = r (z e)) ∧
        sectionSpace (LinearMap.range (Clique.cuts a z)) Pᶜ =
          LinearMap.range (Clique.cuts (r ∘ a ∘ Subtype.val) (r ∘ z ∘ Subtype.val)) := by
  intro E V J _ _ a z t inj
  obtain ⟨P,lift,kill⟩ := maxPins a z t inj
  let q := signatures a z P
  have mono : Injective (q ∘ t) := by
    intro i j same
    obtain ⟨u,back,flat⟩ := lift (Pi.single i 1)
    have eq : u (t i) = u (t j) := congrFun same
      ⟨u,fun e he ↦ (zero_iff a z u e).mpr (flat e he)⟩
    change (u ∘ t) i = (u ∘ t) j at eq
    by_contra ne
    rw [back,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm ne)] at eq
    exact one_ne_zero eq
  let r := invFun (q ∘ t) ∘ q
  have back : LeftInverse r t := leftInverse_invFun mono
  have pin (e) (he : e ∈ P) : r (a e) = r (z e) := by
    apply congrArg (invFun (q ∘ t))
    exact funext fun u ↦ (zero_iff a z u.val e).mp (u.property e he)
  refine ⟨P,r,back,pin,?_⟩
  ext x
  rw [mem_sectionSpace,compl_compl]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,zero,rfl⟩
    let w' := w ∘ t ∘ r
    have same : Clique.cuts a z w = Clique.cuts a z w' := by
      rw [← sub_eq_zero,← map_sub]
      apply kill
      · funext j
        simp [w',back j]
      intro e he
      have flat := (zero_iff a z w e).mp (congrFun zero ⟨e,he⟩)
      simp [w',pin e he,flat]
    exact ⟨w ∘ t,congrArg (restrictCoords (ZMod 2) Pᶜ) same.symm⟩
  rintro ⟨u,rfl⟩
  refine ⟨_,⟨u ∘ r,rfl⟩,?_,rfl⟩
  funext e
  exact (zero_iff _ _ _ _).mpr (congrArg u (pin e e.property))

end GroupOptimization.DeltaModularIP.Shared.Interior

/-! # Lifting a unit on the pinned edges of a graphic presentation

Keep the potential on just one quotient vertex. Its two possible shifts
have disjoint supports on the marked edges and share at most three
incident edges between them.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Binary Relations Function Clique
open scoped Classical

namespace UnitLift

variable {E I V J : Type}

def shift (q : V → J) (j : J) (u : Bits V) (b : ZMod 2) : Bits V :=
  fun v ↦ if q v = j then u v + b else 0

theorem sparse [Fintype I] (a z : I → V) (q : V → J)
    (thin : ThinGraph (q ∘ a) (q ∘ z)) (j : J) (u : Bits V) :
    ∃ b, (support (cuts a z (shift q j u b))).ncard ≤ 1 := by
  let S (b : ZMod 2) := support (cuts a z (shift q j u b))
  have hit (b) (i) (hi : i ∈ S b) : q (a i) = j ∨ q (z i) = j := by
    change shift q j u b (a i) + shift q j u b (z i) ≠ 0 at hi
    by_contra! off
    exact hi (by simp [shift,off.1,off.2])
  have dis : Disjoint (S 0) (S 1) := by
    refine Set.disjoint_left.mpr fun i h k ↦ ?_
    have active := hit _ _ h
    have ne : q (a i) ≠ q (z i) := thin.1 i
    have bit : ∀ x : ZMod 2, x ≠ 0 → x + 1 ≠ 0 → False := by decide
    change shift q j u 0 (a i) + shift q j u 0 (z i) ≠ 0 at h
    change shift q j u 1 (a i) + shift q j u 1 (z i) ≠ 0 at k
    rcases active with rfl|rfl
    · simp [shift,Ne.symm ne] at h k
      exact bit _ h k
    simp [shift,ne] at h k
    exact bit _ h k
  have sub : S 0 ∪ S 1 ⊆ {i | (q ∘ a) i = j ∨ (q ∘ z) i = j} :=
    Set.union_subset (fun _ ↦ hit 0 _) (fun _ ↦ hit 1 _)
  have bound := (Set.ncard_le_ncard sub).trans (thin.2 j)
  rw [Set.ncard_union_eq dis] at bound
  by_cases small : (S 0).ncard ≤ 1
  · exact ⟨0,small⟩
  exact ⟨1,show (S 1).ncard ≤ 1 by omega⟩

theorem unit {x : Bits I} [Fintype I] (small : (support x).ncard ≤ 1) :
    x = 0 ∨ ∃ i, x = Pi.single i 1 := by
  by_cases h : x = 0
  · exact .inl h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine .inr ⟨i,funext fun j ↦ ?_⟩
  by_cases eq : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hi
  rw [Pi.single_eq_of_ne eq]
  exact by_contra fun nz ↦ eq (Set.ncard_le_one_iff_subsingleton.mp small nz hi)

end UnitLift

theorem liftUnit :
    open Finset Matrix Module Cap Saturation in
    open Grid Replication in
    ∀ {E I V J : Type} [Fintype I] (a z : E → V) (P : Set E) (f : I → E) (q : V → J),
      (∀ e ∈ P, q (a e) = q (z e)) → ThinGraph (q ∘ a ∘ f) (q ∘ z ∘ f) →
      let U := LinearMap.range (Clique.cuts a z)
      project U P = ⊤ → Units U P f := by
  intro E I V J _ a z P f q pins thin U free e he
  let y : Bits E := Pi.single e 1
  have mem : restrictCoords (ZMod 2) P y ∈ project U P := by rw [free]; trivial
  obtain ⟨_,⟨u,rfl⟩,read⟩ := mem_project.mp mem
  obtain ⟨b,small⟩ := UnitLift.sparse (a ∘ f) (z ∘ f) q thin (q (a e)) u
  refine ⟨_,⟨UnitLift.shift q (q (a e)) u b,rfl⟩,?_,UnitLift.unit small⟩
  intro i hi
  have eq : u (a i) + u (z i) = y i := congrFun read ⟨i,hi⟩
  change UnitLift.shift q (q (a e)) u b (a i) + UnitLift.shift q (q (a e)) u b (z i) = y i
  by_cases same : q (a i) = q (a e)
  · unfold UnitLift.shift
    rw [ite_eq_left same,ite_eq_left ((pins i hi).symm.trans same),
      add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,eq]
  have diff : i ≠ e := fun h ↦ same (h ▸ rfl)
  simp [UnitLift.shift,← pins i hi,same,y,diff]

end GroupOptimization.DeltaModularIP.Shared.Interior

end
