import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityGeometryLayout
import GroupOptimization.DeltaModularIP.Shared.WalkIndices
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ProximityForSignedFlowsWithTablesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace proximityForSignedFlowsWithTables_aux_moves

open Finset SignedGraph FlowTables Shared.Flow.Trail

variable {A G : Type} {n m k : ℕ}

private abbrev Pt (n : ℕ) := Fin n × ℤˣ

private abbrev Pair (n : ℕ) := Option (Pt n × Pt n)

private def atom (x : Pt n) := signedUnit x.1 x.2

private def vec : Pair n → Fin n → ℤ
  | none => 0
  | some (x,y) => atom x + atom y

private lemma atom_mate (x : Pt n) : atom (mate x) = -atom x := by
  ext
  simp [atom, mate, signedUnit, neg_ite]
  rfl

private lemma positive (x y : Pt n) (h : x ≠ y) :
    0 < (x.2 : ℤ) * (atom x - atom y) x.1 := by
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  by_cases eq : u = v <;> rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> norm_num [atom,signedUnit,eq] at h <;> norm_num [atom,signedUnit,eq]

private lemma direction (x y : Pt n) (h : 0 < (x.2 : ℤ) * atom y x.1) : y = x := by
  by_contra ne
  have gap := positive x y (Ne.symm ne)
  have unit : (x.2 : ℤ) * atom x x.1 = 1 := by
    simp [atom, signedUnit, Int.units_coe_mul_self]
  rw [Pi.sub_apply, mul_sub, unit] at gap
  omega

private def cover (f : A → Pair n) (w : Pt n) : GainMultidigraph (Pt n) (A × Bool) Unit :=
  let p (e : A × Bool) := (f e.1).getD (w,w)
  ⟨⟨fun e ↦ if e.2 then (p e).1 else (p e).2,
    fun e ↦ mate (if e.2 then (p e).2 else (p e).1)⟩, fun _ ↦ ()⟩

private lemma reading (f : A → Pair n) (w : Pt n) (e : A × Bool) (he : f e.1 ≠ none) :
    f e.1 = some ((cover f w).tail e, mate ((cover f w).head e)) ∨
    f e.1 = some (mate ((cover f w).head e), (cover f w).tail e) := by
  obtain ⟨i,b⟩ := e
  obtain ⟨⟨x,y⟩,h⟩ := Option.ne_none_iff_exists'.mp he
  change f i = some (x,y) at h
  cases b <;> simp [cover,h,mate]

private lemma route (f : A → Pair n) (w : Pt n) (S : Finset A) (x y : Pt n)
    (active : ∀ a ∈ S, f a ≠ none)
    (eq : (∑ i ∈ S, vec (f i)) = atom x - atom y) :
    ∃ L, Follows (cover f w) x L y ∧ (L.map Prod.fst).Nodup ∧ ∀ e ∈ L, e.1 ∈ S := by
  by_cases h : x = y
  · exact ⟨[],h,by simp,by simp⟩
  have pos : 0 < ∑ i ∈ S, (x.2 : ℤ) * vec (f i) x.1 := by
    rw [← mul_sum, ← Finset.sum_apply, eq]
    exact positive x y h
  obtain ⟨i,hi,hp⟩ : ∃ i ∈ S, 0 < (x.2 : ℤ) * vec (f i) x.1 := by
    by_contra! hn
    exact pos.not_ge (sum_nonpos hn)
  obtain ⟨e,a,b⟩ : ∃ e : A × Bool, e.1 ∈ S ∧ (cover f w).tail e = x := by
    obtain ⟨⟨u,v⟩,he⟩ := Option.ne_none_iff_exists'.mp (active i hi)
    rw [he, vec, Pi.add_apply, mul_add] at hp
    by_cases g : 0 < (x.2 : ℤ) * atom u x.1
    · exact ⟨(i,true),hi, by simpa [cover,he] using direction x u g⟩
    exact ⟨(i,false),hi, by simpa [cover,he] using direction x v (by omega)⟩
  subst x
  have ev : vec (f e.1) = atom ((cover f w).tail e) - atom ((cover f w).head e) := by
    rcases reading f w e (active _ a) with he|he <;>
      rw [he,vec,atom_mate] <;> abel
  have rest : ∑ i ∈ S.erase e.1, vec (f i) = atom ((cover f w).head e) - atom y := by
    rw [← add_sum_erase _ _ a,ev] at eq
    rw [eq_sub_of_add_eq' eq]
    abel
  obtain ⟨L,g,nd,sub⟩ := route f w _ _ y
    (fun j hj ↦ active j (mem_erase.mp hj).2) rest
  refine ⟨e::L,⟨rfl,g⟩,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
  · intro bad
    obtain ⟨j,hj,he⟩ := List.mem_map.mp bad
    exact (mem_erase.mp (sub j hj)).1 he
  intro j hj
  rcases List.mem_cons.mp hj with rfl|m
  · exact a
  exact (mem_erase.mp (sub j m)).2
termination_by S.card
decreasing_by exact card_erase_lt_of_mem a

private lemma piece (f : A → Pair n) (S : Finset A) (nonempty : S.Nonempty)
    (eq : (∑ i ∈ S, vec (f i)) = 0) :
    ∃ U ⊆ S, U.Nonempty ∧ Move f (↑U : Set A) := by
  by_cases active : ∀ a ∈ S, f a ≠ none
  case neg =>
    push Not at active
    obtain ⟨a,ha,h⟩ := active
    exact ⟨{a},singleton_subset_iff.mpr ha,singleton_nonempty _,Or.inl ⟨a,by simp,h⟩⟩
  obtain ⟨e,a⟩ := nonempty
  obtain ⟨⟨x,y⟩,h⟩ := Option.ne_none_iff_exists'.mp (active e a)
  let D := cover f x
  have rest : ∑ i ∈ S.erase e, vec (f i) = atom (mate y) - atom x := by
    rw [← add_sum_erase _ _ a] at eq
    rw [eq_neg_of_add_eq_zero_right eq,h,vec,atom_mate]
    abel
  obtain ⟨L,w,nd,sub⟩ := route f x _ _ _
    (fun j hj ↦ active j (mem_erase.mp hj).2) rest
  have W : Follows D x ((e,true)::L) x := by
    rw [Follows]
    simpa [D,cover,h] using w
  obtain ⟨C,hs⟩ := subcycle _ W (by simp)
  have hnd : (C.arcs.map Prod.fst).Nodup := by
    apply List.Nodup.sublist (hs.map Prod.fst)
    refine List.nodup_cons.mpr ⟨?_,nd⟩
    intro bad
    obtain ⟨i,hi,he⟩ := List.mem_map.mp bad
    exact (mem_erase.mp (sub i hi)).1 he
  let l := C.arcs.length
  have pos : 0 < l := List.length_pos_iff.mpr C.nonempty
  have inj {T : Type} (g : A × Bool → T) (hg : (C.arcs.map g).Nodup) :
      Function.Injective (fun i ↦ g (C.arcs.get i)) :=
    fun i j eq ↦ List.nodup_iff_injective_get.mp (List.Nodup.of_map _ hg)
      (List.inj_on_of_nodup_map hg (List.get_mem _ _) (List.get_mem _ _) eq)
  let u : Fin l ↪ A := ⟨_,inj Prod.fst hnd⟩
  let s : Fin l ↪ Pt n := ⟨_,inj D.tail C.nodupVerts⟩
  have hu (i) : u i ∈ S := by
    change (C.arcs.get i).1 ∈ S
    have hi := hs.subset (List.get_mem C.arcs i)
    generalize C.arcs.get i = b at hi ⊢
    rcases List.mem_cons.mp hi with rfl|z
    · exact a
    exact (mem_erase.mp (sub b z)).2
  refine ⟨univ.map u, ?_, ⟨u ⟨0,pos⟩,mem_map_of_mem _ (mem_univ _)⟩,
    Or.inr ⟨l,pos,u,s,by ext; simp,?_⟩⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := mem_map.mp hb
    exact hu i
  intro i
  have nxt : D.head (C.arcs.get i) = s (next i) := by
    have spec := WalkIndices.endpoints C.follows
    by_cases lt : i.val + 1 < C.arcs.length
    · exact (spec i).2.1 _ (Nat.mod_eq_of_lt lt).symm
    have ee : i.val + 1 = C.arcs.length := by omega
    exact ((spec i).2.2 ee).trans (C.closed.trans
      ((spec (next i)).1 (by simp [next,ee])).symm)
  dsimp only
  rw [← nxt]
  exact reading f x (C.arcs.get i) (active _ (hu i))

private lemma balanced (f : A → Pair n) (U : Finset A) (hu : Move f (↑U : Set A)) :
    ∑ i ∈ U, vec (f i) = 0 := by
  rcases hu with ⟨a,ha,h⟩ | ⟨l,_,e,s,he,h⟩
  · have eq : U = {a} := by ext; change _ ∈ (↑U : Set A) ↔ _; rw [ha]; simp
    rw [eq,sum_singleton,h,vec]
  have eq : U = univ.map e := by
    ext i
    change i ∈ (↑U : Set A) ↔ _
    rw [← he]
    simp
  rw [eq,sum_map]
  have term (i) : vec (f (e i)) = atom (s i) - atom (s (next i)) := by
    rcases h i with eq|eq <;> rw [eq,vec,atom_mate] <;> abel
  let π := Equiv.ofBijective (@next l) (next_inj.bijective_of_finite)
  simp only [term,sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp π (fun i ↦ atom (s i))).symm

variable [AddCommGroup G]

private lemma partition (f : A → Pair n) (γ : A → G) (S : Finset A)
    (thin : Thin (vec ∘ f) γ S) (eq : ∑ i ∈ S, vec (f i) = 0) :
    ∃ (l : ℕ) (move : A → ℕ), l < (marks (vec ∘ f) γ S).card ∧
      (∀ i ∈ S, move i < l) ∧ ∀ j < l, Move f {i | i ∈ S ∧ move i = j} := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨0,fun _ ↦ 0, marks_pos .., by simp, by simp⟩
    obtain ⟨U,sub,hu,hm⟩ := piece f S h eq
    have lt : S \ U ⊂ S := sdiff_ssubset sub hu
    obtain ⟨l,m,bound,b,c⟩ := ih _ lt (thin.hereditary lt.1)
      (by rw [sum_sdiff_eq_sub sub,eq,balanced _ _ hm,sub_self])
    refine ⟨l+1, fun a ↦ if a ∈ U then l else m a, (Nat.succ_le_of_lt bound).trans_lt (thin.strict eq lt), ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · exact Nat.lt_succ_self _
      · rename_i no
        exact (b i (mem_sdiff.mpr ⟨hi,no⟩)).trans (Nat.lt_succ_self _)
    · intro j hj
      by_cases h : j = l
      · subst j
        convert hm using 1
        ext i
        simp only [Set.mem_ofPred_eq,mem_coe]
        by_cases hi : i ∈ U
        · simp [hi,sub hi]
        · simp only [hi, ↓reduceIte]
          exact iff_false_intro (fun ⟨hi',e⟩ ↦ (b _ (mem_sdiff.mpr ⟨hi',hi⟩)).ne e)
      · convert c j (by omega) using 1
        ext i
        by_cases hi : i ∈ U <;> simp [hi,Ne.symm h]

private lemma decompose [Fintype A] [Fintype G] (f : A → Pair n) (γ : A → G)
    (thin : Thin (vec ∘ f) γ univ) (eq : ∑ i, vec (f i) = 0) :
    ∃ (l : ℕ) (move : A → Fin l), l ≤ Fintype.card G - 1 ∧
      ∀ j, Move f {i | move i = j} := by
  obtain ⟨l,m,b,c,d⟩ := partition f γ _ thin eq
  have le := b.trans_le (card_le_univ _)
  refine ⟨l,fun i ↦ ⟨m i, c i (mem_univ _)⟩, by omega,fun j ↦ ?_⟩
  convert d _ j.isLt using 1
  ext
  simp [Fin.ext_iff]

private def touches (x : Pt n) (z : Pair n) :=
  ∃ y, z = some (x,y) ∨ z = some (y,x)

private def ordinary (f : A → Pair n) := ∀ i x y, f i = some (x,y) → x.2 = -y.2

private lemma sign_fixed {l : ℕ} (hl : 0 < l) (s : Fin l ↪ Pt n)
    (step : ∀ i, (s i).2 = (s (next i)).2) (i : Fin l) : (s i).2 = (s ⟨0,hl⟩).2 := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi : i < l := by omega
    have eq : next (⟨i,hi⟩ : Fin l) = ⟨i+1,h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    exact (congrArg (fun j ↦ (s j).2) eq).symm.trans ((step _).symm.trans (ih hi))

private lemma piece_bound {X : Type} {F : Set A} {b : ℕ} {f : A → Pair n}
    (hm : Move f F) (hb : 2 ≤ b ∨ 1 ≤ b ∧ ordinary f)
    (g : X → A) (hg : Function.Injective g) (U : Finset X) (sub : ∀ i ∈ U, g i ∈ F)
    (x : Pt n) (touch : ∀ i, touches x (f (g i))) : U.card ≤ b := by
  rcases hm with ⟨a,rfl,ha⟩ | ⟨l,hl,e,s,rfl,h⟩
  · have he : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨y,hy⟩ := touch i
      rw [show g i = a from sub i hi,ha] at hy
      simp at hy
    simp [he]
  choose j hj using fun i : U ↦ (show ∃ j, e j = g i.val from sub _ i.property)
  have inj : Function.Injective j := fun i k he ↦
    Subtype.ext (hg ((hj i).symm.trans ((congrArg e he).trans (hj k))))
  have side (i : U) : s (j i) = x ∨ mate (s (next (j i))) = x := by
    obtain ⟨y,hy⟩ := touch i.val
    rw [← hj] at hy
    have hh := h (j i)
    dsimp at hh
    grind
  let R := univ.filter fun i : U ↦ s (j i) = x
  let T := univ.filter fun i : U ↦ mate (s (next (j i))) = x
  have key : U.card ≤ R.card + T.card := by
    have cover : univ ⊆ R ∪ T := fun i _ ↦ by simpa [R,T] using side i
    simpa using (card_le_card cover).trans (card_union_le R T)
  have rh : R.card ≤ 1 := card_le_one.mpr fun i hi k hk ↦
    inj (s.injective ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))
  have mi : Function.Injective (@SignedGraph.mate (Fin n)) :=
    Function.LeftInverse.injective (g := mate) (by intro u; simp [mate])
  have th : T.card ≤ 1 := card_le_one.mpr fun i hi k hk ↦
    inj (next_inj (s.injective (mi ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))))
  rcases hb with hb|⟨hb,ho⟩
  · omega
  have fixed := sign_fixed hl s (by
    intro i
    rcases h i with h|h
    · simpa [mate] using ho _ _ _ h
    · have hh := ho _ _ _ h
      simpa [mate] using hh.symm)
  by_contra! bad
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < T.card by omega)
  have eq := congrArg Prod.snd ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
  change (s (j i)).2 = -(s (next (j k))).2 at eq
  rw [fixed, fixed (next (j k))] at eq
  rcases Int.units_eq_one_or (s ⟨0,hl⟩).2 with he|he <;> simp [he] at eq

private lemma count {X : Type} [Fintype X] {l b : ℕ} {f : A → Pair n}
    (move : A → Fin l) (hm : ∀ j, Move f {i | move i = j}) (hb : 2 ≤ b ∨ 1 ≤ b ∧ ordinary f)
    (g : X → A) (hg : Function.Injective g) (x : Pt n) (touch : ∀ i, touches x (f (g i))) :
    Fintype.card X ≤ b*l := by
  by_contra! bad
  obtain ⟨j,_,h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ univ) ↦ mem_univ (move (g i))) (n := b) (by simpa [mul_comm] using bad)
  exact h.not_ge (piece_bound (hm j) hb g hg _ (fun i hi ↦ (mem_filter.mp hi).2) x touch)

open Graphic

private def σ (t : ℤ) : ℤˣ := if t > 0 then 1 else -1

private lemma scale (t : ℤ) : (t.natAbs : ℤ) * (σ t : ℤ) = t := by
  unfold σ
  split <;> simp [abs_eq_max_neg] <;> omega

private def send (p : Fin 3 → Fin n) (ε : Fin 3 → ℤˣ) (z : Triple) :=
  ∑ j, z j • signedUnit (p j) (ε j)

private lemma place_pair (p : Fin 3 → Fin n) (ε : Fin 3 → ℤˣ) (z : Triple)
    (h : z ∈ UnitTransferOrZero) :
    ∃ u : Pair n, vec u = send p ε z ∧
      (if z = 0 then u = none else ∃ a b, z = unitNet a b ∧ z a = 1 ∧ z b = -1 ∧
        u = some ((p a, ε a), (p b, -ε b))) := by
  by_cases hz : z = 0
  · exact ⟨none,by simp [vec,send,hz],by simp [hz]⟩
  obtain ⟨a,b,rfl⟩ := GroupConstrainedIP.FlowCycles.unitNet_presentation h
  have ne : a ≠ b := by
    rintro rfl
    exact hz (by ext; simp [unitNet])
  refine ⟨some ((p a, ε a),(p b,-ε b)),?_,?_⟩
  · change atom (p a, ε a) + atom (mate (p b, ε b)) = _
    rw [atom_mate]
    simp only [send,unitNet,sub_smul,sum_sub_distrib,ite_smul,one_smul,zero_smul]
    simp [atom,sub_eq_add_neg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
    exact ⟨a,b,rfl,by simp [unitNet,Ne.symm ne],by simp [unitNet,ne],rfl⟩

variable {P : FlowTables G n m k} {Y : P.Choice} {D : ∀ i, P.Steps Y i}

private structure Stock (D : ∀ i, P.Steps Y i) where
  δ : Fin m → ℤ
  J : ∀ i, Finset (Fin (D i).count)

namespace Stock

variable (R : Stock D)

private abbrev Token := (Σ e, Fin (R.δ e).natAbs) ⊕ (Σ i, ↥(R.J i))

private def wt {B : Type} [AddCommGroup B] (x : Fin m → B) (y : ∀ i, Fin (D i).count → B) :
    R.Token → B
  | .inl ⟨e,_⟩ => (σ (R.δ e) : ℤ) • x e
  | .inr ⟨i,j⟩ => y i j.val

private def tally {B : Type} [AddCommGroup B] (x : Fin m → B) (y : ∀ i, Fin (D i).count → B) :=
  IP.evaluate x R.δ + ∑ i, ∑ j ∈ R.J i, y i j

private def stock (S : Finset R.Token) (e : Fin m) :=
  univ.filter fun j : Fin (R.δ e).natAbs ↦ Sum.inl ⟨e,j⟩ ∈ S

private def take (S : Finset R.Token) : Stock D where
  δ e := ((R.stock S e).card : ℤ) * (σ (R.δ e) : ℤ)
  J i := (univ.filter fun j : ↥(R.J i) ↦ Sum.inr ⟨i,j⟩ ∈ S).map (Function.Embedding.subtype _)

private lemma all : R.take univ = R := by
  have eq : (R.take univ).J = R.J := by
    ext i j
    simp [take]
  have hδ : (R.take univ).δ = R.δ := by
    ext e
    simpa [take,stock] using scale (R.δ e)
  exact congrArg₂ (Stock.mk (D := D)) hδ eq

private lemma sum_wt {B : Type} [AddCommGroup B] (x : Fin m → B)
    (y : ∀ i, Fin (D i).count → B) (S : Finset R.Token) :
    ∑ a ∈ S, R.wt x y a = (R.take S).tally x y := by
  have he : S = univ.filter (fun a ↦ a ∈ S) := by ext; simp
  conv => lhs; rw [he, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  unfold tally IP.evaluate
  congr 1
  · refine sum_congr rfl fun e _ ↦ ?_
    simp only [wt,take,stock,mul_smul,natCast_zsmul,← sum_filter,sum_const]
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [take,sum_map,sum_filter,wt,Function.Embedding.subtype_apply]

private lemma total_wt {B : Type} [AddCommGroup B] (x : Fin m → B)
    (y : ∀ i, Fin (D i).count → B) : ∑ a, R.wt x y a = R.tally x y := by
  rw [R.sum_wt,R.all]

private lemma size (S : Finset R.Token) : Fintype.card (R.take S).Token = S.card := by
  have abs (e) : ((R.take S).δ e).natAbs = (R.stock S e).card := by
    simp [take, Int.natAbs_mul,σ]
  have he : S.card = ∑ a : R.Token, if a ∈ S then 1 else 0 := by simp
  rw [he,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [Token,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,abs,Fintype.card_coe]
  congr 1
  · simp [stock]
  · simp [take]

private def native (e : Fin m) :=
  ((P.H.left e, σ (R.δ e) * P.H.ε e), (P.H.right e, σ (R.δ e) * P.H.ε' e))

private def column (e : Fin m) := fun v ↦ P.H.incidence v e

private def placed (i : Fin k) (j : Fin (D i).count) :=
  send (P.place i) (P.sign i) ((D i).z j)

private def net := R.wt (column (P := P)) (placed (D := D))

private def label := R.wt P.γ (fun i ↦ (D i).ι)

private def price := R.wt P.c (fun i ↦ (D i).price)

private def ends (f : R.Token → Pair n) : Prop :=
  (∀ e j, f (.inl ⟨e,j⟩) = some (R.native e)) ∧
  (∀ i (j : ↥(R.J i)), let z := (D i).z j.val
    if z = 0 then f (.inr ⟨i,j⟩) = none else ∃ a b, z = unitNet a b ∧ z a = 1 ∧ z b = -1 ∧
      f (.inr ⟨i,j⟩) = some ((P.place i a, P.sign i a), (P.place i b, -P.sign i b)))

private lemma present : ∃ f, R.ends f ∧ vec ∘ f = R.net := by
  choose u eq spec using fun i j ↦ place_pair (P.place i) (P.sign i) ((D i).z j)
    ((D i).conformal j).1
  let f : R.Token → Pair n := Sum.elim (fun a ↦ some (R.native a.1)) (fun a ↦ u a.1 a.2.val)
  refine ⟨f,⟨fun _ _ ↦ rfl,fun i j ↦ spec i j.val⟩,?_⟩
  funext a
  rcases a with ⟨e,j⟩|⟨i,j⟩
  · ext v
    simp [f,native,vec,atom,signedUnit,net,wt,column,SignedGraph.incidence,mul_add,mul_ite]
  · exact eq _ _

private def matched (Z : P.Choice) : Prop :=
  Z.x = Y.x + R.δ ∧ ∀ i,
    (P.chosen Z i).q = (P.chosen Y i).q + ∑ j ∈ R.J i, (D i).z j ∧
    (P.chosen Z i).h = (P.chosen Y i).h + ∑ j ∈ R.J i, (D i).ι j ∧
    (P.chosen Z i).c = (P.chosen Y i).c + ∑ j ∈ R.J i, (D i).price j

private lemma compare (Z : P.Choice) (hC : ∀ i, (P.C i).Exchange) :
    ∃ (D : ∀ i, P.Steps Y i) (R : Stock D), R.matched Z := by
  have hs (i) : ∃ L : P.Steps Y i,
      (P.chosen Z i).q = (P.chosen Y i).q + ∑ j, L.z j ∧
      (P.chosen Z i).h = (P.chosen Y i).h + ∑ j, L.ι j ∧
      (P.chosen Z i).c = (P.chosen Y i).c + ∑ j, L.price j := by
    obtain ⟨l,z,a,p,hz,ha,hp,hc,sub⟩ := hC i (Y.entry i) (Z.entry i)
    have eq : (P.chosen Z i).q = (P.chosen Y i).q + ∑ j, z j := by
      rw [hz]; unfold chosen; abel
    have eg : (P.chosen Z i).h = (P.chosen Y i).h + ∑ j, a j := by
      rw [ha]; unfold chosen; abel
    have ec : (P.chosen Z i).c = (P.chosen Y i).c + ∑ j, p j := by
      rw [hp]; unfold chosen; abel
    refine ⟨⟨l,z,a,p,?_,?_,sub⟩,eq,eg,ec⟩
    · rw [← eq,← eg,← ec]
      exact ⟨Z.entry i,rfl⟩
    · intro j
      rw [hz]
      exact hc j
  choose L h using hs
  exact ⟨L,⟨Z.x - Y.x,fun _ ↦ univ⟩, by dsimp; abel, h⟩

private lemma shift {B : Type} [AddCommGroup B] (x : Fin m → B) (w : ∀ i, Fin (D i).count → B)
    (u v : Fin k → B) {Z : P.Choice} (hx : Z.x = Y.x + R.δ)
    (h : ∀ i, v i = u i + ∑ j ∈ R.J i, w i j) :
    IP.evaluate x Z.x + ∑ i, v i = IP.evaluate x Y.x + ∑ i, u i + R.tally x w := by
  simp only [tally,IP.evaluate,hx,Pi.add_apply,add_smul,h,sum_add_distrib]
  abel

private lemma net_shift {Z : P.Choice} (hx : Z.x = Y.x + R.δ)
    (h : ∀ i, (P.chosen Z i).q = (P.chosen Y i).q + ∑ j ∈ R.J i, (D i).z j) :
    P.H.incidence *ᵥ Z.x + ∑ i, send (P.place i) (P.sign i) (P.chosen Z i).q =
    P.H.incidence *ᵥ Y.x + ∑ i, send (P.place i) (P.sign i) (P.chosen Y i).q +
      R.tally (column (P := P)) (placed (D := D)) := by
  have native (x : Fin m → ℤ) :
      P.H.incidence *ᵥ x = IP.evaluate (column (P := P)) x := by
    funext v
    simp [IP.evaluate,column,Matrix.mulVec,dotProduct,mul_comm]
  rw [native,native]
  apply R.shift _ _ _ _ hx
  intro i
  rw [h]
  simp only [placed,send,Pi.add_apply,Finset.sum_apply,add_smul,sum_add_distrib,sum_smul]
  exact congrArg (_ + ·) (sum_comm)

private lemma totals {Z : P.Choice} (hY : P.Feasible Y) (hZ : P.Feasible Z) (h : R.matched Z) :
    (∑ a, R.net a) = 0 ∧ P.total Z = P.total Y + ∑ a, R.label a ∧
    P.cost Z = P.cost Y + ∑ a, R.price a := by
  unfold net label price
  rw [R.total_wt,R.total_wt,R.total_wt]
  refine ⟨?_, R.shift _ _ _ _ h.1 (fun i ↦ (h.2 i).2.1),
    R.shift _ _ _ _ h.1 (fun i ↦ (h.2 i).2.2)⟩
  have g := R.net_shift h.1 (fun i ↦ (h.2 i).1)
  unfold send at g
  rw [hZ.2.2,hY.2.2] at g
  exact add_left_cancel (g.symm.trans (add_zero _).symm)

private lemma interval {Z : P.Choice} (hY : P.Feasible Y) (hZ : P.Feasible Z)
    (h : R.matched Z) (S : Finset R.Token) :
    P.lower ≤ Y.x + (R.take S).δ ∧ Y.x + (R.take S).δ ≤ P.upper := by
  have step (e) :
      P.lower e ≤ (Y.x + (R.take S).δ) e ∧ (Y.x + (R.take S).δ) e ≤ P.upper e := by
    have le := (card_le_univ (R.stock S e)).trans_eq (Fintype.card_fin _)
    have y₁ : P.lower e ≤ Y.x e := hY.1 e
    have y₂ : Y.x e ≤ P.upper e := hY.2.1 e
    have z₁ : P.lower e ≤ Z.x e := hZ.1 e
    have z₂ : Z.x e ≤ P.upper e := hZ.2.1 e
    rw [h.1, Pi.add_apply] at z₁ z₂
    simp only [Pi.add_apply,take,σ]
    split <;> simp <;> omega
  exact ⟨fun e ↦ (step e).1,fun e ↦ (step e).2⟩

private lemma realize {Z : P.Choice} (hY : P.Feasible Y) (hZ : P.Feasible Z)
    (h : R.matched Z) (S : Finset R.Token) (hs : ∑ a ∈ S, R.net a = 0) :
    ∃ U : P.Choice, P.Feasible U ∧ P.total U = P.total Y + ∑ a ∈ S, R.label a ∧
      P.cost U ≤ P.cost Y + ∑ a ∈ S, R.price a ∧
      (P.cost U = P.cost Y + ∑ a ∈ S, R.price a → (R.take S).matched U) := by
  let T := R.take S
  have get (i) : ∃ j, let u := (P.C i).entry j
      u.q = (P.chosen Y i).q + ∑ a ∈ T.J i, (D i).z a ∧
      u.h = (P.chosen Y i).h + ∑ a ∈ T.J i, (D i).ι a ∧
      u.c ≤ (P.chosen Y i).c + ∑ a ∈ T.J i, (D i).price a := by
    obtain ⟨c,⟨j,eq⟩,le⟩ := (D i).sublist (T.J i)
    exact ⟨j,by rw [eq]; exact ⟨rfl,rfl,le⟩⟩
  choose j hj using get
  let U : P.Choice := ⟨Y.x + T.δ,j⟩
  have hx : U.x = Y.x + T.δ := rfl
  have hq (i) : (P.chosen U i).q = (P.chosen Y i).q + ∑ a ∈ T.J i, (D i).z a := (hj i).1
  have eq := T.net_shift hx hq
  unfold net at hs
  rw [R.sum_wt] at hs
  unfold send at eq
  rw [hY.2.2,show T.tally (column (P := P)) (placed (D := D)) = 0 from hs,add_zero] at eq
  obtain ⟨lo,up⟩ := R.interval hY hZ h S
  refine ⟨U,⟨lo,up,eq⟩,?_,?_⟩
  · unfold label
    rw [R.sum_wt]
    exact T.shift _ _ _ _ hx (fun i ↦ (hj i).2.1)
  · let v (i) := (P.chosen Y i).c + ∑ a ∈ T.J i, (D i).price a
    have step (i) (_ : i ∈ univ) : (P.chosen U i).c ≤ v i := (hj i).2.2
    have ct : IP.evaluate P.c U.x + ∑ i, v i = P.cost Y + ∑ a ∈ S, R.price a := by
      unfold price
      rw [R.sum_wt]
      exact T.shift _ _ _ _ hx (fun _ ↦ rfl)
    rw [← ct]
    exact ⟨add_le_add le_rfl (sum_le_sum step), fun he ↦
      ⟨hx, fun i ↦ ⟨hq i,(hj i).2.1,(sum_eq_sum_iff_of_le step).mp
        (add_left_cancel he) i (mem_univ _)⟩⟩⟩

private def Best (P : FlowTables G n m k) (t : G) (Z : P.Choice) : Prop :=
  P.Feasible Z ∧ P.total Z = t ∧ ∀ W, P.Feasible W → P.total W = t → P.cost Z ≤ P.cost W

private lemma exists_best (P : FlowTables G n m k) (t : G)
    (hatt : ∃ Z, P.Feasible Z ∧ P.total Z = t) : ∃ Z, Best P t Z := by
  let S := {Z : P.Choice | P.Feasible Z ∧ P.total Z = t}
  have finite : S.Finite := by
    let f (p : (Fin m → ℤ) × (∀ i, Fin (P.C i).size)) : P.Choice := ⟨p.1,p.2⟩
    refine (((Set.finite_Icc P.lower P.upper).prod (Set.finite_univ :
      (Set.univ : Set (∀ i, Fin (P.C i).size)).Finite)).image f).subset ?_
    intro Z hz
    exact ⟨(Z.x,Z.entry), ⟨⟨hz.1.1,hz.1.2.1⟩,Set.mem_univ _⟩,rfl⟩
  obtain ⟨U,hu⟩ := hatt
  obtain ⟨Z,hz,best⟩ := finite.toFinset.exists_min_image P.cost
    ⟨U,finite.mem_toFinset.mpr hu⟩
  have hz' := finite.mem_toFinset.mp hz
  exact ⟨Z,hz'.1,hz'.2,fun W hw ht ↦ best W (finite.mem_toFinset.mpr ⟨hw,ht⟩)⟩

private lemma minimal (hC : ∀ i, (P.C i).Exchange)
    (hY : P.Feasible Y) (hmin : ∀ Z, P.Feasible Z → P.cost Y ≤ P.cost Z)
    (t : G) (hatt : ∃ Z, P.Feasible Z ∧ P.total Z = t) :
    ∃ (Z : P.Choice) (D : ∀ i, P.Steps Y i) (R : Stock D),
      Best P t Z ∧ R.matched Z ∧ Thin R.net R.label univ := by
  have any : ∃ a : ℕ, ∃ (Z : P.Choice) (D : ∀ i, P.Steps Y i) (R : Stock D),
      Best P t Z ∧ R.matched Z ∧ Fintype.card R.Token = a := by
    obtain ⟨Z,hz⟩ := exists_best P t hatt
    obtain ⟨D,R,h⟩ := compare (Y := Y) Z hC
    exact ⟨_,Z,D,R,hz,h,rfl⟩
  obtain ⟨Z,D,R,hz,h,sz⟩ := Nat.find_spec any
  refine ⟨Z,D,R,hz,h,?_⟩
  intro S _ hs hl
  obtain ⟨eq,lab,cost⟩ := R.totals hY hz.1 h
  obtain ⟨U,hu,_,le,_⟩ := R.realize hY hz.1 h S hs
  have hc := hmin U hu
  have bal := S.sum_add_sum_compl R.net
  rw [hs,eq,zero_add] at bal
  obtain ⟨W,hw,hwlab,hwle,exactCost⟩ := R.realize hY hz.1 h Sᶜ bal
  have target : P.total W = t := by
    rw [hwlab,← hz.2.1,lab,← S.sum_add_sum_compl R.label,hl,zero_add]
  have lb := hz.2.2 W hw target
  rw [← S.sum_add_sum_compl R.price] at cost
  have matchW := exactCost (by linarith)
  have best : Best P t W :=
    ⟨hw,target,fun V hv ht ↦ le_trans (by linarith : P.cost W ≤ P.cost Z) (hz.2.2 V hv ht)⟩
  have small := Nat.find_min' any ⟨W,D,R.take Sᶜ,best,matchW,R.size _⟩
  rw [← sz,card_compl] at small
  exact card_eq_zero.mp (by have := card_le_univ S; omega)

private lemma ordered {f : R.Token → Pair n} (hf : R.ends f) (ho : P.Ordinary) :
    ordinary f := by
  rintro (⟨e,j⟩|⟨i,j⟩) x y he
  · rw [hf.1] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    simp [ho.2 e]
  · have spec := hf.2 i j
    dsimp only at spec
    split at spec
    · rw [spec] at he
      contradiction
    · obtain ⟨a,b,_,_,_,eq⟩ := spec
      rw [eq] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp [ho.1]

private lemma bounded {f : R.Token → Pair n} (hf : R.ends f) {l b : ℕ}
    (move : R.Token → Fin l) (hm : ∀ j, Move f {a | move a = j})
    (hb : 2 ≤ b ∨ 1 ≤ b ∧ ordinary f) (i : Fin k) (c : Fin 3) (u : ℤˣ) :
    ((R.J i).filter fun j ↦ (D i).z j c = (u : ℤ)).card ≤ b*l := by
  let T := (R.J i).filter fun j ↦ (D i).z j c = (u : ℤ)
  let g : ↥T → R.Token := fun j ↦ .inr ⟨i, ⟨j.val, (mem_filter.mp j.property).1⟩⟩
  have inj : Function.Injective g := by
    intro j k h
    apply Subtype.ext
    exact congrArg (fun t : ↥(R.J i) ↦ t.val) (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
  rw [← Fintype.card_coe]
  apply count move hm hb g inj (P.place i c,u * P.sign i c)
  intro j
  have val : (D i).z j.val c = (u : ℤ) := (mem_filter.mp j.property).2
  have nz : (D i).z j.val ≠ 0 := fun eq ↦ u.ne_zero (by rw [← val,eq]; rfl)
  have spec := hf.2 i ⟨j.val,(mem_filter.mp j.property).1⟩
  dsimp only at spec
  split at spec
  · contradiction
  obtain ⟨a,d,eq,_,_,he⟩ := spec
  rw [eq] at val
  unfold g touches
  rw [he]
  rcases Int.units_eq_one_or u with rfl|rfl
  · have h : a = c := by
      by_contra bad
      simp [unitNet,bad] at val
      split at val <;> omega
    subst c
    exact ⟨(P.place i d,-P.sign i d),Or.inl (by simp)⟩
  · have h : d = c := by
      by_contra bad
      simp [unitNet,bad] at val
      split at val <;> omega
    subst c
    exact ⟨(P.place i a,P.sign i a),Or.inr (by simp)⟩

private lemma close {Z : P.Choice} (h : R.matched Z) {f : R.Token → Pair n} (hf : R.ends f)
    {l b d : ℕ} (move : R.Token → Fin l) (hm : ∀ j, Move f {a | move a = j})
    (hb : 2 ≤ b ∨ 1 ≤ b ∧ ordinary f) (bd : b*l ≤ d) : P.Close Y Z d := by
  constructor
  · intro e
    have c := count move hm hb (fun j : Fin (R.δ e).natAbs ↦ Sum.inl ⟨e,j⟩)
      (by intro i j h; simpa using h) (R.native e).1 (fun j ↦ ⟨_,Or.inl (hf.1 e j)⟩)
    rw [Fintype.card_fin] at c
    rw [h.1,Pi.add_apply,add_sub_cancel_left]
    exact c.trans bd
  · intro i j
    have pos := (R.bounded hf move hm hb i j 1).trans bd
    have neg := (R.bounded hf move hm hb i j (-1)).trans bd
    simp only [Units.val_neg, Units.val_one] at pos neg
    rw [(h.2 i).1,Pi.add_apply,add_sub_cancel_left,Finset.sum_apply]
    have rep (t) : (D i).z t j = (if (D i).z t j = 1 then 1 else 0) -
        (if (D i).z t j = -1 then 1 else 0) := by
      have h := abs_le.mp (((D i).conformal t).1.2 j)
      split_ifs <;> omega
    rw [sum_congr rfl (fun t _ ↦ rep t),sum_sub_distrib,sum_boole,sum_boole]
    omega

private lemma within {Z : P.Choice} (h : R.matched Z) {f : R.Token → Pair n} (hf : R.ends f)
    {l d : ℕ} (move : R.Token → Fin l) (hm : ∀ j, Move f {a | move a = j}) (bd : l ≤ d) :
    P.WithinMoves Y Z d := by
  refine ⟨D,R.J,h.2,?_⟩
  rw [h.1,add_sub_cancel_left]
  refine ⟨f,l,move,bd,hf.1,?_,hm⟩
  intro i j
  have g := hf.2 i j
  dsimp only at g ⊢
  split at g
  · simp [*]
  · obtain ⟨a,b,_,ha,hb,he⟩ := g
    split
    · contradiction
    exact ⟨a,b,ha,hb,he⟩

end Stock
end proximityForSignedFlowsWithTables_aux_moves
open proximityForSignedFlowsWithTables_aux_moves in
/-- Lemma 12.4 (Proximity for signed flows with tables). Table entries may have rational
costs. From any optimum without the label constraint, every attainable target has an optimum
within g − 1 moves, each a simple double-cover cycle or a single step of zero trace.
The coordinate bounds are 2(g − 1) in general and g − 1 for ordinary flows. -/
theorem proximityForSignedFlowsWithTables {G : Type} [AddCommGroup G] [Fintype G]
    {n m k : ℕ} (P : FlowTables G n m k) (hH : Loopless P.H)
    (hC : ∀ i, (P.C i).Exchange)
    (Y : P.Choice) (hY : P.Feasible Y) (hmin : ∀ Z, P.Feasible Z → P.cost Y ≤ P.cost Z)
    (target : G) (hatt : ∃ Z, P.Feasible Z ∧ P.total Z = target) :
    let g := Fintype.card G
    ∃ Z, P.Feasible Z ∧ P.total Z = target ∧
      (∀ W, P.Feasible W → P.total W = target → P.cost Z ≤ P.cost W) ∧
      P.WithinMoves Y Z (g - 1) ∧ P.Close Y Z (2 * (g - 1)) ∧
      (P.Ordinary → P.Close Y Z (g - 1)) := by
  -- Pair occurrences may have coincident ends. Only cost comparisons are used.
  clear hH
  obtain ⟨Z,D,R,best,h,thin⟩ := Stock.minimal hC hY hmin target hatt
  obtain ⟨f,hf,eq⟩ := R.present
  have bal := (R.totals hY best.1 h).1
  rw [← eq] at bal thin
  obtain ⟨l,move,bd,hm⟩ := decompose f R.label thin bal
  refine ⟨Z,best.1,best.2.1,best.2.2,R.within h hf move hm bd,
    R.close h hf move hm (b := 2) (Or.inl le_rfl) (Nat.mul_le_mul_left 2 bd),?_⟩
  intro ho
  exact R.close h hf move hm (b := 1) (Or.inr ⟨le_rfl,R.ordered hf ho⟩) (by simpa using bd)

end GroupOptimization.DeltaModularIP
end
