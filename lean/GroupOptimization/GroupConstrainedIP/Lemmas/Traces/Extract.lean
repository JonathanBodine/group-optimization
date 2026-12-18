import GroupOptimization.GroupConstrainedIP.Lemmas.MarkerSets

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Traces
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine StarRefinement Assembly Signed Circuits
open scoped Classical

def Piece (z : ℝ) (a : ℤ) := a = 0 ∨ a = 1 ∧ 0 < z ∨ a = -1 ∧ z < 0

theorem Piece.zero {z : ℝ} : Piece z 0 := Or.inl rfl

theorem Piece.forced {z : ℝ} {a : ℤ} (h : Piece z a) (hz : z = 0) : a = 0 := by
  subst z
  simpa [Piece] using h

theorem Piece.bound {z : ℝ} {a : ℤ} (h : Piece z a) : a.natAbs ≤ 1 := by
  rcases h with h | ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide

theorem real_M {I J : Type} [Fintype J] (A : Matrix I J ℤ) (w : J → ℤ) (i : I) :
    (realMat A *ᵥ (fun j ↦ (w j : ℝ))) i = ((A *ᵥ w) i : ℝ) := by
  simp [realMat,mulVec,dotProduct]

theorem hit {p n : ℕ} {A : Mat ℤ p n} (hA : TotallyUnimodular A) {z : Fin n → ℝ}
    (hz : realMat A *ᵥ z = 0) (i : Fin n) (hi : z i ≠ 0) :
    ∃ w : Fin n → ℤ, A *ᵥ w = 0 ∧ w i ≠ 0 ∧ ∀ j, Piece (z j) (w j) := by
  have dec := conformalDecomposition _ _ (Decomposition.of_kernel A).rational
  obtain ⟨k,_,f,a,⟨hc,he⟩,_⟩ := dec.1 z hz
  have hv : ∃ t, f t i ≠ 0 := by
    by_contra! hh
    apply hi
    rw [he]
    simp [Finset.sum_apply,intVec,hh]
  obtain ⟨t,ht⟩ := hv
  obtain ⟨hf,hd⟩ := hc t
  refine ⟨f t,?_,ht,fun j ↦ ?_⟩
  · have eq : realMat A *ᵥ intVec ℝ (f t) = 0 := hf.2.1
    ext q
    have hq := (real_M A (f t) q).symm.trans (congrFun eq q)
    simpa using hq
  have hp := hd j
  have h := abs_le.mp ((dec.2 _ _ hA rfl).1 _ hf j)
  have hj : f t j = 0 ∨ f t j = 1 ∨ f t j = -1 := by omega
  rcases hj with he|he|he
  · exact Or.inl he
  · right; left; refine ⟨he,?_⟩
    simp [he] at hp
    exact lt_of_le_of_ne hp.2 (Ne.symm hp.1)
  right; right; refine ⟨he,?_⟩
  simp [he] at hp
  exact lt_of_le_of_ne hp.2 hp.1

theorem hit_any {p : ℕ} {I : Type} [Fintype I] {A : Matrix (Fin p) I ℤ}
    (hA : TotallyUnimodular A) {z : I → ℝ}
    (hz : realMat A *ᵥ z = 0) (i : I) (hi : z i ≠ 0) :
    ∃ w : I → ℤ, A *ᵥ w = 0 ∧ w i ≠ 0 ∧ ∀ j, Piece (z j) (w j) := by
  let e := Fintype.equivFin I
  let B := A.submatrix id e.symm
  have hs : realMat B *ᵥ (z ∘ e.symm) = 0 := by
    change (realMat A).submatrix id e.symm *ᵥ _ = _
    rw [submatrix_mulVec_equiv]
    simpa [Function.comp_assoc] using hz
  obtain ⟨v,hv,hn,hp⟩ := hit (show TotallyUnimodular B from hA.submatrix _ _) hs (e i) (by simpa)
  unfold B at hv
  rw [submatrix_mulVec_equiv] at hv
  exact ⟨v ∘ e,hv,hn,fun j ↦ by simpa using hp (e j)⟩

variable {n b k : ℕ} {S : SignedTree n b k} {U : Finset (Fin b)} {R : Type} [CommRing R]
variable {u : Fin b}

theorem localHit (V : S.Valid) {z : Coordinates n k → ℝ} (hz : Joint S {u} z)
    {a} (ha : a ∈ scope S {u}) (hn : z a ≠ 0) :
    ∃ w : Coordinates n k → ℤ, Joint S {u} w ∧ w a ≠ 0 ∧ (∀ j, Piece (z j) (w j)) ∧
      ∀ j ∉ scope S {u}, w j = 0 := by
  obtain ⟨_,_,_,replace⟩ := replacingMarkerSets
  obtain ⟨_,_,_,_,_,_,_,A,_,_,hA,hint,hreal⟩ := replace S V u
  obtain ⟨v,hv,hne,hp⟩ := hit_any hA ((hreal z).mpr hz) ⟨a,ha⟩ hn
  let w (j) := if h : j ∈ scope S {u} then v ⟨j,h⟩ else 0
  refine ⟨w,(hint w).mp ?_,by simpa [w,ha],?_,fun j h ↦ by simp [w,h]⟩
  · simpa [w] using hv
  intro j
  unfold w
  split
  · exact hp _
  exact Piece.zero

theorem single {z : Coordinates n k → R} (hz : Joint S U (R := R) z) (hu : u ∈ U) : Joint S {u} z := by
  intro a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact hz _ hu

theorem zeros (V : S.Valid) : Joint S U (R := R) 0 := by
  intro v _
  obtain ⟨_,A,hA,H⟩ := node S v V
  exact ((H R 0).mp (mulVec_zero _)) v (by simp)

theorem congrLocal (V : S.Valid) {z w : Coordinates n k → R} (hz : Joint S {u} z)
    (hw : ∀ a ∈ scope S {u}, w a = z a) : Joint S {u} w := by
  obtain ⟨_,A,hA,H⟩ := node S u V
  apply (H R w).mp
  rw [show (fun i : Cols S u ↦ w i.val) = (fun i ↦ z i.val) from funext fun i ↦ hw _ i.property]
  exact (H R z).mpr hz

theorem traceSum {w : Coordinates n k → ℤ} (hw : Joint S U w) {j : Fin k}
    (hu : u ∈ U) (hj : S.incident u j) :
    w (.inr (j,0)) + w (.inr (j,1)) + w (.inr (j,2)) = 0 := by
  obtain ⟨y,_,_,hy⟩ := hw _ hu
  rw [← hy j hj,← hy j hj,← hy j hj]
  cases S.slot u j with
  | empty => simp [Slot.trace]
  | single _ => simp [Slot.trace]
  | triple f =>
    simp only [Slot.trace,show (0:Fin 3)-1 = 2 by decide,show (1:Fin 3)-1 = 0 by decide,
      show (2:Fin 3)-1 = 1 by decide]
    ring

def Balance (q : Fin 3 → ℤ) := q 0 + q 1 + q 2 = 0

def Together (s t : ℝ) := (0 ≤ s ∧ 0 ≤ t) ∨ (s ≤ 0 ∧ t ≤ 0)

theorem Together.pair {s t : ℝ} (h : Together s t) {a b : ℤ}
    (ha : Piece s a) (hb : Piece t b) : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  unfold Piece at *
  unfold Together at *
  grind

theorem Together.symm {s t : ℝ} (h : Together s t) : Together t s := by
  unfold Together at *
  tauto

theorem Piece.agree {z : ℝ} {a b : ℤ} (ha : Piece z a) (hb : Piece z b)
    (na : a ≠ 0) (nb : b ≠ 0) : a = b := by
  unfold Piece at *
  grind

theorem pairs {z : Fin 3 → ℝ} {a : Fin 3 → ℤ} (ha : Balance a)
    (_pa : ∀ i, Piece (z i) (a i)) (n : a ≠ 0) :
    ∃ i j k, Together (z i) (z j) ∧ a i ≠ 0 ∧
      (∀ t : Fin 3, t = i ∨ t = j ∨ t = k) ∧
      ∀ b, Balance b → b i + b j + b k = 0 := by
  obtain ⟨i,j,k,h,p,q⟩ : ∃ i j k, Together (z i) (z j) ∧
      (∀ t : Fin 3, t = i ∨ t = j ∨ t = k) ∧
      ∀ b, Balance b → b i + b j + b k = 0 := by
    by_cases t : Together (z 0) (z 1)
    · exact ⟨0,1,2,t,by decide,fun _ h ↦ h⟩
    by_cases u : Together (z 1) (z 2)
    · exact ⟨1,2,0,u,by decide,fun b h ↦ by unfold Balance at h; omega⟩
    have w : Together (z 0) (z 2) := by unfold Together at *; grind
    exact ⟨0,2,1,w,by decide,fun b h ↦ by unfold Balance at h; omega⟩
  by_cases hi : a i = 0
  · have hj : a j ≠ 0 := by
      intro he
      have := q a ha
      apply n; ext t
      rcases p t with rfl|rfl|rfl <;> simp <;> omega
    exact ⟨j,i,k,h.symm,hj,fun t ↦ by specialize p t; tauto,
      fun b hb ↦ by rw [add_comm (b j)]; exact q _ hb⟩
  exact ⟨i,j,k,h,hi,p,q⟩

/-- A nonzero ternary trace has a coordinate that determines it among
all nonzero unit transfers in this orthant meeting that coordinate. -/
theorem force {z : Fin 3 → ℝ} {a : Fin 3 → ℤ} (ha : Balance a)
    (pa : ∀ i, Piece (z i) (a i)) (n : a ≠ 0) :
    ∃ i, z i ≠ 0 ∧ ∀ b : Fin 3 → ℤ, Balance b → (∀ j, Piece (z j) (b j)) → b i ≠ 0 → a = b := by
  obtain ⟨i,j,k,h,hi,p,q⟩ := pairs ha pa n
  refine ⟨i,fun t ↦ hi ((pa i).forced t),fun b hb pb bi ↦ ?_⟩
  have vanish (c) (hc : Balance c) (pc : ∀ t, Piece (z t) (c t)) (nc : c i ≠ 0) : c j = 0 := by
    have := h.pair (pc i) (pc j)
    have := (pc k).bound
    have := q c hc
    omega
  have e := (pa i).agree (pb i) hi bi
  have aj := vanish _ ha pa hi
  have bj := vanish _ hb pb bi
  have := q a ha
  have := q b hb
  ext t
  rcases p t with rfl|rfl|rfl <;> omega

abbrev port {n k : ℕ} {α : Type} (x : Coordinates n k → α) (j : Fin k) (i : Fin 3) :=
  x (.inr (j,i))

theorem restrict {W : Finset (Fin b)} {x : Coordinates n k → R}
    (hx : Joint S U x) (h : W ⊆ U) : Joint S W x :=
  fun u hu ↦ hx u (h hu)

theorem loc (v : Fin b) (a) :
    a ∈ scope S {v} ↔ Sum.elim (fun i ↦ (S.pos v i).isSome = true)
      (fun j ↦ S.incident v j.1) a := by simp [scope]

theorem belongs {v} {a} (h : a ∈ scope S {v}) (hv : v ∈ U) : a ∈ scope S U :=
  ⟨v,hv,(loc v a).mp h⟩

theorem overlap (V : S.Valid) {u v} (n : u ≠ v) {a} (hu : a ∈ scope S {u})
    (hv : a ∈ scope S {v}) :
    ∃ j i, a = Sum.inr (j,i) ∧
      ((S.tree.parent j = u ∧ S.tree.child j = v) ∨
        (S.tree.parent j = v ∧ S.tree.child j = u)) := by
  rcases a with a|⟨j,i⟩
  · exact (n ((V.owns a).unique ((position _ _ _).mp hu) ((position _ _ _).mp hv))).elim
  · refine ⟨j,i,rfl,?_⟩
    have e := (marker _ _ _ _).mp hu
    have f := (marker _ _ _ _).mp hv
    unfold SignedTree.incident at *
    grind

def Hit (S : SignedTree n b k) (U : Finset (Fin b)) (z : Coordinates n k → ℝ) :=
  ∀ a ∈ scope S U, z a ≠ 0 →
    ∃ w : Coordinates n k → ℤ, Joint S U w ∧ w a ≠ 0 ∧ ∀ j, Piece (z j) (w j)

theorem agreeAcross (V : S.Valid) {L W : Finset (Fin b)} {z : Coordinates n k → ℝ}
    {w : Coordinates n k → ℤ} (hw : Joint S L w) (pw : ∀ j, Piece (z j) (w j))
    {u v} {j : Fin k} (hu : u ∈ L) (hv : v ∈ W) (ju : S.incident u j)
    (jv : S.incident v j) (h : Hit S W z) :
    ∃ y : Coordinates n k → ℤ, Joint S W y ∧ (∀ a, Piece (z a) (y a)) ∧
      port w j = port y j := by
  by_cases he : port w j = 0
  · exact ⟨0,zeros V,fun _ ↦ Piece.zero,he⟩
  obtain ⟨i,hi,hf⟩ := force (z := port z j) (a := port w j) (traceSum hw hu ju)
    (fun _ ↦ pw _) he
  obtain ⟨y,hy,ny,py⟩ := h (.inr (j,i)) ⟨v,hv,jv⟩ hi
  exact ⟨y,hy,py,hf (port y j) (traceSum hy hv jv) (fun _ ↦ py _) ny⟩

/-- Extract a conformal unit solution meeting any specified nonzero coordinate.
Split at an internal edge and prescribe a determining coordinate on its other side.
If the restriction to that edge vanishes, extend by the zero solution instead. -/
theorem extract (V : S.Valid) {z : Coordinates n k → ℝ} (hz : Joint S U z) :
    Hit S U z := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
  intro a ha hn
  obtain ⟨u,hu,ha'⟩ := ha
  have hlocal : a ∈ scope S {u} := (loc u a).mpr ha'
  by_cases he : ∃ j, S.tree.parent j ∈ U ∧ S.tree.child j ∈ U
  · obtain ⟨j,hp,hc⟩ := he
    let same (t) := (t ∈ S.tree.branch j ↔ u ∈ S.tree.branch j)
    let L := U.filter same
    let W := U.filter fun t ↦ ¬same t
    have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu,Iff.rfl⟩
    have sc : same (S.tree.child j) ↔ u ∈ S.tree.branch j := by simp [same,S.tree.inside]
    have sp : same (S.tree.parent j) ↔ u ∉ S.tree.branch j := by simp [same,S.tree.outside]
    obtain ⟨r,t,hr,ht,jr,jt⟩ :
        ∃ r t, r ∈ L ∧ t ∈ W ∧ S.incident r j ∧ S.incident t j := by
      by_cases h : u ∈ S.tree.branch j
      · exact ⟨_,_,Finset.mem_filter.mpr ⟨hc,sc.mpr h⟩,
          Finset.mem_filter.mpr ⟨hp,fun a ↦ sp.mp a h⟩,Or.inr rfl,Or.inl rfl⟩
      exact ⟨_,_,Finset.mem_filter.mpr ⟨hp,sp.mpr h⟩,
          Finset.mem_filter.mpr ⟨hc,fun a ↦ h (sc.mp a)⟩,Or.inl rfl,Or.inr rfl⟩
    have cut {l w} (hl : l ∈ L) (hw : w ∈ W) : l ≠ w := by
      rintro rfl
      exact (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hl).2
    have hL : L ⊂ U := ⟨Finset.filter_subset ..,
      fun s ↦ cut (s (Finset.mem_filter.mp ht).1) ht rfl⟩
    have hW : W ⊂ U := ⟨Finset.filter_subset ..,fun s ↦ cut huL (s hu) rfl⟩
    have hal := belongs hlocal huL
    obtain ⟨w,hw,nw,pw⟩ := ih L hL (restrict hz hL.1) a hal hn
    obtain ⟨y,hy,py,eq⟩ := agreeAcross V hw pw hr ht jr jt (ih W hW (restrict hz hW.1))
    let q := fun i ↦ if i ∈ scope S L then w i else y i
    refine ⟨q,?_,by simpa [q,hal],fun i ↦ by unfold q; split; exact pw i; exact py i⟩
    intro v hv
    by_cases hl : same v
    · have vl : v ∈ L := Finset.mem_filter.mpr ⟨hv,hl⟩
      exact congrLocal (w := q) V (single hw vl)
        (fun i hi ↦ ite_eq_left (belongs hi vl)) v (by simp)
    have vw : v ∈ W := Finset.mem_filter.mpr ⟨hv,hl⟩
    suffices h : ∀ i ∈ scope S {v}, q i = y i from
      congrLocal V (single hy vw) h v (by simp)
    intro i hi
    unfold q
    split
    · next h =>
      obtain ⟨l,hL',hil⟩ := h
      obtain ⟨g,m,rfl,hg⟩ := overlap V (cut hL' vw) ((loc l i).mpr hil) hi
      have eg : j = g := by
        by_contra e
        have hcut : same (S.tree.parent g) ↔ same (S.tree.child g) := by
          unfold same
          rw [S.tree.cut j g e]
        have sl : same l := (Finset.mem_filter.mp hL').2
        rcases hg with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at hcut <;> tauto
      subst g
      exact congrFun eq m
    · rfl
  obtain ⟨w,hw,nw,pw,off⟩ := localHit V (single hz hu) hlocal hn
  refine ⟨w,?_,nw,pw⟩
  intro v hv
  by_cases h : u = v
  · exact hw _ (by simp [h])
  have ho (i) (hi : i ∈ scope S {v}) : w i = (0 : Coordinates n k → ℤ) i := by
    apply off
    intro hi'
    obtain ⟨j,_,_,eq⟩ := overlap V h hi' hi
    apply he
    refine ⟨j,?_⟩
    rcases eq with ⟨p,c⟩|⟨p,c⟩ <;> rw [p,c] <;> exact ⟨by assumption,by assumption⟩
  exact congrLocal V (zeros V) ho v (by simp)
end GroupOptimization.GroupConstrainedIP.Traces
