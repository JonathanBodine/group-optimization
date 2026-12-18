import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Routes

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G Q : Type} [AddCommGroup G] [AddCommGroup Q]
  {D : GainMultidigraph V E G} {U : Region V E} {I O X Y A B : Finset V}
  {g : E → G} {π : G →+ Q} {s t : ℕ}

def Complete (D : GainMultidigraph V E G) (U : Region V E) (I O : Finset V) :=
  ∀ A ⊆ I, ∀ B ⊆ O, A.card = B.card → ∃ T, (∀ e ∈ T, e ∈ U.edges) ∧ Flow D A B T

theorem Complete.can (h : Complete D U I O) (g : E → G) (a : A ⊆ I) (b : B ⊆ O)
    (e : A.card = B.card) : ∃ x, Route D U g A B x := by
  obtain ⟨T,hT,flow⟩ := h A a B b e
  exact ⟨_,T,hT,flow,rfl⟩

/-- On each small rectangle of terminal choices, gains are a sum of a
function of the starting set and a function of the finishing set. -/
def Flat (D : GainMultidigraph V E G) (U : Region V E) (I O : Finset V)
    (g : E → G) (π : G →+ Q) (s : ℕ) :=
  ∀ X ⊆ I, X.card = s+1 → ∀ Y ⊆ O, Y.card = s+1 →
    ∃ a b : Finset V → Q, ∀ A ⊆ X, A.card = s → ∀ B ⊆ Y, B.card = s →
      ∀ x, Route D U g A B x → π x = a A + b B

private theorem double_sum (a : Finset V → Q) (sub : A ⊆ X) (ca : A.card = s)
    (cx : X.card = s+2) {i : V} (hi : i ∈ X \ A) :
    (∑ u ∈ X \ A, a (insert u A)) = a (insert i A) + a (X.erase i) := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (show ((X \ A).erase i).card = 1 by
    rw [card_erase_of_mem hi,card_sdiff_of_subset sub,ca,cx];omega)
  have e : insert j A = X.erase i := by
    ext u
    have h := Finset.ext_iff.mp hj u
    have h1 : u ∈ A → u ∈ X := @sub u
    have h2 := (mem_sdiff.mp hi).2
    simp only [mem_erase,mem_sdiff,mem_singleton,mem_insert] at h ⊢
    by_cases hu : u = i
    · subst u; simp_all
    tauto
  rw [← add_sum_erase _ _ hi,hj,sum_singleton,e]

variable [Fintype V]

theorem Flat.lower (h : Flat D U I O g π (s+1)) (link : Complete D U I O)
    (hi : s+2 ≤ I.card) (ho : s+2 ≤ O.card) : Flat D U I O g π s := by
  intro X hx nx Y hy ny
  obtain ⟨C,xc,ci,nc⟩ := exists_subsuperset_card_eq hx (by omega : X.card ≤ s+2) hi
  obtain ⟨J,yj,jo,nj⟩ := exists_subsuperset_card_eq hy (by omega : Y.card ≤ s+2) ho
  obtain ⟨a,b,ab⟩ := h C ci nc J jo nj
  obtain ⟨y,ty⟩ := link.can g ci jo (nc.trans nj.symm)
  refine ⟨fun A ↦ (∑ i ∈ C \ A, a (insert i A)) - π y,fun B ↦
    ∑ i ∈ J \ B, b (insert i B),?_⟩
  intro A ha na B hb nb x tx
  have ac := ha.trans xc
  have bj := hb.trans yj
  obtain ⟨i,ih⟩ := card_pos.mp (show 0 < (C \ A).card by rw [card_sdiff_of_subset ac];omega)
  obtain ⟨j,jh,u,v,hu,hv,eq⟩ := switch tx ty ac ih
  obtain ⟨ic,ia⟩ := mem_sdiff.mp ih
  obtain ⟨jj,jb⟩ := mem_sdiff.mp jh
  have eu := ab _ (insert_subset ic ac) (by rw [card_insert_of_notMem ia,na])
    _ (insert_subset jj bj) (by rw [card_insert_of_notMem jb,nb]) u hu
  have ev := ab _ (erase_subset i C) (by rw [card_erase_of_mem ic];omega)
    _ (erase_subset j J) (by rw [card_erase_of_mem jj];omega) v hv
  have e := congrArg π eq
  rw [map_add,map_add,eu,ev] at e
  dsimp
  rw [double_sum a ac na nc ih,double_sum b bj nb nj jh]
  calc
    π x = (π x + π y) - π y := by abel
    _ = _ := by rw [← e]; abel

theorem Flat.down (h : Flat D U I O g π t) (link : Complete D U I O)
    (hi : t < I.card) (ho : t < O.card) (le : s ≤ t) : Flat D U I O g π s := by
  induction t with
  | zero => simpa [show s = 0 by omega] using h
  | succ t ih =>
    by_cases he : s = t+1
    · rwa [he]
    exact ih (h.lower link hi ho) (by omega) (by omega) (by omega)

omit [Fintype V] in
theorem Flat.cycles (h : Flat D U I O g π 0) (hi : I.Nonempty) (ho : O.Nonempty)
    {x : G} (hx : Route D U g ∅ ∅ x) : π x = 0 := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := ho
  obtain ⟨a,b,r⟩ := h {i} (singleton_subset_iff.mpr hi) rfl {j} (singleton_subset_iff.mpr hj) rfl
  have hh := r ∅ (empty_subset _) rfl ∅ (empty_subset _) rfl
  have e : Route D U g ∅ ∅ 0 := by
    refine ⟨∅,by simp,⟨?_,?_,?_,?_,?_⟩,by simp⟩ <;> simp
  exact (hh x hx).trans ((hh _ e).symm.trans (map_zero π))

omit [Fintype V] in
private theorem pair_in (hi : 2 ≤ I.card) {i j} (a : i ∈ I) (b : j ∈ I) :
    ∃ X ⊆ I, X.card = 2 ∧ i ∈ X ∧ j ∈ X := by
  have le : ({i,j} : Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
  obtain ⟨X,hx,hX,eq⟩ := exists_subsuperset_card_eq
    (insert_subset a (singleton_subset_iff.mpr b)) le hi
  exact ⟨X,hX,eq,hx (by simp),hx (by simp)⟩

omit [Fintype V] in
theorem Flat.endpoints (h : Flat D U I O g π 1) (link : Complete D U I O)
    (hi : 2 ≤ I.card) (ho : 2 ≤ O.card) :
    ∃ a b : V → Q, ∀ i ∈ I, ∀ j ∈ O, ∀ x, Route D U g {i} {j} x → π x = b j - a i := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < O.card by omega)
  choose w hw using fun (i : I) (j : O) ↦ link.can g
    (singleton_subset_iff.mpr i.2) (singleton_subset_iff.mpr j.2) rfl
  let d := fun i j ↦ π (w i j)
  let i₀ : I := ⟨u,hu⟩
  let j₀ : O := ⟨v,hv⟩
  refine ⟨fun i ↦ if h : i ∈ I then d i₀ j₀ - d ⟨i,h⟩ j₀ else 0,
    fun j ↦ if h : j ∈ O then d i₀ ⟨j,h⟩ else 0,?_⟩
  intro i hi' j hj' x hx
  obtain ⟨X,hX,cX,ix,ux⟩ := pair_in hi hi' hu
  obtain ⟨Y,hY,cY,jy,vy⟩ := pair_in ho hj' hv
  obtain ⟨a,b,r⟩ := h X hX cX Y hY cY
  have calcGain (i j) (e : i ∈ X) (f : j ∈ Y) := r {i} (singleton_subset_iff.mpr e) rfl
    {j} (singleton_subset_iff.mpr f) rfl
  simp only [dite_eq_left hi',dite_eq_left hj',d]
  rw [calcGain i j ix jy _ hx,calcGain u v ux vy _ (hw i₀ j₀),
    calcGain i v ix vy _ (hw ⟨i,hi'⟩ j₀),calcGain u j ux jy _ (hw i₀ ⟨j,hj'⟩)]
  abel

end GroupOptimization.GroupConstrainedIP.Routing
