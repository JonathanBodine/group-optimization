import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions
import GroupOptimization.DeltaModularIP.Shared.Signed.Normalize

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Signed

variable {V : Type} {G : Net V}

theorem rootedSetsWithAdjacentSpares_aux_reach (H : SimpleGraph V)
    (hadj : ∀ ⦃x y b⦄, G.adj x y b → H.Adj x y) (S : Set V) {x y : V}
    (hx : x ∈ S) (path : Reaches G S x y) :
    ∃ hy : y ∈ S, (H.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction path with
  | refl => exact ⟨hx, .rfl⟩
  | @tail u v _ step ih =>
    obtain ⟨hu, walk⟩ := ih
    obtain ⟨⟨_, edge⟩, hv⟩ := step
    have e : (H.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj edge
    exact ⟨hv, walk.trans e.reachable⟩

end

section

open Shared.Signed

variable {U : Type} {H : SimpleGraph U} {s : ℕ}

def geelenGerards_aux_plain (H : SimpleGraph U) : Signed.Net U :=
  ⟨fun u v _ ↦ H.Adj u v, fun _ _ _ h ↦ h.symm, fun _ _ _ h ↦ h.ne⟩

theorem geelenGerards_aux_conn (H : SimpleGraph U) {S : Set U} :
    (H.induce S).Connected ↔ S.Nonempty ∧ Signed.Connected (geelenGerards_aux_plain H) S := by
  constructor
  · intro h
    refine ⟨Set.nonempty_coe_sort.mp h.nonempty,fun x hx y hy ↦ ?_⟩
    have walk {a b : S} (w : (H.induce S).Walk a b) :
        Signed.Joined (geelenGerards_aux_plain H) S a.val b.val := by
      induction w with
      | @nil v => exact Signed.Joined.refl v.property
      | @cons a b _ edge _ ih =>
        exact (Signed.Joined.single (G := geelenGerards_aux_plain H) (b := 0) edge a.property b.property).trans ih
    exact walk (h ⟨x,hx⟩ ⟨y,hy⟩).some
  rintro ⟨ne,h⟩
  have := Set.nonempty_coe_sort.mpr ne
  refine ⟨fun x y ↦ ?_⟩
  exact (rootedSetsWithAdjacentSpares_aux_reach H (G := geelenGerards_aux_plain H) (fun _ _ _ h ↦ h) _
    x.property (h _ x.property _ y.property).reaches).choose_spec

def geelenGerards_aux_sees (M : CliqueModel H s) (D : Set U) (x : U) : Prop :=
  ∃ i, Disjoint (M.branch i) D ∧ ∃ y ∈ M.branch i, Joined (geelenGerards_aux_plain H) Dᶜ x y

/-- Intersect the components containing the intact branches after at most
one further deletion, always retaining the vertex being tested. -/
def geelenGerards_aux_core (M : CliqueModel H s) (X : Set U) : Set U :=
  {x | ∀ Z : Set U, Z.ncard ≤ 1 → x ∉ Z → geelenGerards_aux_sees M (X ∪ Z) x}

variable (M : CliqueModel H s) {X D : Set U}

private theorem geelenGerards_aux_propagate {x y : U} (h : geelenGerards_aux_sees M D y)
    (path : Joined (geelenGerards_aux_plain H) Dᶜ x y) : geelenGerards_aux_sees M D x := by
  obtain ⟨i,hi,v,hv,j⟩ := h
  exact ⟨i,hi,v,hv,path.trans j⟩

theorem geelenGerards_aux_away : Disjoint (geelenGerards_aux_core M X) X := by
  apply Set.disjoint_left.mpr
  intro x hx hit
  obtain ⟨_,_,_,_,p⟩ := hx ∅ (by simp) (Set.notMem_empty _)
  exact p.left (.inl hit)

theorem geelenGerards_aux_nested (sub : X ⊆ D) : geelenGerards_aux_core M D ⊆ geelenGerards_aux_core M X := by
  intro x hx Z hZ out
  obtain ⟨i,hi,y,hy,p⟩ := hx Z hZ out
  have incl : X ∪ Z ⊆ D ∪ Z := Set.union_subset_union_left _ sub
  exact ⟨i,hi.mono_right incl,y,hy,p.mono (Set.compl_subset_compl.mpr incl)⟩

theorem geelenGerards_aux_closed [Fintype U] : Signed.Closed (geelenGerards_aux_plain H) Xᶜ (geelenGerards_aux_core M X) := by
  intro x hx y hy b S path inside u hu Z few out
  obtain ⟨a,c,L,R,l,r,union,meet,_⟩ := path.split hu
  have clean : Disjoint L Z ∨ Disjoint R Z := by
    by_contra! bad
    obtain ⟨z,hz,h⟩ := Set.not_disjoint_iff.mp bad.1
    obtain ⟨v,hv,h'⟩ := Set.not_disjoint_iff.mp bad.2
    have eq := Set.ncard_le_one_iff_subsingleton.mp few h h'
    have mem : z ∈ L ∩ R := ⟨hz,eq.symm ▸ hv⟩
    rw [meet,Set.mem_singleton_iff] at mem
    exact out (mem ▸ h)
  rw [← union] at inside
  rcases clean with clean|clean
  · have sub : L ⊆ (X ∪ Z)ᶜ := fun i hi h ↦
      h.elim (inside (.inl hi)) (Set.disjoint_left.mp clean hi)
    exact geelenGerards_aux_propagate M (hx Z few (Set.disjoint_left.mp clean l.left)) ⟨_,_,sub,l.reverse⟩
  have sub : R ⊆ (X ∪ Z)ᶜ := fun i hi h ↦
    h.elim (inside (.inr hi)) (Set.disjoint_left.mp clean hi)
  exact geelenGerards_aux_propagate M (hy Z few (Set.disjoint_left.mp clean r.right)) ⟨_,_,sub,r⟩

theorem geelenGerards_aux_inCore [Fintype U] {i j : Fin s} {x y : U}
    (hi : Disjoint (M.branch i) X) (hj : Disjoint (M.branch j) X)
    (ne : i ≠ j) (hx : x ∈ M.branch i) (hy : y ∈ M.branch j) (edge : H.Adj x y) :
    x ∈ geelenGerards_aux_core M X := by
  intro Z few out
  by_cases h : Disjoint (M.branch i) Z
  · exact ⟨i,hi.union_right h,x,hx,Signed.Joined.refl
      (fun hit ↦ hit.elim (Set.disjoint_left.mp hi hx) out)⟩
  have clean : Disjoint (M.branch j) Z := by
    obtain ⟨v,hv,hz⟩ := Set.not_disjoint_iff.mp h
    exact Set.disjoint_left.mpr fun u hu uz ↦ Set.disjoint_left.mp (M.disjoint ne)
      hv ((Set.ncard_le_one_iff_subsingleton.mp few hz uz).symm ▸ hu)
  exact ⟨j,hj.union_right clean,y,hy,Signed.Joined.single (G := geelenGerards_aux_plain H) (b := 0) edge
    (fun hit ↦ hit.elim (Set.disjoint_left.mp hi hx) out)
    (Set.disjoint_left.mp (hj.union_right clean) hy)⟩

theorem geelenGerards_aux_regionConnected {x y : U} (hx : geelenGerards_aux_sees M D x) (hy : geelenGerards_aux_sees M D y) :
    Joined (geelenGerards_aux_plain H) Dᶜ x y := by
  obtain ⟨i,hi,u,hu,p⟩ := hx
  obtain ⟨j,hj,v,hv,q⟩ := hy
  apply p.trans
  refine Signed.Joined.trans ?_ q.symm
  have conn (i) (hi : Disjoint (M.branch i) D) (a) (ha : a ∈ M.branch i)
      (b) (hb : b ∈ M.branch i) : Joined (geelenGerards_aux_plain H) Dᶜ a b :=
    (((geelenGerards_aux_conn H).mp (M.connected i)).2 a ha b hb).mono (fun _ h ↦ Set.disjoint_left.mp hi h)
  by_cases ne : i = j
  · subst j
    exact conn i hi u hu v hv
  obtain ⟨a,ha,b,hb,h⟩ := M.adjacent ne
  exact ((conn i hi _ hu _ ha).extend (G := geelenGerards_aux_plain H) (b := 0) h
    (Set.disjoint_left.mp hj hb)).trans (conn j hj _ hb _ hv)

theorem geelenGerards_aux_puncture [Fintype U] (Z : Set U) (few : Z.ncard ≤ 1)
    (ne : (geelenGerards_aux_core M X \ Z).Nonempty) :
    (H.induce (geelenGerards_aux_core M X \ Z)).Connected := by
  apply (geelenGerards_aux_conn H).mpr
  refine ⟨ne,?_⟩
  rintro x ⟨hx,ox⟩ y ⟨hy,oy⟩
  obtain ⟨a,S,sub,p⟩ := geelenGerards_aux_regionConnected M (hx Z few ox) (hy Z few oy)
  have all := geelenGerards_aux_closed M x hx y hy a S p
    (fun v hv h ↦ sub hv (.inl h))
  exact ⟨a,S,fun v hv ↦ ⟨all hv,fun h ↦ sub hv (.inr h)⟩,p⟩

variable [Fintype U]

theorem geelenGerards_aux_contained {B : Set U} (out : Disjoint B X) (conn : TwoConnected H B)
    {u v : U} (hu : u ∈ B ∩ geelenGerards_aux_core M X) (hv : v ∈ B ∩ geelenGerards_aux_core M X) (ne : u ≠ v) :
    B ⊆ geelenGerards_aux_core M X := by
  intro x hx Z few ox
  have keep : (H.induce (B \ Z)).Connected := by
    by_cases h : (B ∩ Z).Nonempty
    · obtain ⟨z,hz,hz'⟩ := h
      have eq : Z = {z} := Set.Subset.antisymm
        (fun _ hj ↦ Set.ncard_le_one_iff_subsingleton.mp few hj hz')
        (Set.singleton_subset_iff.mpr hz')
      rw [eq]
      exact conn.2.2 z hz
    rw [show B \ Z = B from Set.Subset.antisymm Set.sdiff_subset (fun t ht ↦ ⟨ht,fun hz ↦ h ⟨t,ht,hz⟩⟩)]
    exact conn.2.1
  have dest : ∃ y ∈ B ∩ geelenGerards_aux_core M X, y ∉ Z := by
    by_cases uz : u ∈ Z
    · exact ⟨v,hv,fun vz ↦ ne (Set.ncard_le_one_iff_subsingleton.mp few uz vz)⟩
    exact ⟨u,hu,uz⟩
  obtain ⟨y,⟨hy,hit⟩,oy⟩ := dest
  apply geelenGerards_aux_propagate M (hit Z few oy)
  apply (((geelenGerards_aux_conn H).mp keep).2 _ ⟨hx,ox⟩ _ ⟨hy,oy⟩).mono
  exact fun t ht h ↦ h.elim (Set.disjoint_left.mp out ht.1) ht.2

private theorem geelenGerards_aux_block (big : 3 ≤ (geelenGerards_aux_core M X).ncard) : BlockAfter H X (geelenGerards_aux_core M X) := by
  let J := geelenGerards_aux_core M X
  have hit (Z : Set U) (hZ : Z.ncard ≤ 1) : (J \ Z).Nonempty :=
    Set.sdiff_nonempty_of_ncard_lt_ncard (hZ.trans_lt ((by decide : 1 < 3).trans_le big))
  have whole := geelenGerards_aux_puncture M ∅ (by simp) (hit ∅ (by simp))
  rw [Set.sdiff_empty] at whole
  refine ⟨geelenGerards_aux_away M,⟨big,whole,fun z _ ↦ geelenGerards_aux_puncture M _ (by simp) (hit {z} (by simp))⟩,?_⟩
  intro B sub dis h
  obtain ⟨u,hu⟩ := Set.nonempty_of_ncard_ne_zero (show J.ncard ≠ 0 from
    (lt_of_lt_of_le (by decide : 0 < 3) big).ne')
  obtain ⟨v,hv,hv'⟩ := hit {u} (by simp)
  exact Set.Subset.antisymm (geelenGerards_aux_contained M dis h ⟨sub hv,hv⟩ ⟨sub hu,hu⟩ hv') sub

private theorem geelenGerards_aux_intact {m : ℕ} (enough : m + X.ncard ≤ s) :
    ∃ a : Fin m ↪o Fin s, ∀ i, Disjoint (M.branch (a i)) X := by
  let B := {i | ¬ Disjoint (M.branch i) X}
  have le : B.ncard ≤ X.ncard := Signed.touched M.branch M.disjoint X
  have total := Set.ncard_add_ncard_compl B
  rw [Nat.card_fin] at total
  obtain ⟨A,sub,size⟩ := Set.exists_subset_card_eq (show m ≤ Bᶜ.ncard by omega)
  have card : A.toFinset.card = m := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
  exact ⟨A.toFinset.orderEmbOfFin card,fun i ↦ not_not.mp
    (sub (Set.mem_toFinset.mp (A.toFinset.orderEmbOfFin_mem card i)))⟩

theorem geelenGerards_aux_trim {m : ℕ} (large : 3 ≤ m) (enough : m + X.ncard ≤ s) :
    BlockAfter H X (geelenGerards_aux_core M X) ∧
    ∃ (a : Fin m ↪o Fin s) (C : CliqueModel H m), ∀ i,
      Disjoint (M.branch (a i)) X ∧ C.branch i = M.branch (a i) ∩ geelenGerards_aux_core M X := by
  obtain ⟨a,clean⟩ := geelenGerards_aux_intact M enough
  let B (i) := M.branch (a i) ∩ geelenGerards_aux_core M X
  have edge : Pairwise fun i j ↦ Adjacent H (B i) (B j) := by
    intro i j ne
    have diff := a.injective.ne ne
    obtain ⟨x,hx,y,hy,e⟩ := M.adjacent diff
    exact ⟨x,⟨hx,geelenGerards_aux_inCore M (clean _) (clean _) diff hx hy e⟩,
      y,⟨hy,geelenGerards_aux_inCore M (clean _) (clean _) diff.symm hy hx e.symm⟩,e⟩
  have ne (i : Fin m) : (B i).Nonempty := by
    obtain ⟨j,diff⟩ : ∃ j : Fin m, i ≠ j := by
      by_cases h : i.val = 0
      · exact ⟨⟨1,by omega⟩,fun h' ↦ by have := congrArg Fin.val h'; simp [h] at this⟩
      exact ⟨⟨0,by omega⟩,fun h' ↦ h (congrArg Fin.val h')⟩
    obtain ⟨x,hx,_⟩ := edge diff
    exact ⟨x,hx⟩
  have apart : Pairwise fun i j ↦ Disjoint (B i) (B j) :=
    fun _ _ h ↦ (M.disjoint (a.injective.ne h)).mono Set.inter_subset_left Set.inter_subset_left
  have conn (i) : (H.induce (B i)).Connected := by
    apply (geelenGerards_aux_conn H).mpr
    exact ⟨ne i,(geelenGerards_aux_closed M).connected_inter ((geelenGerards_aux_conn H).mp (M.connected (a i))).2
      (fun _ h ↦ Set.disjoint_left.mp (clean i) h)⟩
  refine ⟨geelenGerards_aux_block M ?_,a,⟨B,apart,conn,edge⟩,fun i ↦ ⟨clean i,rfl⟩⟩
  have sub : (Set.univ : Set (Fin m)) ⊆ {i | ¬ Disjoint (B i) (geelenGerards_aux_core M X)} := by
    intro i _
    obtain ⟨x,hx⟩ := ne i
    exact Set.not_disjoint_iff.mpr ⟨x,hx,hx.2⟩
  have bound := (Set.ncard_le_ncard sub).trans (Signed.touched B apart _)
  rw [Set.ncard_univ,Nat.card_fin] at bound
  exact large.trans bound

end

/-! Nonzero paths for Theorem 2.5 and Corollary 2.6. -/
namespace geelenGerards_aux_Paths

variable {Γ V : Type} [AddCommGroup Γ]

structure Net (Γ V : Type) [AddCommGroup Γ] where
  adj : V → V → Γ → Prop
  symm : ∀ ⦃x y b⦄, adj x y b → adj y x (-b)
  ne : ∀ ⦃x y b⦄, adj x y b → x ≠ y

structure Cost (Γ V : Type) [AddCommGroup Γ] where
  fee : V → V → Γ → ℕ
  symm : ∀ x y b, fee y x (-b) = fee x y b

variable {G : Net Γ V} {w : Cost Γ V} {x y z : V}
  {b c : Γ} {S T : Set V} {d e : ℕ}

variable {A D : Set V} {p : V → Γ} {B C : Set (V × Γ)} {u : V × Γ}

variable {l : V → V} {r : V → Γ}

variable [Fintype V] [Fintype Γ]

variable {v z' : V × Γ}

variable {m n : ℕ}

omit [Fintype V] [Fintype Γ] in
section

theorem follow {J : Signed.Net V} {L : Set V} {a : 𝔽₂} (h : Signed.Path J x y a S)
    (sd : S ⊆ D) (hx : x ∈ L)
    (step : ∀ ⦃x y a⦄, x ∈ D → y ∈ D → J.adj x y a → x ∈ L → y ∈ L) : y ∈ L := by
  unfold Signed.Path at h
  generalize eq : (0 : ℕ) = k at h
  clear eq
  induction h with
  | nil => exact hx
  | step e _ tail ih =>
    exact ih (fun _ h ↦ sd (.inr h)) (step (sd (.inl rfl)) (sd (.inr tail.left)) e hx)

end
end geelenGerards_aux_Paths

section

variable {G U E : Type} [AddCommGroup G] (H : GainGraph G U E)

def geelenGerards_aux_net (φ : U → G) := H.graph {e | H.shift φ e = 0}

theorem geelenGerards_aux_constant (S : Set U) {φ ψ : U → G} (a : G)
    (agree : ∀ u ∈ S, ψ u = φ u + a)
    (conn : ((geelenGerards_aux_net H φ).induce S).Connected) :
    ((geelenGerards_aux_net H ψ).induce S).Connected := by
  refine conn.mono ?_
  have zero (e : E) (h : H.shift φ e = 0) (ht : H.tail e ∈ S) (hh : H.head e ∈ S) :
      H.shift ψ e = 0 := by
    rw [GainGraph.shift, agree _ hh, agree _ ht]
    rw [GainGraph.shift] at h
    exact (show _ = H.η e + φ (H.head e) - φ (H.tail e) by abel).trans h
  intro u v adj
  change (H.graph {e | H.shift φ e = 0}).Adj u.val v.val at adj
  change (H.graph {e | H.shift ψ e = 0}).Adj u.val v.val
  refine ⟨adj.1, ?_⟩
  rcases adj.2 with ⟨e,he,t,z⟩ | ⟨e,he,t,z⟩
  · exact .inl ⟨e,zero e he (t.symm ▸ u.property) (z.symm ▸ v.property),t,z⟩
  exact .inr ⟨e,zero e he (t.symm ▸ v.property) (z.symm ▸ u.property),t,z⟩

private theorem geelenGerards_aux_extend (S : Set U) (φ : U → G)
    (conn : ((geelenGerards_aux_net H φ).induce S).Connected)
    {u v : U} (hu : u ∈ S) (hv : v ∉ S) (edge : (H.graph Set.univ).Adj u v) :
    ∃ ψ, ((geelenGerards_aux_net H ψ).induce (S ∪ {v})).Connected := by
  have diff : u ≠ v := edge.ne
  have value : ∃ a : G, (geelenGerards_aux_net H (Function.update φ v a)).Adj u v := by
    rcases edge.2 with ⟨e,_,t,z⟩ | ⟨e,_,t,z⟩
    · refine ⟨φ u - H.η e, diff, .inl ⟨e,?_,t,z⟩⟩
      change H.shift _ e = 0
      rw [GainGraph.shift, t,z, Function.update_self,Function.update_of_ne diff]
      abel
    refine ⟨H.η e + φ u, diff, .inr ⟨e,?_,t,z⟩⟩
    change H.shift _ e = 0
    rw [GainGraph.shift,t,z,Function.update_self,Function.update_of_ne diff,sub_self]
  obtain ⟨a,adj⟩ := value
  let ψ := Function.update φ v a
  have old := geelenGerards_aux_constant H S (ψ := ψ) 0 (fun w hw ↦ by
    rw [add_zero]; exact Function.update_of_ne (show w ≠ v from fun eq ↦ hv (eq ▸ hw)) _ _) conn
  exact ⟨ψ,SimpleGraph.connected_induce_union old.preconnected
    SimpleGraph.Preconnected.of_subsingleton hu (Set.mem_singleton v) adj⟩

private theorem geelenGerards_aux_branch [Fintype U] (B : Set U)
    (conn : ((H.graph Set.univ).induce B).Connected) :
    ∃ φ, ((geelenGerards_aux_net H φ).induce B).Connected := by
  let F := {S : Set U | S ⊆ B ∧ ∃ φ, ((geelenGerards_aux_net H φ).induce S).Connected}
  obtain ⟨u⟩ := conn.nonempty
  have start : {u.val} ∈ F :=
    ⟨Set.singleton_subset_iff.mpr u.property, 0, SimpleGraph.Connected.of_subsingleton⟩
  obtain ⟨S,h,best⟩ := F.toFinset.exists_max_image Set.ncard ⟨_,Set.mem_toFinset.mpr start⟩
  obtain ⟨sub,φ,ok⟩ := Set.mem_toFinset.mp h
  suffices B ⊆ S by rw [Set.Subset.antisymm this sub]; exact ⟨φ,ok⟩
  have step {x y : B} (hx : x.val ∈ S)
      (adj : ((H.graph Set.univ).induce B).Adj x y) : y.val ∈ S := by
    by_contra hy
    obtain ⟨ψ,hψ⟩ := geelenGerards_aux_extend H S φ ok hx hy adj
    have larger : S ∪ {y.val} ∈ F :=
      ⟨Set.union_subset sub (Set.singleton_subset_iff.mpr y.property),ψ,hψ⟩
    exact (Set.ncard_lt_ncard (show S ⊂ S ∪ {y.val} from
      ⟨Set.subset_union_left, fun i ↦ hy (i (.inr rfl))⟩)).not_ge
        (best _ (Set.mem_toFinset.mpr larger))
  have follow {x y : B} (w : ((H.graph Set.univ).induce B).Walk x y)
      (hx : x.val ∈ S) : y.val ∈ S := by
    induction w with
    | nil => exact hx
    | cons adj _ ih => exact ih (step hx adj)
  obtain ⟨x⟩ := ok.nonempty
  exact fun y hy ↦ follow (conn ⟨x.val,sub x.property⟩ ⟨y,hy⟩).some x.property

theorem geelenGerards_aux_fiber {A B : Type} [Fintype A] [Fintype B] (n : ℕ)
    (f : A → B) (big : Fintype.card B * n < Fintype.card A) :
    ∃ (b : B) (i : Fin n ↪ A), ∀ j, f (i j) = b := by
  obtain ⟨b,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f big
  let S := Finset.univ.filter (fun a ↦ f a = b)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin n) ≤ Fintype.card S by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact h.le)
  exact ⟨b,i.trans (Function.Embedding.subtype _), fun j ↦ (Finset.mem_filter.mp (i j).property).2⟩

theorem geelenGerards_aux_shift [Fintype U] {l : ℕ} (M : CliqueModel (H.graph Set.univ) l) :
    ∃ φ, ∀ i, ((geelenGerards_aux_net H φ).induce (M.branch i)).Connected := by
  choose ψ ok using fun i ↦ geelenGerards_aux_branch H _ (M.connected i)
  let φ (x : U) := if h : ∃ i, x ∈ M.branch i then ψ h.choose x else 0
  refine ⟨φ, fun i ↦ geelenGerards_aux_constant H _ 0 ?_ (ok i)⟩
  intro x hx
  have mem : ∃ j, x ∈ M.branch j := ⟨i,hx⟩
  have eq : mem.choose = i :=
    Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (M.disjoint ne) mem.choose_spec hx
  simp only [φ, dite_eq_left mem, eq, add_zero]

def geelenGerards_aux_rectangle {l n : ℕ} (M : CliqueModel (H.graph Set.univ) l)
    (φ : U → G) (a : G) (A B : Fin n ↪ Fin l) (e : Fin n → Fin n → E) : Prop :=
  (∀ i j, A i ≠ B j) ∧ ∀ i j, H.tail (e i j) ∈ M.branch (A i) ∧
    H.head (e i j) ∈ M.branch (B j) ∧ H.shift φ (e i j) = a

/-- Theorem 2.8. Two selections give a constant label and orientation across the two sides. -/
theorem geelenGerards_aux_rectangles (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ) :
    ∃ l : ℕ, ∀ {U E : Type} (H : GainGraph G U E) (M : CliqueModel (H.graph Set.univ) l)
      (φ : U → G), ∃ a A B e, geelenGerards_aux_rectangle H M (n := n) φ a A B e := by
  let p := Fintype.card (Bool × G) * n + 1
  let q := Fintype.card (Fin p → Bool × G) * n + 1
  refine ⟨p + q, ?_⟩
  intro U E H M φ
  let L : Fin p ↪ Fin (p+q) := ⟨fun i ↦ finSumFinEquiv (.inl i),
    finSumFinEquiv.injective.comp Sum.inl_injective⟩
  let R : Fin q ↪ Fin (p+q) := ⟨fun i ↦ finSumFinEquiv (.inr i),
    finSumFinEquiv.injective.comp Sum.inr_injective⟩
  have diff (i j) : L i ≠ R j := fun eq ↦ nomatch finSumFinEquiv.injective eq
  have rep (i : Fin p) (j : Fin q) :
      ∃ (e : E) (d : Bool), (d = true → H.tail e ∈ M.branch (L i) ∧ H.head e ∈ M.branch (R j)) ∧
        (d = false → H.tail e ∈ M.branch (R j) ∧ H.head e ∈ M.branch (L i)) := by
    obtain ⟨u,hu,v,hv,adj⟩ := M.adjacent (diff i j)
    rcases adj.2 with ⟨e,_,t,z⟩ | ⟨e,_,t,z⟩
    · exact ⟨e,true,fun _ ↦ ⟨t.symm ▸ hu,z.symm ▸ hv⟩, by simp⟩
    exact ⟨e,false,by simp, fun _ ↦ ⟨t.symm ▸ hv,z.symm ▸ hu⟩⟩
  choose f d hf using rep
  obtain ⟨row,b,hb⟩ := geelenGerards_aux_fiber n
    (fun (j : Fin q) (i : Fin p) ↦ (d i j,H.shift φ (f i j))) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨⟨s,a⟩,c,hc⟩ := geelenGerards_aux_fiber n row (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have same (i j) : d (c i) (b j) = s ∧ H.shift φ (f (c i) (b j)) = a :=
    Prod.mk.inj ((congrFun (hb j) (c i)).trans (hc i))
  cases s with
  | true =>
    refine ⟨a,c.trans L,b.trans R,fun i j ↦ f (c i) (b j), fun i j ↦ diff _ _,fun i j ↦ ?_⟩
    exact ⟨((hf _ _).1 (same i j).1).1,((hf _ _).1 (same i j).1).2,(same i j).2⟩
  | false =>
    refine ⟨a,b.trans R,c.trans L,fun i j ↦ f (c j) (b i), fun i j ↦ (diff _ _).symm,fun i j ↦ ?_⟩
    exact ⟨((hf _ _).2 (same j i).1).1,((hf _ _).2 (same j i).1).2,(same j i).2⟩

/-- Join opposite branches along a matching of zero-gain edges. Each
off-diagonal edge now goes from one joined branch to another. -/
theorem geelenGerards_aux_join {l n : ℕ} (M : CliqueModel (H.graph Set.univ) l)
    (φ : U → G) (conn : ∀ i, ((geelenGerards_aux_net H φ).induce (M.branch i)).Connected)
    (a : G) (A B : Fin n ↪ Fin l) (e : Fin n → Fin n → E)
    (rect : geelenGerards_aux_rectangle H M φ a A B e) :
    ∃ R, H.LabeledMinor ⊥ n R ∧ R ⊆ Set.range (Function.uncurry e) := by
  let C (i : Fin n) := M.branch (A i) ∪ M.branch (B i)
  have separate (i j) := M.disjoint (rect.1 i j)
  have disjoint : Pairwise fun i j ↦ Disjoint (C i) (C j) := by
    intro i j ne
    exact Disjoint.union_left
      (Disjoint.union_right (M.disjoint (A.injective.ne ne)) (separate i j))
      (Disjoint.union_right (separate j i).symm (M.disjoint (B.injective.ne ne)))
  let ψ (x : U) := if ∃ i, x ∈ M.branch (A i) then φ x + a else φ x
  have left (i) (x) (h : x ∈ M.branch (A i)) : ψ x = φ x + a :=
    ite_eq_left ⟨i,h⟩
  have right (j) (x) (h : x ∈ M.branch (B j)) : ψ x = φ x := by
    refine ite_eq_right ?_
    rintro ⟨i,hi⟩
    exact Set.disjoint_left.mp (separate i j) hi h
  have zero (i j) : H.shift ψ (e i j) = 0 := by
    obtain ⟨ht,hh,eq⟩ := rect.2 i j
    rw [GainGraph.shift,left _ _ ht,right _ _ hh,← eq,GainGraph.shift]
    abel
  let f (x : LabeledEdges (⊥ : AddSubgroup G) n) := e x.1.val.1 x.1.val.2
  have inj : Injective f := by
    intro x y h
    obtain ⟨t,z,_⟩ := rect.2 x.1.val.1 x.1.val.2
    obtain ⟨t',z',_⟩ := rect.2 y.1.val.1 y.1.val.2
    change H.tail (f x) ∈ _ at t
    change H.head (f x) ∈ _ at z
    rw [h] at t z
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext ?_)
    · exact A.injective (Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (M.disjoint ne) t t')
    · exact B.injective (Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (M.disjoint ne) z z')
    exact (show x.2.val = 0 from x.2.property).trans (show y.2.val = 0 from y.2.property).symm
  refine ⟨Set.range f, ⟨ψ, C, Equiv.ofInjective f inj, disjoint, ?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨t,z,_⟩ := rect.2 i i
    have adj : (geelenGerards_aux_net H ψ).Adj (H.tail (e i i)) (H.head (e i i)) :=
      ⟨fun eq ↦ Set.disjoint_left.mp (separate i i) (eq ▸ t) z,
        .inl ⟨e i i,zero i i,rfl,rfl⟩⟩
    exact SimpleGraph.connected_induce_union
      (geelenGerards_aux_constant H _ a (left i) (conn _)).preconnected
      (geelenGerards_aux_constant H _ (ψ := ψ) 0 (fun x hx ↦ by rw [right i x hx, add_zero]) (conn _)).preconnected
      t z adj
  · intro x
    obtain ⟨t,z,_⟩ := rect.2 x.1.val.1 x.1.val.2
    exact ⟨.inl t,.inr z,(zero _ _).trans (show x.2.val = 0 from x.2.property).symm⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨x.1.val,rfl⟩

def geelenGerards_aux_links {I : Type} (A : AddSubgroup G) (R : Set E) (φ : U → G) (C : I → Set U) :=
  ∀ i j, i ≠ j → ∀ a ∈ A, ∃ e ∈ R, H.tail e ∈ C i ∧ H.head e ∈ C j ∧ H.shift φ e = a

theorem geelenGerards_aux_representatives {n : ℕ} (A : AddSubgroup G) (R : Set E) (φ : U → G)
    (C : Fin n → Set U) (apart : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (links : geelenGerards_aux_links H A R φ C) :
    ∃ R' ⊆ R, ∃ e : LabeledEdges A n ≃ ↥R', ∀ x, H.tail (e x) ∈ C x.1.val.1 ∧
      H.head (e x) ∈ C x.1.val.2 ∧ H.shift φ (e x) = x.2.val := by
  choose e inside ht hh he using fun x : LabeledEdges A n ↦
    links _ _ x.1.property _ x.2.property
  have inj : Injective e := by
    intro x y eq
    have head := hh x
    have tail := ht x
    rw [eq] at head tail
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext ?_)
    · exact Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (apart ne) tail (ht y)
    · exact Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (apart ne) head (hh y)
    exact (he x).symm.trans ((congrArg (H.shift φ) eq).trans (he y))
  exact ⟨Set.range e,Set.range_subset_iff.mpr inside,Equiv.ofInjective e inj,
    fun x ↦ ⟨ht x,hh x,he x⟩⟩

theorem geelenGerards_aux_realize {n : ℕ} (A : AddSubgroup G) (R : Set E) (φ : U → G)
    (C : Fin n → Set U) (apart : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (conn : ∀ i, ((geelenGerards_aux_net H φ).induce (C i)).Connected)
    (links : geelenGerards_aux_links H A R φ C) : ∃ R' ⊆ R, H.LabeledMinor A n R' := by
  obtain ⟨L,hL,e,h⟩ := geelenGerards_aux_representatives H A R φ C apart links
  exact ⟨L,hL,φ,C,e,apart,conn,h⟩

private theorem geelenGerards_aux_card [Fintype G] (A : AddSubgroup G) (n : ℕ) :
    Nat.card (LabeledEdges A n) = (n*n-n)*Nat.card A := by
  let p (x : Fin n × Fin n) := x.1 = x.2
  let e : Fin n ≃ {x // p x} :=
    ⟨fun i ↦ ⟨(i,i),rfl⟩,fun x ↦ x.val.1,fun _ ↦ rfl,
      fun x ↦ Subtype.ext (Prod.ext rfl x.property)⟩
  rw [LabeledEdges,Nat.card_prod]
  congr 1
  change Nat.card {x // ¬ p x} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,← Fintype.card_congr e,
    Fintype.card_prod,Fintype.card_fin]

theorem geelenGerards_aux_majority [Fintype G] [Fintype U] [Fintype E] {A : AddSubgroup G} {R : Set E}
    {s t : ℕ} (ht : 1 ≤ t) (hs : s = 4*t)
    (M : CliqueModel (H.graph Set.univ) s) (e : LabeledEdges A s ≃ ↥R)
    (inc : ∀ a, H.tail (e a) ∈ M.branch a.1.val.1 ∧ H.head (e a) ∈ M.branch a.1.val.2)
    (X : Set U) (small : X.ncard < t) : H.Majority R X (geelenGerards_aux_core M X) := by
  obtain ⟨block,a,_,clean⟩ := geelenGerards_aux_trim M (X := X) (m := 3*t+1) (by omega) (by omega)
  let lift (b : LabeledEdges A (3*t+1)) : LabeledEdges A s :=
    (⟨(a b.1.val.1,a b.1.val.2),a.injective.ne b.1.property⟩,b.2)
  have inj : Injective lift := by
    intro b c eq
    exact Prod.ext (Subtype.ext (Prod.ext (a.injective (congrArg (fun x ↦ x.1.val.1) eq))
      (a.injective (congrArg (fun x ↦ x.1.val.2) eq)))) (congrArg (fun x ↦ x.2) eq)
  let T := {z | z ∈ R ∧ H.tail z ∈ geelenGerards_aux_core M X ∧ H.head z ∈ geelenGerards_aux_core M X}
  have sub : Set.range (Subtype.val ∘ e ∘ lift) ⊆ T := by
    rintro _ ⟨b,rfl⟩
    let z := e (lift b)
    obtain ⟨ht,hh⟩ := inc (lift b)
    have adj : (H.graph Set.univ).Adj (H.tail z) (H.head z) :=
      ⟨fun eq ↦ Set.disjoint_left.mp (M.disjoint (lift b).1.property) ht (eq.symm ▸ hh),
        .inl ⟨z,Set.mem_univ _,rfl,rfl⟩⟩
    exact ⟨z.property,geelenGerards_aux_inCore M (clean _).1 (clean _).1 (lift b).1.property ht hh adj,
      geelenGerards_aux_inCore M (clean _).1 (clean _).1 (lift b).1.property.symm hh ht adj.symm⟩
  have count := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective (Subtype.val_injective.comp (e.injective.comp inj))] at count
  refine ⟨block,lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 count)⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_congr e,geelenGerards_aux_card,geelenGerards_aux_card,← Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ Nat.card_pos
  subst s
  have lhs : 4*t ≤ 4*t*(4*t) := Nat.le_mul_of_pos_right _ (by omega)
  have rhs : 3*t+1 ≤ (3*t+1)*(3*t+1) := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith [Nat.sub_add_cancel lhs,Nat.sub_add_cancel rhs]

theorem geelenGerards_aux_forget {I : Type} (A : AddSubgroup G) (R : Set E) (φ : U → G)
    (C : I → Set U) (apart : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (conn : ∀ i, ((geelenGerards_aux_net H φ).induce (C i)).Connected) (links : geelenGerards_aux_links H A R φ C) :
    (∀ i, ((H.graph Set.univ).induce (C i)).Connected) ∧
      Pairwise fun i j ↦ Adjacent (H.graph Set.univ) (C i) (C j) := by
  constructor
  · intro i
    apply (conn i).mono
    intro x y h
    refine ⟨h.1,?_⟩
    rcases h.2 with ⟨e,_,t,s⟩ | ⟨e,_,t,s⟩
    · exact .inl ⟨e,Set.mem_univ _,t,s⟩
    exact .inr ⟨e,Set.mem_univ _,t,s⟩
  intro i j ne
  obtain ⟨e,_,ht,hh,_⟩ := links i j ne _ A.zero_mem
  exact ⟨_,ht,_,hh,fun eq ↦ Set.disjoint_left.mp (apart ne) ht (eq.symm ▸ hh),
    .inl ⟨e,Set.mem_univ _,rfl,rfl⟩⟩

open geelenGerards_aux_Paths

theorem geelenGerards_aux_sub {φ : U → G} :
    geelenGerards_aux_net H φ ≤ H.graph Set.univ := by
  rintro x y ⟨ne,h⟩
  refine ⟨ne,?_⟩
  rcases h with ⟨e,_,t,s⟩|⟨e,_,t,s⟩
  · exact .inl ⟨e,Set.mem_univ _,t,s⟩
  exact .inr ⟨e,Set.mem_univ _,t,s⟩

end
end GroupOptimization.DeltaModularIP
end
