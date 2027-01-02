import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph

section

open GainGraphs
open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

private theorem unbalancedClosedWalks_aux_injective {n : ℕ} (H : SignedGraph V E)
    (e : Fin n → E) (v : Fin n ↪ V)
    (join : ∀ i, H.Joins (e i) (v i) (v (SignedGraph.next i)))
    (neg : ∏ i, H.σ (e i) = -1) : Function.Injective e := by
  by_cases two : n = 2
  · subst n
    rw [Fin.prod_univ_two] at neg
    have ne : e 0 ≠ e 1 := by
      intro eq
      rw [eq,Int.units_mul_self] at neg
      exact (show (1 : ℤˣ) ≠ -1 by decide) neg
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne he).elim | exact (ne he.symm).elim
  intro i j he
  have hi := join i
  have hj := join j
  rw [he] at hi
  have or : v i = v j ∨ (v i = v (SignedGraph.next j) ∧ v j = v (SignedGraph.next i)) := by
    unfold SignedGraph.Joins at hi hj
    grind
  rcases or with h|⟨a,b⟩
  · exact v.injective h
  have casesNext (i : Fin n) : (SignedGraph.next i).val = i.val+1 ∨
      ((SignedGraph.next i).val = 0 ∧ i.val+1 = n) := by
    by_cases h : i.val+1 < n
    · exact Or.inl (Nat.mod_eq_of_lt h)
    have h' : i.val+1 = n := by omega
    exact Or.inr ⟨by simp [SignedGraph.next,h'],h'⟩
  have ea := congrArg Fin.val (v.injective a)
  have eb := congrArg Fin.val (v.injective b)
  have := casesNext i
  have := casesNext j
  apply Fin.ext
  omega

theorem unbalancedClosedWalks_aux_split {A : Type} (H : SignedGraph V E)
    (D : GainMultidigraph V A Unit) (f : A → E) {x : V} (L : List A)
    (hw : Follows D x L x)
    (join : ∀ e ∈ L, H.Joins (f e) (D.tail e) (D.head e))
    (neg : (L.map (H.σ ∘ f)).prod = -1) :
    ∃ Z : H.Cycle, Z.Unbalanced ∧ ∀ i, Z.edge i ∈ L.map f := by
  by_cases hd : (L.map D.tail).Nodup
  · have pos : 0 < L.length := by
      by_contra! h
      simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)] at neg
    have idx := WalkIndices.endpoints hw
    let v : Fin L.length ↪ V := ⟨_,WalkIndices.injective _ hd⟩
    let e := fun i ↦ f (L.get i)
    have follow : ∀ i, H.Joins (e i) (v i) (v (SignedGraph.next i)) := by
        intro i
        have nxt : D.head (L.get i) = D.tail (L.get (SignedGraph.next i)) := by
          by_cases h : i.val + 1 < L.length
          · exact (idx i).2.1 _ (Nat.mod_eq_of_lt h).symm
          have hh : i.val + 1 = L.length := by omega
          exact ((idx i).2.2 hh).trans ((idx _).1 (by simp [SignedGraph.next,hh])).symm
        have hn := join _ (List.get_mem L i)
        rw [nxt] at hn
        exact hn
    have prod : ∏ i, H.σ (e i) = -1 := (Fin.prod_univ_fun_getElem L (H.σ ∘ f)).trans neg
    let Z : H.Cycle := ⟨L.length,pos,v,⟨e,unbalancedClosedWalks_aux_injective H e v follow prod⟩,follow⟩
    refine ⟨Z,?_,fun i ↦ List.mem_map.mpr ⟨_,List.get_mem L i,rfl⟩⟩
    exact (Fin.prod_univ_fun_getElem L (H.σ ∘ f)).trans neg
  obtain ⟨P,e,M,g,Q,rfl,eq⟩ := GainGraphs.duplicate_tails L hd
  obtain ⟨y,hp,he,hr⟩ := (follows_append _ _).mp hw
  obtain ⟨z,hm,hg⟩ := (follows_append _ _).mp hr
  have hq : D.tail g = z ∧ Follows D (D.head g) Q x := hg
  obtain rfl : y = z := he.symm.trans (eq.trans hq.1)
  have sub₁ : (e::M).Sublist (P ++ e :: (M ++ g :: Q)) :=
    (List.Sublist.cons_cons _ (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
  have sub₂ : (P ++ g :: Q).Sublist (P ++ e :: (M ++ g :: Q)) :=
    ((List.sublist_append_right _ _).cons _).append_left _
  rcases Int.units_eq_one_or ((e::M).map (H.σ ∘ f)).prod with h|h
  · have sign : ((P ++ g::Q).map (H.σ ∘ f)).prod = -1 := by
      rw [← neg,show (P ++ e :: (M ++ g::Q)) = P ++ (e::M) ++ (g::Q) by simp]
      simp only [List.map_append,List.prod_append,h,mul_one]
    obtain ⟨Z,hz,sub⟩ := unbalancedClosedWalks_aux_split H D f (P ++ g::Q)
      ((follows_append _ _).mpr ⟨_,hp,hg⟩)
      (fun _ h ↦ join _ (sub₂.subset h)) sign
    exact ⟨Z,hz,fun i ↦ (sub₂.map f).subset (sub i)⟩
  obtain ⟨Z,hz,sub⟩ := unbalancedClosedWalks_aux_split H D f (e::M) (x := y) ⟨he,hm⟩
     (fun _ h ↦ join _ (sub₁.subset h)) h
  exact ⟨Z,hz,fun i ↦ (sub₁.map f).subset (sub i)⟩
termination_by L.length
decreasing_by
  all_goals subst_vars; simp
  omega

def unbalancedClosedWalks_aux_graph (V E : Type) :
    GainMultidigraph V (E × V × V) Unit where
  tail e := e.2.1
  head e := e.2.2
  gain _ := ()

theorem unbalancedClosedWalks_aux_signs (H : PortGraph V E R G) (X : Set V)
    (no : ¬ H.UnbalancedIn X) : ∃ s : X → ℤˣ,
      ∀ (e : E) (v w : X), H.Joins e v w → H.σ e = s v * s w := by
  let D := unbalancedClosedWalks_aux_graph V E
  let ok := fun a : E × V × V ↦ H.Joins a.1 a.2.1 a.2.2 ∧ a.2.1 ∈ X ∧ a.2.2 ∈ X
  let path := fun (x y : X) (L : List (E × V × V)) ↦ Follows D x.val L y.val ∧ ∀ a ∈ L, ok a
  let adj := fun x y : X ↦ ∃ e, H.Joins e x.val y.val
  let conn := Relation.ReflTransGen adj
  have sym {x y : X} (h : conn x y) : conn y x := by
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨e,he⟩ := e
      exact .head ⟨e,Or.symm he⟩ ih
  have existsPath {x y : X} (h : conn x y) : ∃ L, path x y L := by
    induction h with
    | refl => exact ⟨[],rfl,by simp⟩
    | @tail a b _ e ih =>
      obtain ⟨L,hl,good⟩ := ih
      obtain ⟨e,he⟩ := e
      refine ⟨L ++ [(e,a.val,b.val)],(follows_append _ _).mpr ⟨_,hl,rfl,rfl⟩,?_⟩
      intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact good _ h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨he,a.property,b.property⟩
  let sign := fun L : List (E × V × V) ↦ (L.map (H.σ ∘ Prod.fst)).prod
  have closed {x : X} {L} (h : path x x L) : sign L = 1 := by
    refine (Int.units_eq_one_or _).resolve_right fun neg ↦ no ?_
    obtain ⟨Z,hz,sub⟩ := unbalancedClosedWalks_aux_split H.toSignedGraph D Prod.fst L h.1
      (fun e he ↦ (h.2 e he).1) neg
    refine ⟨Z,hz,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (sub i)
    obtain ⟨he,ht,hu⟩ := h.2 a ha
    have hj := Z.follows i
    rw [← ea] at hj
    unfold SignedGraph.Joins at he hj
    grind
  have agree {x y : X} {L M} (hl : path x y L) (hm : path y x M) : sign L = sign M := by
    have h := closed (x := x) (L := L ++ M) ⟨(follows_append _ _).mpr ⟨_,hl.1,hm.1⟩,
      fun a ha ↦ (List.mem_append.mp ha).elim (hl.2 a) (hm.2 a)⟩
    have e : sign L * sign M = 1 := by simpa [sign] using h
    exact mul_right_cancel (e.trans (Int.units_mul_self _).symm)
  let st : Setoid X := ⟨conn,fun _ ↦ .refl,fun h ↦ sym h,fun h g ↦ h.trans g⟩
  let root (v : X) := (Quotient.mk st v).out
  have hr (v) : conn (root v) v := Quotient.exact (Quotient.out_eq (Quotient.mk st v))
  choose L hl using fun v ↦ existsPath (hr v)
  refine ⟨fun v ↦ sign (L v),?_⟩
  intro e v w he
  have eq : root v = root w := congrArg Quotient.out
    (show Quotient.mk st v = Quotient.mk st w from Quotient.sound
      (show conn v w from .single ⟨e,he⟩))
  obtain ⟨M,hm⟩ := existsPath (sym (hr w))
  have h : path (root w) w (L v ++ [(e,v.val,w.val)]) := by
    rw [← eq]
    refine ⟨(follows_append _ _).mpr ⟨_,(hl v).1,rfl,rfl⟩,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact (hl v).2 a h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨he,v.property,w.property⟩
  have e' : sign (L v) * H.σ e = sign (L w) := by
    simpa [sign] using (agree h hm).trans (agree (hl w) hm).symm
  change H.σ e = sign (L v) * sign (L w)
  rw [← e',← mul_assoc,Int.units_mul_self,one_mul]

theorem unbalancedClosedWalks_aux_colors (H : PortGraph V E R G) (X : Set V)
    (no : ¬ H.UnbalancedIn X) :
    ∃ (s : V → ℤˣ) (c : Node E R → ℤˣ), (∀ x, c (mate x) = -c x) ∧
      ∀ x, IsEnd x → H.vertex x ∈ X → c x = H.sign x * s (H.vertex x) := by
  obtain ⟨σ,hσ⟩ := unbalancedClosedWalks_aux_signs H X no
  let s (v : V) := if h : v ∈ X then σ ⟨v,h⟩ else 1
  let d (x : Node E R) := H.sign x * s (H.vertex x)
  let z (o : Object E R) := if H.vertex (o,false) ∈ X then d (o,false) else - d (o,true)
  let c (x : Node E R) := if x.2 then -z x.1 else z x.1
  refine ⟨s,c,?_,?_⟩
  · rintro ⟨o,b⟩
    cases b <;> simp [mate,c]
  rintro ⟨o,b⟩ he hx
  change c (o,b) = d (o,b)
  cases b
  · simp [c,z,hx]
  by_cases h : H.vertex (o,false) ∈ X
  case neg => simp [c,z,h]
  simp only [c,z,h,ite_true]
  cases o with
  | inr f => exact (he ⟨f,rfl⟩).elim
  | inl e =>
    change H.left e ∈ X at h
    change H.right e ∈ X at hx
    have eq : -(H.ε e * H.ε' e) = s (H.left e) * s (H.right e) := by
      simpa only [s,dite_eq_left h,dite_eq_left hx,SignedGraph.σ] using
        hσ e ⟨_,h⟩ ⟨_,hx⟩ (Or.inl ⟨rfl,rfl⟩)
    change -(H.ε e * s (H.left e)) = H.ε' e * s (H.right e)
    apply mul_right_cancel (b := H.ε e * s (H.right e))
    rw [neg_mul,mul_mul_mul_comm,Int.units_mul_self,one_mul,← eq,neg_neg,
      mul_mul_mul_comm,Int.units_mul_self,mul_one,mul_comm]

end
end GroupOptimization.DeltaModularIP.Cut
end
