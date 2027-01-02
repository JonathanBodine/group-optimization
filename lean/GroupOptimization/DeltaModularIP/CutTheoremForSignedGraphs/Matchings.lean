import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.MatchingsHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Pfaffians

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

section

variable (H : PortGraph V E R G)

private theorem matchings_aux_base_iff (a : H.Link) :
    a ∉ H.transitions ↔ a = matchings_aux_base H a.val.1.1 := by
  constructor
  · intro n
    obtain ⟨e,m⟩ := a.property.resolve_right n
    apply Subtype.ext
    change a.val = ((a.val.1.1,false),(a.val.1.1,true))
    exact Prod.ext (Prod.ext rfl e) (by rw [m]; simp [mate,e])
  intro eq t
  have h : H.Turn a.val.1 a.val.2 := t.1
  rw [eq] at h
  exact (characterSumsOfPfaffians_aux_end H (a.val.1.1,false)).1 h

private abbrev matchings_aux_inc (x : Node E R) (a : H.Link) : Prop := a.val.1 = x ∨ a.val.2 = x

private theorem matchings_aux_leaf (a : H.Link) (f : R) :
    matchings_aux_inc H (leaf f) a ↔ a = matchings_aux_base H (.inr f) := by
  constructor
  · intro e
    have n : a ∉ H.transitions := by
      intro t
      exact e.elim (fun h ↦ t.1.1 ⟨f,h.symm⟩) (fun h ↦ t.1.2.1 ⟨f,h.symm⟩)
    obtain ⟨b,h⟩ := a.property.resolve_right n
    have hf : a.val.1.1 = Sum.inr f := by
      rcases e with e|e
      · rw [e]; rfl
      rw [h] at e
      exact congrArg Prod.fst e
    exact ((matchings_aux_base_iff H a).mp n).trans (congrArg _ hf)
  rintro rfl
  exact Or.inr rfl

variable [Fintype E] [Fintype R]

private theorem matchings_aux_sel (M : Finset H.Link) (o : Object E R) :
    o ∈ H.selected M ↔ matchings_aux_base H o ∉ M := by
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and]
  exact not_congr ⟨fun ⟨a,h,e⟩ ↦ (show a = matchings_aux_base H o from Subtype.ext e) ▸ h,
    fun h ↦ ⟨_,h,rfl⟩⟩

private theorem matchings_aux_ports {F : Set R} {M : Finset H.Link} (h : H.Perfect F M) :
    ports (H.selected M) = F := by
  ext f
  change Sum.inr f ∈ H.selected M ↔ _
  rw [matchings_aux_sel]
  have e := h (leaf f)
  have g : leaf f ∈ (leaf (E := E)) '' F ↔ f ∈ F := by simp [leaf]
  have eq : M.filter (fun a ↦ a.val.1 = leaf f ∨ a.val.2 = leaf f) =
      M.filter (fun a ↦ a = matchings_aux_base H (.inr f)) := by
    apply Finset.filter_congr
    exact fun a _ ↦ matchings_aux_leaf H a f
  rw [eq,g] at e
  by_cases hf : f ∈ F <;> by_cases hm : matchings_aux_base H (.inr f) ∈ M <;>
    simp [hf,Finset.filter_eq',hm] at e ⊢

private theorem matchings_aux_sum {F : Set R} {M : Finset H.Link} (h : H.Perfect F M)
    [AddCommGroup K] (g : Node E R → K) (hg : ∀ f, g (leaf f) = 0) :
    ∑ o ∈ H.selected M, ∑ b : Bool, g (o,b) =
      ∑ a ∈ M, if a ∈ H.transitions then g a.val.1 + g a.val.2 else 0 := by
  let U := fun a : H.Link ↦ g a.val.1 + g a.val.2
  have all : ∑ o, ∑ b : Bool, g (o,b) = ∑ a ∈ M, U a := by
    rw [← Fintype.sum_prod_type (fun x : Node E R ↦ g x)]
    have step (x : Node E R) : g x =
        ∑ a ∈ M, if matchings_aux_inc H x a then g x else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const]
      change g x = (M.filter (fun a ↦ a.val.1 = x ∨ a.val.2 = x)).card • g x
      rw [h x]
      split
      · rename_i hx
        obtain ⟨f,_,rfl⟩ := hx
        simp [hg]
      simp
    rw [Finset.sum_congr rfl (fun x _ ↦ step x),Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ne : a.val.1 ≠ a.val.2 := by
      intro e
      have l : H.IsLink a.val.1 a.val.2 := a.property
      rw [e] at l
      exact characterSumsOfPfaffians_aux_asymm H _ _ l l
    have ei (x) : (if matchings_aux_inc H x a then g x else 0) =
        (if a.val.1 = x then g x else 0) + (if a.val.2 = x then g x else 0) := by
      unfold matchings_aux_inc
      by_cases h : a.val.1 = x
      · subst x
        simp [ne.symm]
      simp [h]
    simp_rw [ei,Finset.sum_add_distrib]
    simp [U]
  have sub : ∑ o ∈ (H.selected M)ᶜ, ∑ b : Bool, g (o,b) =
      ∑ a ∈ M.filter (fun a ↦ a ∉ H.transitions), U a := by
    apply Finset.sum_bij (fun o _ ↦ matchings_aux_base H o)
    · intro o ho
      exact Finset.mem_filter.mpr ⟨by simpa [matchings_aux_sel] using ho,
        (matchings_aux_base_iff H _).mpr rfl⟩
    · intro o _ p _ e
      exact congrArg (fun a : H.Link ↦ a.val.1.1) e
    · intro a ha
      obtain ⟨ha,ht⟩ := Finset.mem_filter.mp ha
      have e := (matchings_aux_base_iff H a).mp ht
      exact ⟨a.val.1.1,by simpa [matchings_aux_sel] using e ▸ ha,e.symm⟩
    · intro o _
      simp [U,matchings_aux_base,add_comm]
  apply add_right_cancel (b := ∑ o ∈ (H.selected M)ᶜ, ∑ b : Bool, g (o,b))
  rw [Finset.sum_add_sum_compl,all,sub,← Finset.sum_filter]
  exact (Finset.sum_filter_add_sum_filter_not M (· ∈ H.transitions) U).symm

private theorem matchings_aux_sound {F : Set R} {M : Finset H.Link} (h : H.Perfect F M) :
    H.Selection (H.selected M) := by
  intro v
  let g := fun x ↦ if IsEnd x ∧ H.vertex x = v then (H.sign x : ℤ) else 0
  have gl (f : R) : g (leaf f) = 0 := ite_eq_right (fun p ↦ p.1 ⟨f,rfl⟩)
  rw [matchings_aux_sum H h g gl]
  apply Finset.sum_eq_zero
  intro a _
  split
  · rename_i t
    have e : H.Turn a.val.1 a.val.2 := t.1
    simp [g,e.1,e.2.1,e.2.2.1,e.2.2.2]
    split <;> simp
  rfl

private theorem matchings_aux_label [AddCommGroup G] {F : Set R} {M : Finset H.Link}
    (h : H.Perfect F M) : ∑ o ∈ H.selected M, H.γ o = ∑ a ∈ M, H.linkLabel a := by
  have e (o : Object E R) : H.γ o = ∑ b : Bool, H.nodeLabel (o,b) := by
    cases o <;> simp [nodeLabel,add_comm]
  rw [Finset.sum_congr rfl (fun o _ ↦ e o),matchings_aux_sum H h H.nodeLabel (fun _ ↦ rfl)]
  rfl

private def matchings_aux_side (D : Finset (Object E R)) (v : V) (s : ℤˣ) :=
  Finset.univ.filter (fun x : Node E R ↦
    x.1 ∈ D ∧ IsEnd x ∧ H.vertex x = v ∧ H.sign x = s)

private theorem matchings_aux_pair (D : Finset (Object E R)) (hd : H.Selection D) (v : V) :
    Nonempty (↥(matchings_aux_side H D v 1) ≃ ↥(matchings_aux_side H D v (-1))) := by
  apply Fintype.card_eq.mp
  rw [Fintype.card_coe,Fintype.card_coe]
  let F := fun s (x : Node E R) ↦ x.1 ∈ D ∧ IsEnd x ∧ H.vertex x = v ∧ H.sign x = s
  have sum (s : ℤˣ) : ((matchings_aux_side H D v s).card : ℤ) =
      ∑ x : Node E R, if F s x then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  suffices ((matchings_aux_side H D v 1).card : ℤ) -
      (matchings_aux_side H D v (-1)).card = 0 by omega
  rw [sum,sum,← Finset.sum_sub_distrib,Fintype.sum_prod_type]
  conv_rhs => rw [← hd v]
  rw [← Finset.sum_subset (Finset.subset_univ D)]
  · apply Finset.sum_congr rfl
    intro o ho
    apply Finset.sum_congr rfl
    intro b _
    rcases Int.units_eq_one_or (H.sign (o,b)) with h|h <;>
      simp [F,ho,h,show (1 : ℤˣ) ≠ -1 by decide,show (-1 : ℤˣ) ≠ 1 by decide,neg_ite]
  intro o _ ho
  simp [F,ho]

private theorem matchings_aux_back (D : Finset (Object E R)) (hd : H.Selection D) :
    ∃ M, H.Perfect (ports D) M ∧ H.selected M = D := by
  let A := matchings_aux_side H D
  let p (v : V) := (matchings_aux_pair H D hd v).some
  let shape := fun (x : Node E R) s ↦ x.1 ∈ D ∧ IsEnd x ∧ H.sign x = s
  have state {v : V} {s : ℤˣ} (x : A v s) : shape x.val s ∧ H.vertex x.val = v := by
    obtain ⟨hx,e,g,h⟩ := (Finset.mem_filter.mp x.property).2
    exact ⟨⟨hx,e,h⟩,g⟩
  let link (v : V) (x : A v 1) : H.Link :=
    ⟨(x.val,(p v x).val),Or.inr (by
      obtain ⟨⟨_,hx,sx⟩,ex⟩ := state x
      obtain ⟨⟨_,hy,sy⟩,ey⟩ := state (p v x)
      exact ⟨⟨hx,hy,ex.trans ey.symm,by rw [sx,sy,neg_neg]⟩,sx⟩)⟩
  let M := Finset.univ.filter fun a : H.Link ↦
    (∃ o ∉ D, a = matchings_aux_base H o) ∨ ∃ v x, a = link v x
  have base (o) : matchings_aux_base H o ∈ M ↔ o ∉ D := by
    unfold M
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,⟨z,hz,e⟩|⟨v,x,e⟩⟩
      · exact (show o = z from congrArg (fun a : H.Link ↦ a.val.1.1) e).symm ▸ hz
      have bad := (matchings_aux_base_iff H (matchings_aux_base H o)).mpr rfl
      rw [e] at bad
      exact (bad (by
        obtain ⟨⟨_,hx,sx⟩,ex⟩ := state x
        obtain ⟨⟨_,hy,sy⟩,ey⟩ := state (p v x)
        exact ⟨⟨hx,hy,ex.trans ey.symm,by
          change H.sign x.val = -H.sign (p v x).val
          rw [sx,sy,neg_neg]⟩,sx⟩)).elim
    exact fun ho ↦ ⟨Finset.mem_univ _,Or.inl ⟨o,ho,rfl⟩⟩
  have sel : H.selected M = D := by ext o; simp [matchings_aux_sel,base]
  refine ⟨M,?_,sel⟩
  intro x
  by_cases hx : IsEnd x
  · rw [ite_eq_right (show x ∉ leaf '' ports D from fun h ↦ hx (Set.image_subset_range _ _ h)),
      Finset.card_eq_one_iff_existsUnique]
    have pick {a : H.Link} (ha : a ∈ M.filter (matchings_aux_inc H x)) :
        (x.1 ∉ D ∧ a = matchings_aux_base H x.1) ∨
        ∃ (v : V) (b : A v 1), a = link v b ∧ (b.val = x ∨ (p v b).val = x) := by
      obtain ⟨m,he⟩ := Finset.mem_filter.mp ha
      rcases (Finset.mem_filter.mp m).2 with ⟨o,ho,rfl⟩|⟨v,b,rfl⟩
      · left
        rcases he with rfl|rfl <;> exact ⟨ho,rfl⟩
      exact Or.inr ⟨v,b,rfl,he⟩
    by_cases ho : x.1 ∈ D
    · let v := H.vertex x
      rcases Int.units_eq_one_or (H.sign x) with s|s
      · let y : A v 1 := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hx,rfl,s⟩⟩
        refine ⟨link v y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr ⟨v,y,rfl⟩⟩,Or.inl rfl⟩,fun a ha ↦ ?_⟩
        obtain ⟨w,b,rfl,h|h⟩ := (pick ha).resolve_left (fun h ↦ h.1 ho)
        · have e : v = w := by rw [← (state b).2,h]
          subst w
          exact congrArg (link v) (Subtype.ext h)
        have e := (state (p w b)).1.2.2
        rw [h,s] at e
        exact (show (1 : ℤˣ) ≠ -1 by decide) e |>.elim
      · let y : A v (-1) := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hx,rfl,s⟩⟩
        refine ⟨link v ((p v).symm y),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Or.inr ⟨v,_,rfl⟩⟩,Or.inr
            (congrArg Subtype.val ((p v).apply_symm_apply y))⟩,fun a ha ↦ ?_⟩
        obtain ⟨w,b,rfl,h|h⟩ := (pick ha).resolve_left (fun h ↦ h.1 ho)
        · have e := (state b).1.2.2
          rw [h,s] at e
          exact (show (-1 : ℤˣ) ≠ 1 by decide) e |>.elim
        have e : v = w := by rw [← (state (p w b)).2,h]
        subst w
        exact congrArg (link v) ((p v).eq_symm_apply.mpr (Subtype.ext h))
    refine ⟨matchings_aux_base H x.1,Finset.mem_filter.mpr ⟨(base _).mpr ho,?_⟩,fun a ha ↦ ?_⟩
    · rcases x with ⟨o,_|_⟩
      · exact Or.inl rfl
      exact Or.inr rfl
    rcases pick ha with h|⟨v,b,_,h|h⟩
    · exact h.2
    · exact (ho (h ▸ (state b).1.1)).elim
    exact (ho (h ▸ (state (p v b)).1.1)).elim
  obtain ⟨f,rfl⟩ := not_not.mp hx
  have eq : M.filter (fun a ↦ a.val.1 = leaf f ∨ a.val.2 = leaf f) =
      M.filter (fun a ↦ a = matchings_aux_base H (.inr f)) :=
    Finset.filter_congr fun a _ ↦ matchings_aux_leaf H a f
  have g : leaf f ∈ (leaf (E := E)) '' ports D ↔ f ∈ ports D := by simp [leaf]
  rw [eq,g,Finset.filter_eq']
  by_cases h : Sum.inr f ∈ D <;> simp [base,ports,h]

end

private theorem matchings_aux_noReturn (r : Node E R → Node E R → Prop)
    (sym : ∀ {x y}, r x y → r (mate y) (mate x))
    (uniq : ∀ {x y z}, r x y → r x z → y = z)
    (ne : ∀ x, ¬ r x (mate x)) (x : Node E R) (L : List (Node E R))
    (h : (x :: L).IsChain r) (e : (x :: L).getLast? = some (mate x)) : False := by
  cases L with
  | nil =>
    have he : x = mate x := Option.some.inj e
    have a := congrArg Prod.snd he
    simp [mate] at a
  | cons y l =>
    obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h
    cases l with
    | nil =>
      exact ne x ((show y = mate x from Option.some.inj e) ▸ a)
    | cons z l =>
      obtain ⟨M,g⟩ := List.getLast?_eq_some_iff.mp
        (show (z :: l).getLast? = some (mate x) by simpa using e)
      rw [g,← List.cons_append] at b
      let t := (y :: M).getLast (by simp)
      have a' : r t (mate x) := b.rel_getLast_head_of_append (by simp) (by simp)
      have eq := uniq a (by simpa only [walkDigraph_aux_mate] using sym a' : r x (mate t))
      have sm : M.length < (y :: z :: l).length := by
        have len := congrArg List.length g
        simp at len ⊢
        omega
      exact matchings_aux_noReturn r sym uniq ne y M b.left_of_append
        ((List.getLast?_eq_getLast_of_ne_nil (by simp)).trans
          (congrArg some (show t = mate y by rw [eq,walkDigraph_aux_mate])))
termination_by L.length
decreasing_by
  subst_vars
  exact sm

private theorem matchings_aux_walk [Fintype E] [Fintype R] (H : PortGraph V E R G)
    (f g : R) (M : Finset H.Link) (h : H.Perfect {f,g} M) :
    ∃ w, H.PortWalk w ∧ w.head? = some (mate (leaf f)) ∧ w.getLast? = some (leaf g) := by
  let r := fun x y ↦ ∃ a ∈ M, a ∈ H.transitions ∧
    (a.val = (x,mate y) ∨ a.val = (mate y,x))
  have sym {x y} (e : r x y) : r (mate y) (mate x) := by
    obtain ⟨a,ha,t,u⟩ := e
    exact ⟨a,ha,t,by rw [walkDigraph_aux_mate]; exact u.symm⟩
  have turn {x y} (e : r x y) : H.Turn x (mate y) := by
    obtain ⟨a,_,t,p⟩ := e
    have u : H.Turn a.val.1 a.val.2 := t.1
    rcases p with p|p <;> rw [p] at u
    · exact u
    exact ⟨u.2.1,u.1,u.2.2.1.symm,by rw [u.2.2.2,neg_neg]⟩
  have ne (x) : ¬ r x (mate x) := by
    rintro ⟨a,_,_,e⟩
    rw [walkDigraph_aux_mate,or_self] at e
    have t : H.IsLink a.val.1 a.val.2 := a.property
    rw [e] at t
    exact characterSumsOfPfaffians_aux_asymm H _ _ t t
  have unique {x : Node E R} {a b : H.Link} (ha : a ∈ M) (hb : b ∈ M)
      (ea : matchings_aux_inc H x a) (eb : matchings_aux_inc H x b) : a = b := by
    have le : (M.filter (matchings_aux_inc H x)).card ≤ 1 := by
      rw [show (M.filter (matchings_aux_inc H x)).card = _ from h x]
      split <;> decide
    exact Finset.card_le_one.mp le _ (Finset.mem_filter.mpr ⟨ha,ea⟩) _ (Finset.mem_filter.mpr ⟨hb,eb⟩)
  have uniq {x y z} (u : r x y) (v : r x z) : y = z := by
    obtain ⟨a,ha,_,e⟩ := u
    obtain ⟨b,hb,_,e'⟩ := v
    have ea : matchings_aux_inc H x a := by unfold matchings_aux_inc; rcases e with e|e <;> simp [e]
    have eb : matchings_aux_inc H x b := by unfold matchings_aux_inc; rcases e' with e|e <;> simp [e]
    cases unique ha hb ea eb
    have eq : mate y = mate z := by grind
    simpa only [walkDigraph_aux_mate] using congrArg mate eq
  have sel {a : H.Link} (ha : a ∈ M) (t : a ∈ H.transitions) {x} (m : matchings_aux_inc H x a) :
      x.1 ∈ H.selected M := by
    rw [matchings_aux_sel]
    intro hm
    have b : matchings_aux_inc H x (matchings_aux_base H x.1) := by
      rcases x with ⟨o,_|_⟩
      · exact Or.inl rfl
      exact Or.inr rfl
    have e := unique ha hm m b
    rw [e] at t
    exact (matchings_aux_base_iff H _).mpr rfl t
  let S := {x | Relation.ReflTransGen r (mate (leaf f)) x}
  have start : mate (leaf f) ∈ S := Relation.ReflTransGen.refl
  have reach : leaf g ∈ S := by
    by_contra hn
    have next (x : S) : ∃ y : S, r x.val y.val := by
      have s : x.val.1 ∈ H.selected M := by
        obtain ⟨x,hx⟩ := x
        change x.1 ∈ H.selected M
        cases (show Relation.ReflTransGen r (mate (leaf f)) x from hx) with
        | refl =>
          change f ∈ ports (H.selected M)
          rw [matchings_aux_ports H h]
          simp
        | tail _ e =>
          obtain ⟨a,ha,t,p⟩ := e
          exact sel ha t (x := mate x) (by
            unfold matchings_aux_inc
            rcases p with p|p <;> simp [p])
      have keep : x.val ∉ leaf '' ({f,g} : Set R) := by
        rintro ⟨z,hz,e⟩
        rcases Set.mem_insert_iff.mp hz with hf|hz
        · subst z
          obtain ⟨L,b,l⟩ := List.exists_isChain_cons_of_relationReflTransGen
            (show Relation.ReflTransGen r (mate (leaf f)) x.val from x.property)
          exact matchings_aux_noReturn r sym uniq ne _ L b (by
            rw [List.getLast?_eq_getLast_of_ne_nil (by simp),l,walkDigraph_aux_mate,e])
        change z = g at hz
        exact hn (by rw [← hz,e]; exact x.property)
      have cov := h x.val
      rw [ite_eq_right keep] at cov
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (M.filter (matchings_aux_inc H x.val)).card from Nat.zero_lt_one.trans_eq cov.symm)
      obtain ⟨ha,m⟩ := Finset.mem_filter.mp ha
      have t : a ∈ H.transitions := by
        by_contra nt
        have e := (matchings_aux_base_iff H a).mp nt
        have ex : x.val.1 = a.val.1.1 := by
          obtain ⟨_,u⟩ := a.property.resolve_right nt
          rcases m with m|m <;> rw [← m]
          rw [u]; rfl
        exact (matchings_aux_sel H _ _).mp s (by rw [ex,← e]; exact ha)
      obtain ⟨y,hy⟩ : ∃ y, r x.val y := by
        rcases m with m|m
        · exact ⟨mate a.val.2,a,ha,t,Or.inl (by rw [walkDigraph_aux_mate,← m])⟩
        exact ⟨mate a.val.1,a,ha,t,Or.inr (by rw [walkDigraph_aux_mate,← m])⟩
      exact ⟨⟨y,Relation.ReflTransGen.tail x.property hy⟩,hy⟩
    choose φ edge using next
    have inj : Function.Injective φ := by
      intro x y e
      have a := sym (edge x)
      rw [e] at a
      exact Subtype.ext (by simpa only [walkDigraph_aux_mate] using congrArg mate (uniq a (sym (edge y))))
    obtain ⟨x,e⟩ := Finite.surjective_of_injective inj ⟨_,start⟩
    have a := edge x
    rw [e] at a
    have bad := (turn a).2.1
    exact bad ⟨f,(walkDigraph_aux_mate _).symm⟩
  obtain ⟨L,ch,last⟩ := List.exists_isChain_cons_of_relationReflTransGen
    (show Relation.ReflTransGen r (mate (leaf f)) (leaf g) from reach)
  have he := (List.getLast?_eq_getLast_of_ne_nil (by simp)).trans (congrArg some last)
  exact ⟨_,⟨⟨f,rfl⟩,⟨g,he⟩,ch.imp (fun _ _ ↦ turn)⟩,rfl,he⟩

private theorem matchings_aux_contract [DecidableEq I] [BEq I] [LawfulBEq I] (L : List I) (h : L.Nodup) :
    ∃ s : I → ℤˣ, ∀ {K : Type} [Field K] (f : I → K) (g : List I → K),
      Wick.contract f g L = ∑ y ∈ L.toFinset, ((s y : ℤ) : K) * f y * g (L.erase y) := by
  induction L with
  | nil => exact ⟨fun _ ↦ 1,by intros; simp [Wick.contract]⟩
  | cons x L ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    obtain ⟨s,hs⟩ := ih hl
    refine ⟨fun y ↦ if x = y then 1 else -s y,?_⟩
    intro K _ f g
    rw [Wick.contract,hs,List.toFinset_cons,Finset.sum_insert (by simpa)]
    simp only [ite_true,List.erase_cons_head,Units.val_one,Int.cast_one,one_mul,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    have ne : x ≠ y := fun e ↦ hx (e.symm ▸ List.mem_toFinset.mp hy)
    simp [ne,List.erase_cons_tail]

section

variable (H : PortGraph V E R G)

private def matchings_aux_covers (S : Finset (Node E R)) (M : Finset H.Link) :=
  ∀ x, (M.filter (matchings_aux_inc H x)).card = if x ∈ S then 1 else 0

private def matchings_aux_edge (x y : Node E R) (l : H.Link) :=
  l.val = (x,y) ∨ l.val = (y,x)

private theorem matchings_aux_cover_ne {S : Finset (Node E R)} {M : Finset H.Link}
    (h : matchings_aux_covers H S M) {x} (hx : x ∉ S) {l} (e : matchings_aux_inc H x l) :
    l ∉ M := by
  intro m
  have p := Finset.card_pos.mpr (show (M.filter (matchings_aux_inc H x)).Nonempty from
    ⟨l,Finset.mem_filter.mpr ⟨m,e⟩⟩)
  rw [h,ite_eq_right hx] at p
  exact Nat.lt_irrefl _ p

private theorem matchings_aux_partner {S : Finset (Node E R)} {M : Finset H.Link}
    (h : matchings_aux_covers H S M) (x) (hx : x ∈ S) :
    ∃! y, y ∈ S ∧ y ≠ x ∧ ∃ l ∈ M, matchings_aux_edge H x y l := by
  have c := h x
  rw [ite_eq_left hx] at c
  obtain ⟨l,hl,uniq⟩ := Finset.card_eq_one_iff_existsUnique.mp c
  obtain ⟨m,e⟩ := Finset.mem_filter.mp hl
  obtain ⟨y,hy⟩ : ∃ y, matchings_aux_edge H x y l := by
    rcases e with e|e
    · exact ⟨l.val.2,Or.inl (by rw [← e])⟩
    exact ⟨l.val.1,Or.inr (by rw [← e])⟩
  refine ⟨y,⟨?_,?_,l,m,hy⟩,?_⟩
  · by_contra n
    exact matchings_aux_cover_ne H h n (l := l)
      (by unfold matchings_aux_inc; rcases hy with e|e <;> simp [e]) m
  · rintro rfl
    have t : H.IsLink l.val.1 l.val.2 := l.property
    rw [matchings_aux_edge,or_self] at hy
    rw [hy] at t
    exact characterSumsOfPfaffians_aux_asymm H _ _ t t
  · rintro z ⟨_,_,a,ha,g⟩
    have ha' : matchings_aux_inc H x a := by
      unfold matchings_aux_inc
      rcases g with e|e <;> simp [e]
    cases uniq a (Finset.mem_filter.mpr ⟨ha,ha'⟩)
    unfold matchings_aux_edge at *
    grind

private theorem matchings_aux_insert {S : Finset (Node E R)} {M : Finset H.Link}
    {x y : Node E R} (hx : x ∉ S) (hy : y ∉ S)
    {l : H.Link} (e : matchings_aux_edge H x y l) (n : l ∉ M) :
    matchings_aux_covers H (insert x (insert y S)) (insert l M) ↔ matchings_aux_covers H S M := by
  have inc (z) : matchings_aux_inc H z l ↔ z = x ∨ z = y := by
    unfold matchings_aux_inc
    rcases e with h|h <;> simp [h,eq_comm,or_comm]
  unfold matchings_aux_covers
  apply forall_congr'
  intro z
  rw [Finset.filter_insert]
  by_cases g : z = x ∨ z = y
  · have out : z ∉ S := g.elim (fun h ↦ h.symm ▸ hx) (fun h ↦ h.symm ▸ hy)
    have mem : z ∈ insert x (insert y S) := by simp; tauto
    rw [ite_eq_left ((inc z).mpr g),Finset.card_insert_of_notMem
      (fun h ↦ n (Finset.mem_filter.mp h).1),ite_eq_left mem,ite_eq_right out]
    omega
  rw [ite_eq_right (mt (inc z).mp g)]
  simp [not_or.mp g |>.1,not_or.mp g |>.2]

private theorem matchings_aux_edge_unique {x y : Node E R} {a b : H.Link}
    (e : matchings_aux_edge H x y a) (g : matchings_aux_edge H x y b) : a = b := by
  have h : H.IsLink a.val.1 a.val.2 := a.property
  have k : H.IsLink b.val.1 b.val.2 := b.property
  apply Subtype.ext
  rcases e with e|e <;> rcases g with g|g <;> rw [e,g] <;>
    rw [e] at h <;> rw [g] at k <;>
    exact (characterSumsOfPfaffians_aux_asymm H _ _ h k).elim

variable [AddCommGroup G] [Fintype E] [Fintype R]

private def matchings_aux_term (s : ℤˣ) (χ : AddChar G ℂ) (M : Finset H.Link) : H.𝔽 :=
  ((s : ℤ) : H.𝔽) * algebraMap ℂ H.𝔽 (χ (∑ a ∈ M, H.linkLabel a)) * ∏ a ∈ M, z ℂ a

private theorem matchings_aux_fiber {x y : Node E R} {S : Finset (Node E R)}
    (hx : x ∉ S) (hy : y ∉ S) (c : ℤˣ) (s : Finset H.Link → ℤˣ) :
    ∃ t : Finset H.Link → ℤˣ, ∀ χ : AddChar G ℂ,
      ((c : ℤ) : H.𝔽) * H.T χ x y *
        (∑ M ∈ Finset.univ.filter (matchings_aux_covers H S), matchings_aux_term H (s M) χ M) =
      ∑ M ∈ Finset.univ.filter (matchings_aux_covers H (insert x (insert y S))),
        if ∃ l ∈ M, matchings_aux_edge H x y l then matchings_aux_term H (t M) χ M else 0 := by
  by_cases he : ∃ l, matchings_aux_edge H x y l
  case neg =>
    have a : ¬ H.IsLink x y := fun e ↦ he ⟨⟨(x,y),e⟩,Or.inl rfl⟩
    have b : ¬ H.IsLink y x := fun e ↦ he ⟨⟨(y,x),e⟩,Or.inr rfl⟩
    have n (M : Finset H.Link) : ¬ ∃ l ∈ M, matchings_aux_edge H x y l :=
      fun ⟨l,_,e⟩ ↦ he ⟨l,e⟩
    exact ⟨s,fun χ ↦ by simp [T,a,b,n]⟩
  obtain ⟨l,e⟩ := he
  obtain ⟨r,hr⟩ : ∃ r : ℤˣ, ∀ χ : AddChar G ℂ,
      H.T χ x y = ((r : ℤ) : H.𝔽) * algebraMap ℂ H.𝔽 (χ (H.linkLabel l)) * z ℂ l := by
    have ent (χ) : H.T χ l.val.1 l.val.2 =
        algebraMap ℂ H.𝔽 (χ (H.linkLabel l)) * z ℂ l := by
      simp only [T,Matrix.of_apply,dite_eq_left l.property]
    rcases e with p|p
    · refine ⟨1,fun χ ↦ ?_⟩
      have eq := ent χ
      simpa [p] using eq
    · refine ⟨-1,fun χ ↦ ?_⟩
      have eq := ent χ
      rw [p] at eq
      have sk : H.T χ x y = -H.T χ y x :=
        congrArg (fun A ↦ A y x) (characterSumsOfPfaffians_aux_skew H χ)
      simp [sk,eq]
  refine ⟨fun M ↦ c*r*s (M.erase l),fun χ ↦ ?_⟩
  have inc : matchings_aux_inc H x l := by
    unfold matchings_aux_inc
    rcases e with p|p <;> simp [p]
  have no {M} (h : matchings_aux_covers H S M) := matchings_aux_cover_ne H h hx inc
  rw [Finset.mul_sum,← Finset.sum_filter]
  apply Finset.sum_bij (fun M _ ↦ insert l M)
  · intro M hM
    have h := (Finset.mem_filter.mp hM).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (matchings_aux_insert H hx hy e (no h)).mpr h⟩,l,Finset.mem_insert_self ..,e⟩
  · intro A ha B hb eq
    have n := no (Finset.mem_filter.mp ha).2
    have m := no (Finset.mem_filter.mp hb).2
    simpa [n,m] using congrArg (fun M ↦ Finset.erase M l) eq
  · intro M hm
    obtain ⟨m,a,ha,g⟩ := Finset.mem_filter.mp hm
    have h := (Finset.mem_filter.mp m).2
    cases matchings_aux_edge_unique H e g
    refine ⟨M.erase l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.insert_erase ha⟩
    apply (matchings_aux_insert H hx hy e (Finset.notMem_erase l M)).mp
    rwa [Finset.insert_erase ha]
  intro M hm
  have n := no (Finset.mem_filter.mp hm).2
  simp only [matchings_aux_term,hr,Finset.sum_insert n,Finset.prod_insert n,
    Finset.erase_insert n,AddChar.map_add_eq_mul,map_mul,Units.val_mul,Int.cast_mul]
  ring

private theorem matchings_aux_expand (L : List (Node E R)) (nd : L.Nodup) :
    ∃ s : Finset H.Link → ℤˣ, ∀ χ : AddChar G ℂ, Wick.pf (fun x y ↦ H.T χ x y) L =
      ∑ M ∈ Finset.univ.filter (matchings_aux_covers H L.toFinset),
        matchings_aux_term H (s M) χ M := by
  induction L using (measure List.length).wf.induction with
  | h L ih =>
    cases L with
    | nil =>
      have eq : (Finset.univ.filter (matchings_aux_covers H ∅)) = {∅} := by
        ext M
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro h
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro l
          exact matchings_aux_cover_ne H h (Finset.notMem_empty l.val.1) (Or.inl rfl)
        rintro rfl
        simp [matchings_aux_covers]
      exact ⟨fun _ ↦ 1,fun χ ↦ by rw [List.toFinset_nil,eq]; simp [matchings_aux_term]⟩
    | cons x L =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
      obtain ⟨c,hc⟩ := matchings_aux_contract L hl
      let S := (x :: L).toFinset
      let p := fun (y : Node E R) (M : Finset H.Link) ↦ ∃ l ∈ M, matchings_aux_edge H x y l
      have step (y : Node E R) (hy : y ∈ L.toFinset) :
          ∃ t : Finset H.Link → ℤˣ, ∀ χ : AddChar G ℂ,
            ((c y : ℤ) : H.𝔽) * H.T χ x y * Wick.pf (fun a b ↦ H.T χ a b) (L.erase y) =
              ∑ M ∈ Finset.univ.filter (matchings_aux_covers H S),
                if p y M then matchings_aux_term H (t M) χ M else 0 := by
        have nm : y ∉ (L.erase y).toFinset := by simp [hl.mem_erase_iff]
        have nx : x ∉ (L.erase y).toFinset := by
          exact fun h ↦ hx (List.mem_of_mem_erase (List.mem_toFinset.mp h))
        have eq : S = insert x (insert y (L.erase y).toFinset) := by
          ext z
          simp only [S,List.mem_toFinset,List.mem_cons,Finset.mem_insert,hl.mem_erase_iff]
          have := List.mem_toFinset.mp hy
          grind
        obtain ⟨s,hs⟩ := ih (L.erase y)
          (show (L.erase y).length < (x :: L).length from
            Nat.lt_succ_of_le (List.length_erase_le ..)) (hl.erase _)
        obtain ⟨t,ht⟩ := matchings_aux_fiber H nx nm (c y) s
        exact ⟨t,fun χ ↦ by rw [hs,eq]; exact ht χ⟩
      choose! t ht using step
      have one (M : Finset H.Link) (h : M ∈ Finset.univ.filter (matchings_aux_covers H S)) :
          ∃ y ∈ L.toFinset, p y M ∧ ∀ z ∈ L.toFinset, p z M → z = y := by
        obtain ⟨y,⟨hy,ne,hp⟩,u⟩ := matchings_aux_partner H (Finset.mem_filter.mp h).2 x
          (by simp [S])
        refine ⟨y,by simpa [S,ne] using hy,hp,?_⟩
        intro z hz hp
        exact u z ⟨by simp [S,List.mem_toFinset.mp hz],fun e ↦ hx
          (e ▸ List.mem_toFinset.mp hz),hp⟩
      let : Nonempty (Node E R) := ⟨x⟩
      choose! y hy hp hu using one
      refine ⟨fun M ↦ t (y M) M,fun χ ↦ ?_⟩
      rw [Wick.pf_cons,hc]
      refine (Finset.sum_congr rfl (fun z hz ↦ ht z hz χ)).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M hm ↦ ?_
      rw [Finset.sum_eq_single_of_mem (y M) (hy M hm),ite_eq_left (hp M hm)]
      intro z hz ne
      exact ite_eq_right fun h ↦ ne (hu M hm z hz h)

end

private theorem matchings_aux_forced [DecidableEq I] [BEq I] [LawfulBEq I] [Field K] (L : List I) (nd : L.Nodup)
    (x y : I) (hx : x ∈ L) (hy : y ∈ L) (ne : y ≠ x) :
    ∃ s : ℤˣ, ∀ B : I → I → K, Wick.Skew B → (∀ j ∈ L, j ≠ y → B x j = 0) →
      Wick.pf B L = ((s : ℤ) : K) * B x y * Wick.pf B ((L.erase x).erase y) := by
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem hx
  have nx : x ∉ P := fun h ↦ (List.nodup_append.mp nd).2.2 x h x (by simp) rfl
  have e : (P ++ x :: Q).erase x = P ++ Q := by rw [List.erase_append_right _ nx,List.erase_cons_head]
  have hy' : y ∈ (P ++ Q).toFinset := by rw [List.mem_toFinset,← e,nd.mem_erase_iff]; exact ⟨ne,hy⟩
  have hp : (P ++ Q).Nodup := by rw [← e]; exact nd.erase _
  obtain ⟨t,ht⟩ := matchings_aux_contract _ hp
  refine ⟨(-1)^P.length * t y,fun B sk z ↦ ?_⟩
  rw [Wick.shift sk x P Q,Wick.pf_cons,ht,Finset.sum_eq_single_of_mem y hy',e]
  · simp [mul_assoc]
  · intro j hj n
    have hj' : j ∈ P ++ x :: Q :=
      List.mem_of_mem_erase (a := j) (b := x) (by rw [e]; exact List.mem_toFinset.mp hj)
    rw [z j hj' n,mul_zero,zero_mul]

private theorem matchings_aux_pf [Fintype E] [Fintype R] [AddCommGroup G]
    (H : PortGraph V E R G) [LinearOrder (Node E R)] (χ : AddChar G ℂ) :
    Pf (H.T χ) ≠ 0 ∧ (H.T χ).det ≠ 0 := by
  let B := deletingObjects_aux_B H χ Set.univ
  have hb := deletingObjects_aux_entries H χ Set.univ
  have det := rationalFunctions_aux_lift (deletingObjects_aux_det hb).1
    (deletingObjects_aux_unit H χ Set.univ).ne_zero
  refine ⟨?_,det⟩
  rw [pfaffians_aux_wick]
  let f := fun x y ↦ B x y
  have sk : Wick.Skew f := by
    intro x y
    exact deletingObjects_aux_symm H χ Set.univ _ _
  have nz (L : List (Node E R)) (h : L.Nodup) (p : ∀ x ∈ L, mate x ∈ L) :
      Wick.pf f L ≠ 0 := by
    induction L using (measure List.length).wf.induction with
    | h L ih =>
      cases L with
      | nil => simp
      | cons x L =>
        have ne : mate x ≠ x := fun e ↦ by
          have a := congrArg Prod.snd e
          simp [mate] at a
        have hx := p x (List.mem_cons_self ..)
        obtain ⟨s,eq⟩ := matchings_aux_forced (K := H.𝔽) (x :: L) h x (mate x)
          (by simp) hx ne
        rw [eq f sk (by intro j _ hj; simp [f,B,deletingObjects_aux_B,hj]),List.erase_cons_head]
        refine mul_ne_zero (mul_ne_zero (by exact_mod_cast s.ne_zero)
          (deletingObjects_aux_base H χ Set.univ _)) (ih _ ?_ ((List.nodup_cons.mp h).2.erase _) ?_)
        · exact Nat.lt_succ_of_le List.length_erase_le
        intro y hy
        have hy' : y ≠ mate x ∧ y ∈ L := (List.nodup_cons.mp h).2.mem_erase_iff.mp hy
        have e : mate y ≠ x := fun e ↦ hy'.1 (by rw [← e,walkDigraph_aux_mate])
        have n : mate y ≠ mate x := fun g ↦ (List.nodup_cons.mp h).1
          (by simpa [show x = y by simpa only [walkDigraph_aux_mate] using congrArg mate g.symm]
            using hy'.2)
        exact (List.mem_erase_of_ne n).mpr
          ((List.mem_cons.mp (p y (List.mem_cons_of_mem _ hy'.2))).resolve_left e)
  let M := H.incidentTransitions Set.univ
  let L := (Finset.univ : Finset (Node E R)).sort (· ≤ ·)
  have sub {a b c d : H.𝔽} (h : rationalFunctions_aux_rel M a b)
      (k : rationalFunctions_aux_rel M c d) : rationalFunctions_aux_rel M (a-c) (b-d) := by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact rationalFunctions_aux_add h (rationalFunctions_aux_neg k)
  have rel := Wick.pf_rel (rationalFunctions_aux_rel (K := ℂ) M)
    (by simpa using rationalFunctions_aux_poly M (1 : MvPolynomial H.Link ℂ))
    (rationalFunctions_aux_zero _) rationalFunctions_aux_mul
    sub
    id (fun x y ↦ H.T χ x y) f hb L
  rw [List.map_id] at rel
  exact rationalFunctions_aux_lift rel (nz _ (Finset.sort_nodup ..) (by simp [L]))

section

variable [Field K] [LinearOrder I] [LinearOrder J]

private theorem matchings_aux_reindex [Fintype I] [Fintype J] (M : Matrix I I K) (e : J ≃ I)
    (he : ∀ i j, e i ≤ e j ↔ i ≤ j) :
    Pf (M.submatrix e e) = Pf M := by
  rw [pfaffians_aux_wick,pfaffians_aux_wick]
  have eq := Finset.map_sort e.toEmbedding Finset.univ (· ≤ ·) (· ≤ ·)
    (fun i _ j _ ↦ (he i j).symm)
  rw [Finset.map_univ_equiv] at eq
  rw [← eq,Wick.pf_map]
  rfl

private theorem matchings_aux_delete [Fintype I] [Fintype J] (f : J ↪ I)
    (S : Finset J) (L : List (I ⊕ₗ J)) (hL : L.SortedLT)
    (left : ∀ i, Sum.inlₗ i ∈ L ↔ ∀ j, f j = i → j ∈ S)
    (right : ∀ j, Sum.inrₗ j ∈ L ↔ j ∈ S) :
    ∃ s : ℤˣ, ∀ B : (I ⊕ₗ J) → (I ⊕ₗ J) → K, Wick.Skew B →
      (∀ j i, B (.inrₗ j) (.inlₗ i) = if f j = i then -1 else 0) →
      (∀ j k, B (.inrₗ j) (.inrₗ k) = 0) →
      Wick.pf B L = ((s : ℤ) : K) *
        Pf (Matrix.of fun i j : ↥((Set.range f)ᶜ) ↦ B (.inlₗ i.val) (.inlₗ j.val)) := by
  induction S using Finset.induction_on generalizing L with
  | empty =>
    let g : ↥((Set.range f)ᶜ) ↪ (I ⊕ₗ J) :=
      ⟨fun i ↦ .inlₗ i.val,fun i j e ↦ Subtype.ext (Sum.inl.inj (toLex.injective e))⟩
    have eq := Finset.map_sort g Finset.univ (· ≤ ·) (· ≤ ·)
      (fun i _ j _ ↦ (Sum.Lex.inl_le_inl_iff (a := i.val) (b := j.val) (β := J)).symm)
    have e : L = (Finset.univ.map g).sort (· ≤ ·) := by
      apply hL.eq_of_mem_iff (Finset.sortedLT_sort _)
      intro x
      obtain ⟨i|j,rfl⟩ := (toLex : I ⊕ J ≃ I ⊕ₗ J).surjective x
      · change Sum.inlₗ i ∈ L ↔ _
        rw [left,Finset.mem_sort,Finset.mem_map]
        constructor
        · intro h
          exact ⟨⟨i,fun ⟨j,e⟩ ↦ Finset.notMem_empty j (h j e)⟩,Finset.mem_univ _,rfl⟩
        rintro ⟨a,_,e⟩
        have eq : a.val = i := Sum.inl.inj (toLex.injective e)
        exact fun j h ↦ (a.property ⟨j,h.trans eq.symm⟩).elim
      · change Sum.inrₗ j ∈ L ↔ _
        rw [right,Finset.mem_sort,Finset.mem_map]
        simp only [Finset.notMem_empty,false_iff]
        rintro ⟨a,_,e⟩
        have ne : (Sum.inl a.val : I ⊕ J) = Sum.inr j := toLex.injective e
        contradiction
    refine ⟨1,fun B _ _ _ ↦ ?_⟩
    rw [e,← eq,Wick.pf_map,pfaffians_aux_wick,Units.val_one,Int.cast_one,one_mul]
    rfl
  | @insert j S hj ih =>
    let x : I ⊕ₗ J := .inrₗ j
    let y : I ⊕ₗ J := .inlₗ (f j)
    have hx : x ∈ L := (right _).mpr (Finset.mem_insert_self ..)
    have hy : y ∈ L := (left _).mpr (fun k e ↦ by rw [f.injective e]; simp)
    have ne : y ≠ x := by simp [x,y]
    obtain ⟨c,hc⟩ := matchings_aux_forced (K := K) L hL.nodup x y hx hy ne
    have sub : ((L.erase x).erase y).SortedLT :=
      (hL.pairwise.sublist (List.erase_sublist.trans List.erase_sublist)).sortedLT
    have el (i) : Sum.inlₗ i ∈ (L.erase x).erase y ↔ ∀ k, f k = i → k ∈ S := by
      rw [(hL.nodup.erase _).mem_erase_iff,hL.nodup.mem_erase_iff,left]
      simp only [x,y,Sum.inlₗ,Sum.inrₗ,Finset.mem_insert]
      constructor
      · rintro ⟨n,_,h⟩ k hk
        exact (h k hk).resolve_left fun e ↦ n (by rw [← hk,e])
      · intro h
        exact ⟨fun e ↦ hj (h j (by simpa using e.symm)),by simp,fun k hk ↦ Or.inr (h k hk)⟩
    have er (k) : Sum.inrₗ k ∈ (L.erase x).erase y ↔ k ∈ S := by
      rw [(hL.nodup.erase _).mem_erase_iff,hL.nodup.mem_erase_iff,right]
      simp [x,y]
      grind
    obtain ⟨t,ht⟩ := ih _ sub el er
    refine ⟨-(c*t),fun B sk h z ↦ ?_⟩
    rw [hc B sk ?_,ht B sk h z,show B x y = -1 from (h j (f j)).trans (ite_eq_left rfl)]
    · simp only [Units.val_neg,Units.val_mul,Int.cast_neg,Int.cast_mul]
      ring
    intro a _ n
    obtain ⟨i|k,rfl⟩ := (toLex : I ⊕ J ≃ I ⊕ₗ J).surjective a
    · change B (.inrₗ j) (.inlₗ i) = 0
      rw [h,ite_eq_right (fun e ↦ n (by rw [← e]))]
    · exact z _ _

end

private theorem matchings_aux_border [Field K] [CharZero K] [Fintype I] [Fintype J]
    [LinearOrder I] [LinearOrder J] (f : J ↪ I) (even : Even (Fintype.card I + Fintype.card J)) (d : DecidableEq I) :
    letI := d
    ∃ s : ℤˣ, ∀ A : Matrix I I K, Aᵀ = -A → A.det ≠ 0 →
      Pf A * Pf (A⁻¹.submatrix f f) =
        ((s : ℤ) : K) * Pf (A.submatrix (Subtype.val : ↥((Set.range f)ᶜ) → I) Subtype.val) := by
  obtain rfl := Subsingleton.elim d (LinearOrder.toDecidableEq (α := I))
  let X : I ↪ (I ⊕ₗ J) := ⟨Sum.inlₗ,fun _ _ h ↦ Sum.inl.inj (toLex.injective h)⟩
  let Y : J ↪ (I ⊕ₗ J) := ⟨Sum.inrₗ,fun _ _ h ↦ Sum.inr.inj (toLex.injective h)⟩
  let S := Finset.univ.map X
  let T := Finset.univ.map Y
  let u : I ≃ S := Equiv.ofBijective (fun i ↦ ⟨X i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h ↦ X.injective (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨i,rfl⟩⟩
  let v : J ≃ T := Equiv.ofBijective (fun j ↦ ⟨Y j,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h ↦ Y.injective (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨j,rfl⟩⟩
  have cov : S ∪ T = Finset.univ := by
    ext x
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    obtain ⟨i|j,rfl⟩ := (toLex : I ⊕ J ≃ I ⊕ₗ J).surjective x
    · exact Or.inl (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact Or.inr (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have ord : ∀ a ∈ S, ∀ b ∈ T, a < b := by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
    exact Sum.Lex.inl_lt_inr i j
  obtain ⟨s,hs⟩ := matchings_aux_delete (K := K) f Finset.univ _ (Finset.univ.sortedLT_sort)
    (by simp) (by simp)
  refine ⟨s,fun A sk nz ↦ ?_⟩
  let F : Matrix I J K := Matrix.of fun i j ↦ if f j = i then 1 else 0
  let M := (Matrix.fromBlocks A F (-Fᵀ) (0 : Matrix J J K)).submatrix ofLex ofLex
  have alt : Mᵀ = -M := by
    ext i j
    obtain ⟨i|i,rfl⟩ := (toLex : I ⊕ J ≃ I ⊕ₗ J).surjective i <;>
      obtain ⟨j|j,rfl⟩ := (toLex : I ⊕ J ≃ I ⊕ₗ J).surjective j
    · exact congrArg (fun N ↦ N i j) sk
    · rfl
    · exact (neg_neg _).symm
    · exact (neg_zero).symm
  obtain ⟨n,hn⟩ := even
  have card : Fintype.card (I ⊕ₗ J) = 2 * n := by
    rw [Fintype.card_congr (ofLex : (I ⊕ₗ J) ≃ (I ⊕ J)),Fintype.card_sum,hn,two_mul]
  have a : (block M S S).submatrix u u = A := rfl
  have b : (block M S T).submatrix u v = F := rfl
  have c : block M T T = 0 := by
    ext i j
    obtain ⟨i,rfl⟩ := v.surjective i
    obtain ⟨j,rfl⟩ := v.surjective j
    rfl
  have z : (block M S S).det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self u,a]
    exact nz
  have eq := ((pfaffians M alt n card).2 S T cov ord).2 z c
  have cp : ((block M S T)ᵀ * (block M S S)⁻¹ * block M S T).submatrix v v =
      A⁻¹.submatrix f f := by
    have e : Fᵀ * A⁻¹ * F = A⁻¹.submatrix f f := by
      ext i j
      simp [Matrix.mul_apply,F,ite_mul,mul_ite]
    rw [← e,← a,← b,Matrix.inv_submatrix_equiv,Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rw [← matchings_aux_reindex _ u (fun i j ↦ Sum.Lex.inl_le_inl_iff (a := i) (b := j) (β := J)),
    ← matchings_aux_reindex _ v (fun i j ↦ Sum.Lex.inr_le_inr_iff (a := i) (b := j) (α := I)),a] at eq
  erw [cp] at eq
  rw [← eq,pfaffians_aux_wick]
  refine hs (fun i j ↦ M i j) (fun i j ↦ congrArg (fun N ↦ N j i) alt) ?_ (fun _ _ ↦ rfl)
  intro j i
  change -(if f j = i then (1 : K) else 0) = _
  split <;> simp

private theorem matchings_aux_set [Field K] [LinearOrder I] (M : Matrix I I K)
    (S T : Set I) [Fintype S] [Fintype T] (e : S = T) :
    Pf (M.submatrix (Subtype.val : S → I) Subtype.val) =
    Pf (M.submatrix (Subtype.val : T → I) Subtype.val) := by
  subst T
  congr 1
  exact Subsingleton.elim _ _

/-- Lemma I.7 (Matchings). Missing baselines map perfect matchings onto the prescribed binary
selections, preserving labels. The matching signs in the Pfaffian expansion are independent of χ.
Tχ is invertible. For even |F'|, Pf(Tχ) Pf(Ψχ[F']) equals the Pfaffian of Tχ after deleting F',
up to a sign independent of χ. A perfect matching after deleting two leaves gives a port walk. -/
theorem matchings [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) [LinearOrder (Node E R)] (F' : Set R) :
    (H.selected '' {M | H.Perfect F' M} = {D | H.Selection D ∧ ports D = F'}) ∧
    (∀ M, H.Perfect F' M → ∑ o ∈ H.selected M, H.γ o = ∑ a ∈ M, H.linkLabel a) ∧
    (∃ s : Finset H.Link → ℤˣ, ∀ χ : AddChar G ℂ,
      Pf (H.withoutLeaves χ F') =
        ∑ M ∈ Finset.univ.filter (H.Perfect F'),
          ((s M : ℤ) : H.𝔽) * algebraMap ℂ H.𝔽 (χ (∑ a ∈ M, H.linkLabel a)) *
            ∏ a ∈ M, z ℂ a) ∧
    (∀ χ, Pf (H.T χ) ≠ 0 ∧ (H.T χ).det ≠ 0) ∧
    (∀ (t : ℕ) (f : Fin t ↪ R), Even t → F' = Set.range f →  -- f orders the distinct leaves of F'.
      ∃ s : ℤˣ, ∀ χ, Pf (H.T χ) * Pf ((H.Ψ χ).submatrix f f) =
        ((s : ℤ) : H.𝔽) * Pf (H.withoutLeaves χ F')) ∧  -- Casting s gives ±1 in H.𝔽 for all χ.
    (∀ f f', F' = {f, f'} → (∃ M, H.Perfect F' M) →
      ∃ w, H.PortWalk w ∧ w.head? = some (mate (leaf f)) ∧ w.getLast? = some (leaf f')) := by
  refine ⟨?_,fun _ h ↦ matchings_aux_label H h,?_,matchings_aux_pf H,?_,?_⟩
  · ext D
    constructor
    · rintro ⟨M,h,rfl⟩
      exact ⟨matchings_aux_sound H h,matchings_aux_ports H h⟩
    rintro ⟨hd,rfl⟩
    exact matchings_aux_back H D hd
  · let R' := (leaf (E := E) '' F')ᶜ
    let L := (Finset.univ : Finset R').sort (· ≤ ·)
    obtain ⟨s,e⟩ := matchings_aux_expand H (L.map Subtype.val)
      ((Finset.sort_nodup ..).map Subtype.val_injective)
    have a : matchings_aux_covers H (L.map Subtype.val).toFinset = H.Perfect F' := by
      funext M
      apply propext
      apply forall_congr'
      intro x
      have m : x ∈ (L.map Subtype.val).toFinset ↔ x ∉ leaf '' F' := by simp [L,R']
      by_cases hx : x ∈ leaf '' F' <;> simp only [m,hx,not_false_eq_true,not_true_eq_false,
        ite_false,ite_true]
    refine ⟨s,fun χ ↦ ?_⟩
    rw [pfaffians_aux_wick]
    have g := e χ
    rw [Wick.pf_map] at g
    have b : Finset.univ.filter (matchings_aux_covers H (L.map Subtype.val).toFinset) =
        Finset.univ.filter (H.Perfect F') := Finset.filter_congr fun M _ ↦
          Iff.of_eq (congrFun a M)
    rw [b] at g
    exact g
  · rintro t f he rfl
    let g : Fin t ↪ Node E R :=
      ⟨fun i ↦ leaf (f i),fun _ _ e ↦ f.injective (Sum.inr.inj (congrArg Prod.fst e))⟩
    have ev : Even (Fintype.card (Node E R) + Fintype.card (Fin t)) := by
      simp only [Node,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      exact (show Even (Fintype.card (E ⊕ R) * 2) from ⟨_,by rw [mul_two]⟩).add he
    obtain ⟨s,h⟩ := matchings_aux_border (K := H.𝔽) g ev inferInstance
    have r : Set.range g = leaf '' Set.range f := by
      ext x
      simp only [Set.mem_range,Set.mem_image]
      exact ⟨fun ⟨i,h⟩ ↦ ⟨_,⟨i,rfl⟩,h⟩,fun ⟨_,⟨i,rfl⟩,h⟩ ↦ ⟨i,h⟩⟩
    refine ⟨s,fun χ ↦ ?_⟩
    refine (h _ (characterSumsOfPfaffians_aux_skew H χ) (matchings_aux_pf H χ).2).trans ?_
    exact congrArg (_ * ·) (matchings_aux_set (H.T χ) _ (leaf '' Set.range f)ᶜ
      (congrArg (fun S ↦ Sᶜ) r))
  · rintro f g rfl ⟨M,h⟩
    exact matchings_aux_walk H f g M h

end GroupOptimization.DeltaModularIP.Cut
end
