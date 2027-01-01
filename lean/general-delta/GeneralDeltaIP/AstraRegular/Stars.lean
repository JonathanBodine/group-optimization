import GeneralDeltaChallenges.AstraRegularStars
import GeneralDeltaIP.AstraRegular.Count

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open StarRefinement Paper.S2
open scoped Classical

namespace CoreTrace

variable {O T U : SumTree} {n : ℕ} {b c : Bag}

private theorem single {x : ℕ → ℤ} {S : Set ℕ} (e : S = b.labels) :
    patchTrace [b] S x ↔ b.allows x := by
  subst S
  constructor
  · rintro ⟨y,eq,h⟩
    exact (b.allows_congr eq).mp (h _ List.mem_cons_self)
  exact fun h ↦ ⟨x,Set.eqOn_refl ..,by simpa⟩

private theorem changed (h : Patch n T U [b] [c] [] []) (core : CoreTrace b) : CoreTrace c := by
  obtain ⟨w,K,inj,model,same,read⟩ := core
  obtain ⟨eq,old,_⟩ := h.2.2.2.2
  have x : patchLabels [b] \ linkLabels [] = b.labels := by ext; simp [patchLabels,linkLabels]
  have y : patchLabels [c] \ linkLabels [] = c.labels := by ext; simp [patchLabels,linkLabels]
  exact ⟨w,K,inj,model,y.symm.trans (eq.symm.trans (x.trans same)),fun t ↦
    (single (eq.trans y)).symm.trans ((old t).symm.trans ((single x).trans (read t)))⟩

private theorem back {old new : List Bag} {ls ks : List Link}
    (hp : List.Forall₂ (reroutes old new) ls ks) {k : Link} (hk : k ∈ ks) :
    ∃ l ∈ ls, reroutes old new l k := by
  induction hp with
  | nil => simp at hk
  | cons h _ ih =>
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨l,hl,e⟩ := ih hmem
    exact ⟨l,List.mem_cons_of_mem _ hl,e⟩

private def HasCore (U : SumTree) := ∀ c ∈ U.bags, U.marked c → CoreTrace c

private theorem patch {old new : List Bag} {rm add : List Link}
    (h : Patch n T U old new rm add) (prev : HasCore T)
    (fresh : ∀ k ∈ add, k.left ∈ new.map Bag.id ∧ k.right ∈ new.map Bag.id)
    (recent : ∀ c ∈ new, Function.Injective c.label → c.isCographic → CoreTrace c) :
    HasCore U := by
  intro c hc marked
  obtain ⟨cog,k,hk,inc,count⟩ := marked
  obtain ⟨kept,ini,out⟩ := h.2.2.1
  rcases List.mem_append.mp (out.mem_iff.mp hc) with m|m
  · exact recent c m (h.2.1.1 _ hc).1 cog
  have clear : c.id ∉ new.map Bag.id := by
    have nd := (out.map Bag.id).nodup_iff.mp h.1.2.1
    rw [List.map_append] at nd
    exact fun e ↦ (List.nodup_append.mp nd).2.2 _ e _ (List.mem_map_of_mem m) rfl
  have endAway (j : ℕ) (eq : c.id = j) : j ∉ new.map Bag.id := eq ▸ clear
  obtain ⟨ls,ks,x,y,cor⟩ := h.2.2.2.1
  rcases List.mem_append.mp (y.mem_iff.mp hk) with a|a
  · exact (inc.elim (fun e ↦ endAway _ e (fresh _ a).1) (fun e ↦ endAway _ e (fresh _ a).2)).elim
  obtain ⟨l,hl,_,keys,left,right⟩ := back cor a
  refine prev c (ini.mem_iff.mpr (List.mem_append_right _ m))
    ⟨cog,l,x.mem_iff.mpr (List.mem_append_right _ hl),?_,by rwa [keys] at count⟩
  rcases inc with e|e
  · left
    split at left
    · exact (endAway _ e left).elim
    exact e.trans left
  right
  split at right
  · exact (endAway _ e right).elim
  exact e.trans right

private theorem result {seen s j} (lab : O.labelling n) (promise : O.inputPromise)
    (hist : History n O seen T s j) : HasCore T := by
  induction hist with
  | start =>
    intro c hc hm
    obtain ⟨K,h⟩ := marked_core promise hc hm
    exact ⟨c,K,(lab.1 c hc).1,h,rfl,fun _ ↦ Iff.rfl⟩
  | display _ move _ _ ih =>
    obtain ⟨b,c,hm,_,h⟩ := move
    apply patch h ih (by simp)
    intro d hd _ _
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨kept,ini,_⟩ := h.2.2.1
    exact changed h (ih b (ini.mem_iff.mpr List.mem_cons_self) hm)
  | split _ move _ _ ih =>
    obtain ⟨b,m,arms,K,A,_,_,_,choice,middle,h⟩ := move
    have ends (a : Arm) (ha : a ∈ arms) :
        sameEnds a.link.left a.link.right a.bag.id m.id ∧ ∃ L : Core a.bag, L.models := by
      rcases choice with ⟨_,_,u,v,rfl,x,y⟩|⟨_,_,v,rfl,y⟩
      · rcases List.mem_cons.mp ha with rfl|ha
        · obtain ⟨L,p⟩ := x.2.2
          exact ⟨x.2.1,_,p.1⟩
        obtain rfl := List.mem_singleton.mp ha
        obtain ⟨L,p⟩ := y.2.2
        exact ⟨y.2.1,_,p.1⟩
      obtain rfl := List.mem_singleton.mp ha
      obtain ⟨L,p⟩ := y.2.2
      exact ⟨y.2.1,_,p.1⟩
    apply patch h ih
    · intro k hk
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
      have mem : a.bag.id ∈ (m :: arms.map Arm.bag).map Bag.id :=
        List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
      rcases (ends a ha).1 with ⟨e,f⟩|⟨e,f⟩ <;> simp only [e,f] <;>
        first | exact ⟨mem,List.mem_cons_self⟩ | exact ⟨List.mem_cons_self,mem⟩
    intro c hc inj cog
    rcases List.mem_cons.mp hc with rfl|hc
    · obtain ⟨_,_,eq,_⟩ := middle
      simp [Bag.isCographic,eq] at cog
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨L,p⟩ := (ends a ha).2
    exact ⟨_,L,inj,p,rfl,fun _ ↦ Iff.rfl⟩
  | absorb _ move _ _ ih =>
    obtain ⟨b,m,out,l,_,_,_,_,spokes,h⟩ := move
    apply patch h ih (by simp)
    intro c hc _ cog
    obtain rfl := List.mem_singleton.mp hc
    obtain ⟨_,_,_,_,_,eq,_⟩ := spokes
    simp [Bag.isCographic,eq] at cog

end CoreTrace

theorem stars : Stars := by
  obtain ⟨p,C,d,free,run⟩ := refineStars
  refine ⟨p,C,d,free,?_⟩
  intro n r A M T tree promise
  obtain ⟨t,y,U,exec,cost,out,hu,ref,sep⟩ := run n r A M T tree promise
  obtain ⟨_,_,⟨_,hist⟩,_⟩ := ref.2.2.2
  exact ⟨t,y,U,exec,cost,out,hu,ref,sep,CoreTrace.result tree.1.2.1 promise hist,properSides hu.1⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
