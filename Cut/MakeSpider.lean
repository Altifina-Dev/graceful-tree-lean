import Cut.SpiderGraph

/-! Any ordering of vertices, split into the indicated arms, defines a
tree with exactly those unordered edges. -/
namespace Cut.Spider

open List SimpleGraph

variable {V : Type*}

theorem steps_length (c : V) (xs : List V) :
    (steps c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [steps,length_cons,length_cons,ih]

theorem paths_length (c : V) (as : List (List V)) :
    (paths c as).length = as.flatten.length := by
  induction as with
  | nil => rfl
  | cons xs as ih =>
    unfold paths at *
    rw [flatMap_cons,length_append,steps_length,ih,flatten_cons,length_append]

theorem along {G : SimpleGraph V} (c : V) (xs : List V)
    (h : ∀ e ∈ steps c xs, G.Reachable e.1 e.2) (v : V) (hv : v ∈ xs) :
    G.Reachable c v := by
  induction xs generalizing c with
  | nil => simp at hv
  | cons x xs ih =>
    rw [steps] at h
    have hh : G.Reachable c x := h _ (mem_cons_self ..)
    rcases mem_cons.mp hv with rfl | hv
    · exact hh
    · exact hh.trans (ih x (fun e he => h e (mem_cons_of_mem _ he)) hv)

noncomputable def make (c : V) (as : List (List V)) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ (paths c as).map unordered}

variable [Fintype V] {c : V} {as : List (List V)}

theorem connected (h : (c :: as.flatten).Perm Finset.univ.toList) :
    (make c as).Connected := by
  letI : Nonempty V := ⟨c⟩
  suffices hh : ∀ v, (make c as).Reachable c v from
    ⟨fun x y => (hh x).symm.trans (hh y)⟩
  intro v
  have hv := h.mem_iff.mpr (show v ∈ Finset.univ.toList by simp)
  rcases mem_cons.mp hv with rfl | hv
  · exact Reachable.refl _
  obtain ⟨xs,hx,hy⟩ := mem_flatten.mp hv
  refine along c xs ?_ v hy
  intro e he
  by_cases hh : e.1 = e.2
  · rw [hh]
  apply Adj.reachable
  rw [make,fromEdgeSet_adj]
  exact ⟨mem_map.mpr ⟨e,mem_flatMap.mpr ⟨xs,hx,he⟩,rfl⟩,hh⟩

theorem make_model {m f : ℕ} (h : (c :: as.flatten).Perm Finset.univ.toList)
    (hf : as.length = f) (ha : ∀ xs ∈ as, m ≤ xs.length ∧ xs.length ≤ m+1)
    [DecidableRel (make c as).Adj] :
    (make c as).IsTree ∧ Model (make c as) f m := by
  classical
  let G := make c as
  let xs := (paths c as).map unordered
  have sub : G.edgeFinset ⊆ xs.toFinset := by
    intro e he
    have hm := mem_edgeFinset.mp he
    rw [show G = make c as from rfl,make,edgeSet_fromEdgeSet] at hm
    exact mem_toFinset.mpr hm.1
  have hc : G.Connected := connected h
  have hn := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at hn
  have hl : xs.length+1 = Fintype.card V := by
    rw [show xs = (paths c as).map unordered from rfl,length_map,paths_length,
      ← length_cons (a := c),h.length_eq,Finset.length_toList,Finset.card_univ]
  have h₁ := Finset.card_le_card sub
  have h₂ := xs.toFinset_card_le
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have hd : xs.Nodup := by
    have ht : xs.toFinset.card = xs.length := by omega
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (xs : Multiset (Sym2 V)))).mp ht
  refine ⟨isTree_iff_connected_and_card.mpr ⟨hc,?_⟩,c,as,hf,ha,h,?_⟩
  · change Nat.card G.edgeSet + 1 = Nat.card V
    rw [Nat.card_eq_fintype_card,← edgeFinset_card,Nat.card_eq_fintype_card]
    omega
  · change xs.Perm G.edgeFinset.toList
    rw [eq]
    exact (perm_ext_iff_of_nodup hd (Finset.nodup_toList _)).mpr (by simp)

end Cut.Spider

#print axioms Cut.Spider.make_model
