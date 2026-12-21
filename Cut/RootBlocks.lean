import Cut.RootPaths

/-!
Expose one initial path and then triples of fourteen-edge paths.
If a triple cannot be completed, every remaining vertex is within
forty-one edges of the current attachment set.
-/

namespace Cut.Root

open G57 List

variable {V : Type*}

structure Block (V : Type*) where
  start : V
  pre : List V
  len : pre.length = 7
  a : V
  b : V
  c : V
  d : V
  e : V
  f : V
  g : V

namespace Block

def back (w : Block V) := [w.a,w.b,w.c,w.d,w.e,w.f,w.g]
def nodes (w : Block V) := w.pre ++ w.back

theorem size (w : Block V) : w.nodes.length = 14 := by simp [nodes,w.len,back]

theorem make (v : V) {ys : List V} (len : ys.length = 14) :
    ∃ w : Block V, w.start = v ∧ w.nodes = ys := by
  let xs := ys.drop 7
  have hc : xs.length = 7 := by simp [xs,len]
  have pre : (ys.take 7).length = 7 := by simp [len]
  obtain ⟨a,b,c,d,e,f,g,h⟩ : ∃ a b c d e f g, xs = [a,b,c,d,e,f,g] := by
    generalize xs = zs at *
    rcases zs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,_ | ⟨k,ks⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hc
    exact ⟨a,b,c,d,e,f,g,rfl⟩
  refine ⟨⟨v,ys.take 7,pre,a,b,c,d,e,f,g⟩,rfl,?_⟩
  change ys.take 7 ++ [a,b,c,d,e,f,g] = ys
  rw [← h]
  exact take_append_drop ..

end Block

def run (R : Rooting V) : List V → List (Block V) → Prop
  | _, [] => True
  | xs, w :: ws => Adds R xs w.start w.nodes ∧ run R (xs ++ w.nodes) ws

variable {R : Rooting V} {xs ys : List V}

theorem run_exposed (e : Exposed R xs) {ws} (ok : run R xs ws) :
    Exposed R (xs ++ ws.flatMap Block.nodes) := by
  induction ws generalizing xs with
  | nil => simpa
  | cons w ws ih =>
    rw [flatMap_cons,← append_assoc]
    rw [run] at ok
    exact ih (ok.1.grow e) ok.2

theorem short.raise {i j : ℕ} (h : short R xs i) (le : i ≤ j) : short R xs j := by
  intro x
  obtain ⟨k,hk,h⟩ := h x
  exact ⟨_,hk.trans le,h⟩

theorem ancestor {x v : V} (h : Follows R.parent x ys) (hv : v ∈ ys) :
    ∃ i ≤ ys.length, R.parent^[i] v = x := by
  induction ys generalizing x with
  | nil => simp at hv
  | cons y ys ih =>
    rw [Follows] at h
    rcases mem_cons.mp hv with rfl | hv
    · exact ⟨1,by simp,h.1⟩
    obtain ⟨i,hi,he⟩ := ih h.2 hv
    exact ⟨i+1,by simp; omega,by rw [Function.iterate_succ_apply',he,h.1]⟩

theorem Adds.retreat {x : V} (a : Adds R xs x ys) {n : ℕ} (h : short R (xs ++ ys) n) :
    short R xs (n+ys.length) := by
  intro v
  obtain ⟨i,hi,h⟩ := h v
  rcases h with hr | hm
  · exact ⟨i,by omega,Or.inl hr⟩
  rcases mem_append.mp hm with hm | hm
  · exact ⟨i,by omega,Or.inr hm⟩
  obtain ⟨j,hj,e⟩ := ancestor a.arc hm
  exact ⟨j+i,by omega,Or.inr (by rw [Function.iterate_add_apply,e]; exact a.start)⟩

variable [Fintype V]

theorem Exposed.block (e : Exposed R xs) (h : ¬ short R xs 13) :
    ∃ w : Block V, Adds R xs w.start w.nodes := by
  obtain ⟨x,ys,a,le⟩ := e.step h
  obtain ⟨w,eq,eq'⟩ := Block.make x le
  exact ⟨w,by rwa [eq,eq']⟩

theorem Exposed.triples (e : Exposed R xs) :
    ∃ ws, run R xs ws ∧ 3 ∣ ws.length ∧ short R (xs ++ ws.flatMap Block.nodes) 41 := by
  classical
  induction xs using WellFounded.induction
    (measure (fun xs : List V => Fintype.card V - xs.length)).wf with
  | h xs ih =>
    have empty (h : short R xs 41) :
        ∃ ws, run R xs ws ∧ 3 ∣ ws.length ∧ short R (xs ++ ws.flatMap Block.nodes) 41 :=
      ⟨[],trivial,dvd_zero _,by simpa⟩
    by_cases h : short R xs 13
    · exact empty (h.raise (by decide))
    obtain ⟨u,hu⟩ := e.block h
    have e₁ := hu.grow e
    by_cases h₁ : short R (xs ++ u.nodes) 13
    · exact empty ((hu.retreat h₁).raise (by rw [u.size]; decide))
    obtain ⟨v,hv⟩ := e₁.block h₁
    have e₂ := hv.grow e₁
    by_cases h₂ : short R (xs ++ u.nodes ++ v.nodes) 13
    · exact empty ((hu.retreat (hv.retreat h₂)).raise (by rw [u.size,v.size]))
    obtain ⟨w,hw⟩ := e₂.block h₂
    have e₃ := hw.grow e₂
    have le : (xs ++ u.nodes ++ v.nodes ++ w.nodes).length ≤ Fintype.card V := by
      rw [← toFinset_card_of_nodup e₃.nd]
      exact Finset.card_le_univ _
    obtain ⟨ws,ok,dvd,hs⟩ := ih _ (by
      change Fintype.card V - (xs ++ u.nodes ++ v.nodes ++ w.nodes).length <
        Fintype.card V - xs.length
      simp only [length_append,Block.size] at le ⊢
      omega) e₃
    refine ⟨u :: v :: w :: ws,⟨hu,hv,hw,ok⟩,?_,?_⟩
    · simp only [length_cons]
      omega
    · simpa only [flatMap_cons,append_assoc] using hs

#print axioms Exposed.triples

end Cut.Root
