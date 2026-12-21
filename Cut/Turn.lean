import Cut.Frame

/-! Indexed exchange rows. The order of the preimages is fixed before
choosing the small perturbations in the frame. -/

namespace Cut.Rotation

open Point List

def atIndex (xs : List ℤ) (i : ℕ) := xs[i]?.getD 0

def turn (F : ℕ → Pot) (e : Edge) (xs : List ℤ) (i : ℕ) : Line :=
  ⟨atIndex xs i, read e (draft F i), carry F e xs i⟩

theorem advance (F : ℕ → Pot) (e : Edge) (xs : List ℤ) (i : ℕ)
    (hi : i < xs.length) :
    (turn F e xs i).afterStep = carry F e xs (i+1) := by
  simp only [turn,Line.afterStep,carry,read_draft,atIndex,take_succ,
    getElem?_eq_getElem hi,Option.getD_some,Option.toList_some,sum_append,sum_singleton]
  omega

theorem index_read {s : ℕ} {xs : List ℤ} (hs : xs.length = s) :
    (range s).map (atIndex xs) = xs := by
  subst s
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [getElem_map,getElem_range,atIndex,getElem?_eq_getElem hi]
  rfl

theorem cycles {F : ℕ → Pot} {s : ℕ} {e : Edge} {xs : List ℤ}
    (hs : xs.length = s) (h : read e (F s) - read e (F 0) = xs.sum) :
    let ls := (range s).map (turn F e xs)
    (ls.map Line.before).Perm (ls.map Line.afterStep) := by
  intro ls
  let c := carry F e xs
  have he : c s = c 0 := by
    unfold c carry
    rw [← hs,take_length,take_zero,sum_nil]
    rw [← hs] at h
    omega
  have ht : (range s).map (fun i => (turn F e xs i).afterStep) =
      (range s).map (fun i => c (i+1)) :=
    map_congr_left (fun i hi => advance F e xs i ((mem_range.mp hi).trans_eq hs.symm))
  have hr : c 0 :: (range s).map (fun i => c (i+1)) =
      (range s).map c ++ [c 0] := by
    calc
      _ = (range (s+1)).map c := by rw [range_succ_eq_map]; simp [Function.comp_def]
      _ = _ := by rw [range_succ,map_append,map_singleton,he]
  have hp : (c 0 :: (range s).map c).Perm ((range s).map c ++ [c 0]) :=
    perm_append_comm (l₁ := [c 0]) (l₂ := (range s).map c)
  simp only [ls,map_map,Function.comp_def,ht]
  exact Perm.cons_inv (hp.trans (Perm.of_eq hr.symm))

theorem turn_effect {F : ℕ → Pot} {s : ℕ} {e : Edge} {xs : List ℤ}
    (hs : xs.length = s) (h : read e (F s) - read e (F 0) = xs.sum)
    (f : Equiv.Perm Point) (ha : f e.1 = p) (hb : f e.2 = q) :
    let A := (range s).map fun i => (turn F e xs i).first ∘ f
    let B := (range s).map fun i => (turn F e xs i).second ∘ f
    A.map (read e) = xs ∧ B.map (read e) = ((range s).map (draft F)).map (read e) ∧
      ∀ d : Edge, d ≠ e → d ≠ e.swap → (A.map (read d)).Perm (B.map (read d)) := by
  intro A B
  have wf (l : Line) : read e (fun x => l.first (f x)) = l.x := by
    simp only [read,col,ha,hb]
    exact l.target_first
  have ws (l : Line) : read e (fun x => l.second (f x)) = l.y := by
    simp only [read,col,ha,hb]
    exact l.target_second
  refine ⟨?_,?_,?_⟩
  · simp only [A,map_map,Function.comp_def,wf]
    exact index_read hs
  · simp only [B,map_map,Function.comp_def,ws]
    rfl
  · rintro ⟨u,v⟩ h₁ h₂
    have hh := Line.other _ (cycles hs h) (f u) (f v) (by
      rw [← ha, ← hb]
      rcases e with ⟨a,b⟩
      simpa only [Ne,f.injective.eq_iff,Prod.mk.injEq,Prod.swap_prod_mk] using And.intro h₁ h₂)
    simp only [A,B,map_map,Function.comp_def] at *
    exact hh

end Cut.Rotation

#print axioms Cut.Rotation.turn_effect
