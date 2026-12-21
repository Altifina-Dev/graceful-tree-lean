import Cut.JoinAvoid

/-!
The exceptions use lengths 1 through d, one of each. The two
endpoints of an exception may be close to one another. All other
pairs, including pairs with a principal index, have the required gap.
-/

namespace Cut.Join.Grid

variable {base g k n d h m l M r Z : ℕ} {bs : List ℕ} {es : List Exception}

structure Planted (base g k : ℕ) (bs : List ℕ) (d Z : ℕ) (es : List Exception) : Prop where
  lengths : (es.map Prod.snd).Perm ((List.range d).map Nat.succ)
  total : (es.map Prod.fst).sum = Z
  bounds : ∀ e ∈ es, band k e
  safe : ∀ e ∈ es, far base g e bs
  between : es.Pairwise (fun e f => far base g e (tips base f))

theorem Planted.count (p : Planted base g k bs d Z es) : es.length = d := by
  simpa using p.lengths.length_eq

theorem Planted.empty : Planted base g k bs 0 0 [] :=
  ⟨List.Perm.refl _,rfl,by simp,by simp,by simp⟩

theorem Planted.number (p : Planted base g k bs d Z es) :
    (bs ++ es.flatMap (tips base)).length = bs.length + 2*d := by
  have aux (xs : List Exception) : (xs.flatMap (tips base)).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      change 2 + _ = _
      omega
  rw [List.length_append,aux,p.count]

theorem Planted.grow (p : Planted base g k bs d Z es) {x y : ℕ}
    (bx : band k (x,d+1)) (by' : band k (y,d+2))
    (sx : far base g (x,d+1) (bs ++ es.flatMap (tips base)))
    (sy : far base g (y,d+2) (bs ++ es.flatMap (tips base)))
    (sxy : far base g (x,d+1) (tips base (y,d+2))) :
    Planted base g k bs (d+2) (x+y+Z) ((x,d+1)::(y,d+2)::es) := by
  have split (a : Exception) (s : far base g a (bs ++ es.flatMap (tips base))) :
      far base g a bs ∧ ∀ f ∈ es, far base g a (tips base f) :=
    ⟨fun _ ht _ hz => s _ ht _ (List.mem_append_left _ hz),
      fun f hf _ ht _ hz => s _ ht _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hz⟩))⟩
  obtain ⟨fx,ax⟩ := split _ sx
  obtain ⟨fy,ay⟩ := split _ sy
  constructor
  · rw [List.range_succ,List.range_succ,List.map_append,List.map_append,List.append_assoc]
    exact ((p.lengths.cons (d+2)).cons (d+1)).trans
      (List.perm_append_comm (l₁ := [d+1,d+2]))
  · rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,p.total,Nat.add_assoc]
  · exact List.forall_mem_cons.mpr ⟨bx,List.forall_mem_cons.mpr ⟨by',p.bounds⟩⟩
  · exact List.forall_mem_cons.mpr ⟨fx,List.forall_mem_cons.mpr ⟨fy,p.safe⟩⟩
  · exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨sxy,ax⟩,
      List.pairwise_cons.mpr ⟨ay,p.between⟩⟩

theorem allocate (base : ℕ) (gpos : 0 < g) {mean leftover : ℕ} (e : leftover ≤ 2*n)
    (lo : 2*k ≤ mean) (hi : 10*mean ≤ 41*k)
    (room : 100*(2*n+g+2+2*g*(4*(bs.length+4*n))) ≤ k) :
    ∃ es, Planted base g k bs (2*n) (2*n*mean+leftover) es := by
  induction n generalizing leftover with
  | zero =>
    rw [show leftover = 0 by omega,Nat.mul_zero,Nat.zero_mul]
    exact ⟨[],Planted.empty⟩
  | succ n ih =>
    have room' : 100*(2*n+g+2+2*g*(4*(bs.length+4*n))) ≤ k := by
      have := Nat.mul_le_mul_left (2*g) (show 4*(bs.length+4*n) ≤ 4*(bs.length+4*(n+1)) by omega)
      omega
    let low := min leftover (2*n)
    obtain ⟨xs,p⟩ := ih (leftover := low) (min_le_right _ _) room'
    have fit : 100*(2*n+g+2+2*g*(4*(bs ++ xs.flatMap (tips base)).length)) ≤ k := by
      rw [p.number,show 2*(2*n) = 4*n by omega]
      exact room'
    have extra : leftover-low ≤ 2 := by unfold low; omega
    obtain ⟨x,y,hxy,bx,by',sx,sy,sxy⟩ := pair_offsets base gpos lo hi extra fit
    have le : low ≤ leftover := min_le_left _ _
    have eq : 2*(n+1)*mean + leftover = x+y+(2*n*mean+low) := by
      rw [Nat.mul_succ,Nat.add_mul]
      omega
    rw [eq,Nat.mul_succ]
    exact ⟨_,p.grow bx by' sx sy sxy⟩

theorem plant (base : ℕ) (cp : Copies k h m d) (off : Offset k d l M r Z) (gpos : 0 < g)
    (room : 100*(d+g+2+2*g*(4*(bs.length+2*d))) ≤ k) :
    ∃ es, Planted base g k bs d Z es := by
  by_cases hd : d = 0
  · have := off.high
    subst d
    rw [Nat.mul_zero,Nat.zero_mul] at this
    rw [show Z = 0 by omega]
    exact ⟨[],Planted.empty⟩
  have pos : 0 < d := Nat.pos_of_ne_zero hd
  have lo : 2*k ≤ Z/d := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [Nat.mul_right_comm]
    exact off.low)
  have hi : 10*(Z/d) ≤ 41*k := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc 10,Nat.mul_right_comm 41]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self Z d)).trans off.high
  have even := cp.even
  have hn : 2*(d/2) = d := by omega
  have e : Z%d ≤ 2*(d/2) := hn.symm ▸ (Nat.mod_lt Z pos).le
  have fit : 100*(2*(d/2)+g+2+2*g*(4*(bs.length+4*(d/2)))) ≤ k := by
    rw [hn,show 4*(d/2) = 2*d by omega]
    exact room
  have := allocate base gpos e lo hi fit
  rw [hn,Nat.div_add_mod] at this
  exact this

#print axioms Planted.grow
#print axioms allocate
#print axioms plant

end Cut.Join.Grid
