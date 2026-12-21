import Cut.RootWeighted

/-!
The duty at a vertex is the distance from its parent. Splitting
a block after the first eight edges leaves the six duties of
the suffix to be computed during the cuts.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*} {p : V → V} {x y : V} {xs ys : List V}

theorem Follows.pay (a : Follows p x xs) (f : V → ℕ) :
    xs.map (due p f) = lengths (f x) (xs.map f) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [Follows] at a
    rw [map_cons,map_cons,lengths,ih a.2]
    simp only [due,a.1,gap,Nat.dist]
    congr 1
    omega

theorem Follows.split (a : Follows p x (xs ++ y :: ys)) :
    Follows p x (xs ++ [y]) ∧ Follows p y ys := by
  induction xs generalizing x with
  | nil => exact ⟨⟨a.1,trivial⟩,a.2⟩
  | cons z zs ih =>
    rw [cons_append,Follows] at a
    obtain ⟨b,c⟩ := ih a.2
    exact ⟨⟨a.1,b⟩,c⟩

theorem run.arc {R : Rooting V} {ws : List (Block V)} (ok : run R xs ws) :
    ∀ w ∈ ws, Follows R.parent w.start w.nodes := by
  induction ws generalizing xs with
  | nil => simp
  | cons w ws ih =>
    rw [run] at ok
    exact forall_mem_cons.mpr ⟨ok.1.arc,ih ok.2⟩

theorem Scaffold.Valid.arc {S : Scaffold V} {R : Rooting V} (h : S.Valid R)
    {w : Block V} (hw : w ∈ S.blocks) : Follows R.parent w.a w.tail :=
  (Follows.split (xs := w.pre) (y := w.a) (ys := w.tail) (run.arc h.ordered _ hw)).2

abbrev Queue (V : Type*) := List (Block V × ℕ)

def marks (ps : Queue V) : Rows V := ps.map (fun z => (z.1.a,z.2))

theorem keys_marks (ps : Queue V) :
    keys (marks ps) = (ps.map Prod.fst).map Block.a := by simp [keys,marks]

theorem marks_append (ps qs : Queue V) : marks (ps ++ qs) = marks ps ++ marks qs := map_append

theorem in_rows {rs : Rows V} {v : V} (hv : v ∈ keys rs) : ∃ t, (v,t) ∈ rs := by
  obtain ⟨⟨x,n⟩,hx,he⟩ := mem_map.mp hv
  change x = v at he
  subst v
  exact ⟨_,hx⟩

theorem Rows.fits.at_key {rs : Rows V} {f : V → ℕ} (h : fits rs f) {v : V} {t : ℕ}
    (m : (v,t) ∈ rs) : f v = t := h (v,t) m

theorem Rows.fits.restrict {rs us : Rows V} {f : V → ℕ} (h : fits rs f) (i : us ⊆ rs) :
    fits us f := fun _ hz => h _ (i hz)

theorem Rows.book_add (us rs xs : Rows V) :
    book (us ++ rs) xs = values us ++ book rs xs := by simp [book,values_append]

theorem Rows.book_size (us rs xs : Rows V) :
    (book (us ++ rs) xs).length = us.length + (book rs xs).length := by
  rw [book_add,length_append,values,length_map]

theorem Rows.key_length (rs : Rows V) : (keys rs).length = rs.length := length_map _

theorem Rows.Issued.mix {a : V → Forest V} {rs xs us vs : Rows V} {s g : ℕ}
    (h : Issued p a (factor*s) rs xs)
    (fr : Fresh (book rs xs) (values us ++ values vs))
    (ok : ∀ x ∈ keys us, (a x).under p x ∧ (a x).shallow 41)
    (low : ∀ x ∈ values us, factor*g < x ∧ Sized (factor*s) x)
    (high : ∀ x ∈ values vs, High (factor*s) x)
    (cap : (book rs xs).length + (us ++ vs).length + weight a (keys us) + 1 ≤ 100*g) :
    ∃ ys, Issued p a (factor*s) ((us ++ vs) ++ rs) ys ∧
      (book ((us ++ vs) ++ rs) ys).length =
        (book rs xs).length + (us ++ vs).length + weight a (keys us) := by
  obtain ⟨hl,hh,hc⟩ := pairwise_append.mp fr.inside
  have fresh : Fresh (book rs xs) (values vs) :=
    ⟨hh,fun _ hy => fr.clear _ (mem_append_right _ hy)⟩
  have fresh' : Fresh (book (vs ++ rs) xs) (values us) := by
    rw [book_add]
    refine ⟨hl,fun _ hy => forall_mem_append.mpr ⟨hc _ hy,fr.clear _ (mem_append_left _ hy)⟩⟩
  rw [length_append] at cap
  obtain ⟨ys,e,b⟩ := (h.add fresh high).fill fresh' ok low (by rw [book_size]; omega)
  rw [append_assoc]
  exact ⟨ys,e,by rw [b,book_size,length_append]; omega⟩

#print axioms Rows.Issued.mix

end Cut.Root
