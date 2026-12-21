import Cut.RootBurst

/-!
The processed suffixes are stored in reverse order. A queue
records unprocessed suffixes whose heads have already been
paid for at a cut. Each processed or queued suffix corresponds
to one outstanding debt.
-/

namespace Cut.Root.Scaffold

open G57 List Rows

variable {V : Type*}

def tall (F : ℕ) (rs : Rows V) (w : Block V) :=
  ∃ h, (w.a,h) ∈ rs ∧ 9900*F < h

structure Prefix (S : Scaffold V) (R : Rooting V) (a : V → Forest V) (s : ℕ)
    (done : List (Block V)) (ps : Queue V) (rs xs : Rows V) (ds : List ℕ) : Prop where
  issued : Issued R.parent a (factor*s) rs xs
  heads : marks ps ⊆ rs
  completed : ∀ w ∈ done, tall (factor*s) rs w
  roof : ∃ h, (S.top,h) ∈ rs ∧ 3*(factor*s) ≤ h
  count : ds.length = done.length + ps.length
  small : ∀ d ∈ ds, d < 3*(factor*s)
  vertices : (keys rs).Perm (S.trio ++ done.flatMap Block.back ++ keys (marks ps))
  cost : ∀ f, f R.root = 0 → fits rs f →
    (values rs).Perm (ds ++ (S.trio ++ done.flatMap Block.tail).map (due R.parent f))

variable {S : Scaffold V} {R : Rooting V} {a : V → Forest V} {s g h : ℕ}
    {done : List (Block V)} {ps qs : Queue V} {rs xs us ys : Rows V}
    {ds es : List ℕ} {w u v t : Block V}

theorem Prefix.front (b : S.Prefix R a s done ((w,h)::ps) rs xs ds) : (w.a,h) ∈ rs :=
  b.heads mem_cons_self

theorem Prefix.sized (b : S.Prefix R a s done ((w,h)::ps) rs xs ds) : Sized (factor*s) h :=
  b.issued.labels _ (mem_map_of_mem b.front)

theorem Prefix.step (b : S.Prefix R a s done ((w,h)::ps) rs xs ds)
    (hi : 9950*(factor*s) ≤ h) (e : Issued R.parent a (factor*s) (us ++ rs) ys)
    (heads : marks qs ⊆ us) (count : es.length = qs.length)
    (small : ∀ d ∈ es, d < 3*(factor*s))
    (vertices : (keys us).Perm (w.tail ++ keys (marks qs)))
    (cost : ∀ f, fits us f → f w.a = h →
      (values us).Perm (es ++ w.tail.map (due R.parent f))) :
    S.Prefix R a s (w::done) (ps ++ qs) (us ++ rs) ys (es ++ ds) := by
  classical
  refine ⟨e,?_,?_,?_,?_,forall_mem_append.mpr ⟨small,b.small⟩,?_,?_⟩
  · rw [marks_append]
    intro x hx
    rcases mem_append.mp hx with hx | hx
    · exact mem_append_right _ (b.heads (mem_cons_of_mem _ hx))
    · exact mem_append_left _ (heads hx)
  · rw [forall_mem_cons]
    refine ⟨⟨h,mem_append_right _ b.front,?_⟩,?_⟩
    · have := b.sized.1
      omega
    · intro z hz
      obtain ⟨i,hm,hl⟩ := b.completed _ hz
      exact ⟨_,mem_append_right _ hm,hl⟩

  · obtain ⟨i,hm,hl⟩ := b.roof
    exact ⟨_,mem_append_right _ hm,hl⟩
  · have := b.count
    simp only [length_append,length_cons] at this ⊢
    omega
  · rw [keys_append,marks_append,keys_append,flatMap_cons]
    apply (vertices.append b.vertices).trans
    have eq : keys (marks ((w,h)::ps)) = w.a :: keys (marks ps) := rfl
    have eq' : w.back = w.a :: w.tail := rfl
    rw [eq,eq',perm_iff_count]
    intro i
    simp only [count_cons,count_append]
    omega
  · intro f hz hf
    obtain ⟨fu,fr⟩ := fits_append.mp hf
    rw [values_append,flatMap_cons]
    apply ((cost f fu (fr.at_key b.front)).append (b.cost f hz fr)).trans
    rw [perm_iff_count]
    intro i
    simp only [map_append,count_append]
    omega

theorem Prefix.internal (b : S.Prefix R a s done ((w,h)::ps) rs xs ds)
    (hi : 9950*(factor*s) ≤ h) (e : Issued R.parent a (factor*s) (us ++ rs) ys)
    (k : Burst R.parent w u v t h g s qs us es) :
    S.Prefix R a s (w::done) (ps ++ qs) (us ++ rs) ys (es ++ ds) :=
  b.step hi e k.heads (by rw [k.count,← length_map (f := Prod.fst) (as := qs),k.order]; rfl)
    k.small k.vertices k.cost

theorem Prefix.terminal (b : S.Prefix R a s done ((w,h)::ps) rs xs ds)
    (hi : 9950*(factor*s) ≤ h) (arc : Follows R.parent w.a w.tail)
    (cap : (book rs xs).length+4 ≤ 100*s) :
    ∃ vs, S.Prefix R a s (w::done) ps vs xs ds ∧
      (book vs xs).length = (book rs xs).length + 6 := by
  obtain ⟨ls,len,fr,high,pay⟩ := draw2 _ cap hi b.sized
  let us := w.tail.zip ls
  have kv : keys us = w.tail := zip_keys len
  have vv : values us = ls := zip_values len
  have iss : Issued R.parent a (factor*s) (us ++ rs) xs :=
    b.issued.add (by rw [vv]; exact fr) (by rw [vv]; exact high)
  have cost : ∀ f, fits us f → f w.a = h →
      (values us).Perm ([] ++ w.tail.map (due R.parent f)) := by
    intro f hf head
    have read := hf.read
    rw [kv,vv] at read
    rw [nil_append,arc.pay,head,read,vv]
    exact pay.symm
  have e := b.step (qs := []) hi iss (by simp [marks]) rfl (by simp)
    (by rw [kv]; simp [keys,marks]) cost
  refine ⟨us ++ rs,by simpa using e,?_⟩
  rw [book_size,← key_length,kv,Nat.add_comm]
  rfl

#print axioms Prefix.internal
#print axioms Prefix.terminal

end Cut.Root.Scaffold
