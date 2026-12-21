import Cut.RootDebts
import Cut.RootBridge

/-!
Insert the seven blank vertices on each connector in tree order.
The debt assigned earlier is never the starting label, even if a
previous connector has just supplied that label.
-/

namespace Cut.Root

open G57 List Rows Scaffold

variable {V : Type*} {R : Rooting V} {a : V → Forest V} {s : ℕ}
    {rs xs : Rows V} {ds : List ℕ} {ws : List (Block V)} {vs : List V}

theorem connect (ord : run R vs ws) (e : Issued R.parent a (factor*s) rs xs)
    (starts : vs ⊆ keys rs) (backs : ∀ w ∈ ws, w.back ⊆ keys rs) (upper : ∀ w ∈ ws, tall (factor*s) rs w)
    (asn : Assigned rs ws ds) (paid : ds ⊆ values rs) (small : ∀ d ∈ ds, d < 3*(factor*s))
    (cap : (book rs xs).length + 7*ws.length + 1 ≤ 100*s) :
    ∃ us, Issued R.parent a (factor*s) (us ++ rs) xs ∧
      (keys us).Perm (ws.flatMap Block.pre) ∧
      ∀ f, fits (us ++ rs) f →
        ((ws.flatMap Block.runway).map (due R.parent f)).Perm (ds ++ values us) := by
  induction ws generalizing rs vs ds with
  | nil =>
    cases ds with
    | nil => exact ⟨[],e,Perm.refl [],fun _ _ => Perm.refl []⟩
    | cons => exact asn.elim
  | cons w ws ih =>
    cases ds with
    | nil => exact asn.elim
    | cons d ds =>
      rw [run] at ord
      rw [Assigned] at asn
      obtain ⟨hs,small⟩ := forall_mem_cons.mp small
      obtain ⟨head,upper⟩ := forall_mem_cons.mp upper
      obtain ⟨H,hh,hi⟩ := head
      obtain ⟨p,hp⟩ := in_rows (starts ord.1.start)

      have sp : Sized (factor*s) p := e.labels _ (mem_map_of_mem hp)
      have sh : Sized (factor*s) H := e.labels _ (mem_map_of_mem hh)
      have sd := e.labels d (paid mem_cons_self)
      have span : Span (factor*s) p d H :=
        ⟨sp.1,sp.2.1,sd.1,hs,fun eq => asn.1 (eq ▸ hp),hi,sh.2.1,sp.2.2,sd.2.2,sh.2.2⟩
      rw [length_cons] at cap
      obtain ⟨ys,b,fr⟩ := bridge span (book rs xs) (ample_of_count (s := s) (by omega) le_rfl)
      let us := w.pre.zip ys
      have len := b.size.trans w.len.symm
      have kv : keys us = w.pre := zip_keys len
      have vv : values us = ys := zip_values len
      have iss : Issued R.parent a (factor*s) (us ++ rs) xs :=
        e.add (by rw [vv]; exact fr) (by rw [vv]; exact b.range)
      have incl : keys rs ⊆ keys (us ++ rs) := by
        rw [keys_append]
        exact subset_append_right ..
      obtain ⟨back,backs⟩ := forall_mem_cons.mp backs
      have st : vs ++ w.nodes ⊆ keys (us ++ rs) := by
        intro z hz
        rcases mem_append.mp hz with hv | hw
        · exact incl (starts hv)
        rcases mem_append.mp hw with hx | hx
        · rw [keys_append,kv]
          exact mem_append_left _ hx
        · exact incl (back hx)

      have up : ∀ u ∈ ws, tall (factor*s) (us ++ rs) u := by
        intro u hu
        obtain ⟨i,hm,hl⟩ := upper u hu
        exact ⟨i,mem_append_right _ hm,hl⟩
      have sub : ds ⊆ values rs := fun _ hz => paid (mem_cons_of_mem _ hz)
      have guard : Assigned (us ++ rs) ws ds := by
        apply asn.2.extend
        rw [vv]
        exact fun _ hz hx => (fr.clear _ hx _ (mem_append_left _ (sub hz))).ne rfl
      have debt : ds ⊆ values (us ++ rs) := by
        rw [values_append]
        exact fun _ hz => mem_append_right _ (sub hz)
      obtain ⟨ts,issue,keys',cost⟩ := ih ord.2 iss st (fun z hz _ hx => incl (backs z hz hx))
        up guard debt small (by rw [book_size,← key_length,kv,w.len]; omega)
      refine ⟨ts ++ us,by rw [append_assoc]; exact issue,?_,?_⟩
      · rw [keys_append,kv,flatMap_cons]
        exact perm_append_comm.trans (keys'.append_left _)
      intro f fit
      rw [append_assoc] at fit
      have h := cost f fit
      obtain ⟨fu,frs⟩ := fits_append.mp (fits_append.mp fit).2
      have read := fu.read
      rw [kv,vv] at read
      have path : Follows R.parent w.start w.runway :=
        (Follows.split (xs := w.pre) (y := w.a) (ys := w.tail) ord.1.arc).1
      rw [flatMap_cons,map_append,path.pay,Block.runway,map_append,read,map_singleton,
        frs.at_key hp,frs.at_key hh,values_append,vv]
      apply (b.pays.append h).trans
      rw [perm_iff_count]
      intro i
      simp only [count_cons,count_append]
      omega

#print axioms connect

end Cut.Root
