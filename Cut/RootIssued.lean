import Cut.RootScaffold

/-!
While issuing labels on the exposed paths, some short forests
may already have been filled. Every remaining attachment has its
own reserve of forced halves.
-/

namespace Cut.Root

open G57 List

variable {V : Type*}

theorem Fresh.permute {us xs ys : List ℕ} (h : Fresh us xs) (e : xs.Perm ys) :
    Fresh us ys :=
  ⟨e.pairwise h.inside Apart.symm,fun _ hx => h.clear _ (e.symm.subset hx)⟩

theorem Fresh.joint {us xs : List ℕ} (h : Fresh us xs) (nd : us.Nodup) :
    (xs ++ us).Nodup := by
  apply nodup_append.mpr
  exact ⟨h.unique,nd,fun _ hx _ hy => (h.clear _ hx _ hy).ne⟩

theorem weight_append (a : V → Forest V) (xs ys : List V) :
    weight a (xs ++ ys) = weight a xs + weight a ys := by
  simp [weight]

theorem weight_perm (a : V → Forest V) {xs ys : List V} (e : xs.Perm ys) :
    weight a xs = weight a ys :=
  (e.flatMap_right fun x => (a x).verts).length_eq

namespace Rows

variable {p : V → V} {a : V → Forest V} {us vs rs ws xs ys : Rows V}
    {f : V → ℕ} {F n : ℕ}

theorem fits.permute (h : fits rs f) (e : rs.Perm ws) : fits ws f :=
  fun _ hz => h _ (e.symm.subset hz)

theorem Beneath.append (h : Beneath p a rs xs) (k : Beneath p a ws ys) :
    Beneath p a (rs ++ ws) (xs ++ ys) := by
  constructor
  · rw [keys_append,keys_append,flatMap_append]
    exact h.names.append k.names
  · intro f hr he
    obtain ⟨hr,hw⟩ := fits_append.mp hr
    obtain ⟨hx,hy⟩ := fits_append.mp he
    rw [keys_append,map_append,values_append]
    exact (h.paid f hr hx).append (k.paid f hw hy)

theorem Beneath.permute (h : Beneath p a rs xs) (e : rs.Perm ws) : Beneath p a ws xs :=
  ⟨h.names.trans ((e.map _).flatMap_right _),fun f hf => h.paid f (hf.permute e.symm)⟩

def book (rs xs : Rows V) := values rs ++ values xs

def Sized (F x : ℕ) := 0 < x ∧ x ≤ 10000*F ∧ modulus ∣ x

def High (F x : ℕ) := F < x ∧ x ≤ 10000*F ∧ modulus ∣ x

theorem High.sized {x : ℕ} (h : High F x) : Sized F x := ⟨by have := h.1; omega,h.2⟩

structure Issued (p : V → V) (a : V → Forest V) (F : ℕ) (rs xs : Rows V) : Prop where
  nd : (book rs xs).Nodup
  labels : ∀ x ∈ values rs, Sized F x
  extra : ∀ x ∈ values xs, 0 < x ∧ x ≤ 10000*F
  split : ∃ ws zs : Rows V, rs.Perm (ws ++ zs) ∧ Beneath p a zs xs ∧
    (values ws).Pairwise Apart ∧ ∀ z ∈ values ws, F < z ∧ Hold z 41 (book rs xs)

theorem Issued.empty (p : V → V) (a : V → Forest V) (F : ℕ) : Issued p a F [] [] := by
  refine ⟨nodup_nil,by simp [values],by simp [values],[],[],Perm.refl [],
    ⟨Perm.refl [],fun _ _ _ => Perm.refl []⟩,by simp [values],by simp [values]⟩

theorem Issued.free (h : Issued p a F rs xs) : (values rs).Nodup :=
  (nodup_append.mp h.nd).1

theorem Issued.permute (h : Issued p a F rs xs) (e : rs.Perm ws) : Issued p a F ws xs := by
  have pm : (values rs).Perm (values ws) := e.map _
  obtain ⟨t,z,g,b,sep,r⟩ := h.split
  refine ⟨(pm.append_right _).nodup h.nd,fun x hx => h.labels _ (pm.symm.subset hx),
    h.extra,t,z,e.symm.trans g,b,sep,?_⟩
  exact fun y hy => ⟨(r y hy).1,(r y hy).2.mono ((pm.symm.append_right _).subset)⟩

theorem Issued.add (h : Issued p a F rs xs)
    (fr : Fresh (book rs xs) (values us)) (high : ∀ x ∈ values us, High F x) :
    Issued p a F (us ++ rs) xs := by
  obtain ⟨t,z,g,b,sep,r⟩ := h.split
  have pm : (values rs).Perm (values t ++ values z) := by
    rw [← values_append]
    exact g.map _
  have sub : values t ⊆ book rs xs :=
    fun _ hy => mem_append_left _ (pm.symm.subset (mem_append_left _ hy))
  have eq : book (us ++ rs) xs = values us ++ book rs xs := by
    simp [book,values_append]
  refine ⟨eq.symm ▸ fr.joint h.nd,?_,h.extra,us ++ t,z,?_,b,?_,?_⟩
  · rw [values_append]
    exact forall_mem_append.mpr ⟨fun _ hy => (high _ hy).sized,h.labels⟩
  · rw [append_assoc]
    exact g.append_left _
  · rw [values_append]
    exact pairwise_append.mpr ⟨fr.inside,sep,fun _ hy _ hz => fr.clear _ hy _ (sub hz)⟩
  · rw [values_append,eq]
    intro y hy
    rcases mem_append.mp hy with hy | hy
    · exact ⟨(high _ hy).1,Hold.fresh hy (by decide) (high _ hy).sized.1 fr⟩
    · exact ⟨(r y hy).1,(r y hy).2.transfer (by decide) fr (sub hy)⟩

#print axioms Issued.add

end Rows
end Cut.Root
