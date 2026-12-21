import Cut.RootRows

/-!
Attach a family of short forests to previously issued labels.
Each protected root is used once, so the subsequent forced halves
cannot consume the reservations for other roots.
-/

namespace Cut.Root

open G57 List

variable {V : Type*}

def weight (a : V → Forest V) (xs : List V) := (xs.flatMap (fun x => (a x).verts)).length

namespace Rows

variable {a : V → Forest V} {n b h : ℕ} {us : List ℕ}
    {rs extra : Rows V} {p : V → V}

structure Beneath (p : V → V) (a : V → Forest V) (rs extra : Rows V) : Prop where
  names : (keys extra).Perm ((keys rs).flatMap (fun x => (a x).verts))
  paid : ∀ f, fits rs f → fits extra f →
    ((keys extra).map (due p f)).Perm (values extra)

theorem Beneath.count (h : Beneath p a rs extra) :
    (values extra).length = weight a (keys rs) := by
  rw [weight,← h.names.length_eq]
  simp [keys,values]

theorem Beneath.cons {x : V} {y : ℕ} {xs : List ℕ}
    (ok : (a x).under p x) (g : (a x).Grown b y us xs) (c : Beneath p a rs extra) :
    Beneath p a ((x,y)::rs) ((a x).verts.zip xs ++ extra) := by
  constructor
  · rw [keys_append,zip_keys g.size]
    exact c.names.append_left _
  · intro f hr he
    obtain ⟨eq,hf⟩ := fits_cons.mp hr
    obtain ⟨hz,hx⟩ := fits_append.mp he
    rw [keys_append,values_append,map_append,zip_keys g.size,zip_values g.size]
    have hh := hz.read
    rw [zip_keys g.size,zip_values g.size] at hh
    exact (g.actual f p x ok eq hh).append (c.paid _ hf hx)

def Pending (p : V → V) (a : V → Forest V) (rs : Rows V) (us : List ℕ) (n F : ℕ) :=
  ∀ z ∈ rs, (a z.1).under p z.1 ∧ (a z.1).shallow 41 ∧ z.2 ≤ F ∧ Forest.Ready us n 41 z.2

structure Expanded (p : V → V) (a : V → Forest V) (rs extra : Rows V) (us : List ℕ)
    (F : ℕ) : Prop extends Beneath p a rs extra where
  distinct : (values extra ++ us).Nodup
  range : ∀ x ∈ values extra, 0 < x ∧ x ≤ F
  hold : ∀ z ∈ us, Hold z 41 us → (∀ x ∈ values rs, Apart z x) → Hold z 41 (values extra ++ us)

theorem expand {F : ℕ} (nd : us.Nodup) (sep : (values rs).Pairwise Apart)
    (pending : Pending p a rs us n F) (cap : us.length+weight a (keys rs) ≤ n) :
    ∃ extra, Expanded p a rs extra us F := by
  induction rs generalizing us with
  | nil =>
    exact ⟨[],⟨⟨Perm.refl [],fun _ _ _ => Perm.refl []⟩,nd,by simp [values],fun _ _ h _ => h⟩⟩
  | cons z rs ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨⟨under,depth,bound,ready⟩,tail⟩ := forall_mem_cons.mp pending
    obtain ⟨hs,sep⟩ := pairwise_cons.mp sep
    change ∀ t ∈ values rs, Apart y t at hs
    change Forest.Ready us n 41 y at ready
    change (a x).under p x at under
    change (a x).shallow 41 at depth
    change y ≤ F at bound
    have count : weight a (keys ((x,y)::rs)) = (a x).verts.length + weight a (keys rs) := by
      simp [keys,weight]
    rw [count] at cap
    obtain ⟨xs,g⟩ := (a x).grow ready (by omega) depth
    have pr : Pending p a rs (xs ++ us) n F := by
      intro z hz
      obtain ⟨h₁,h₂,h₃,r⟩ := tail z hz
      refine ⟨h₁,h₂,h₃,g.nd,mem_append_right _ r.mem,?_,r.short,r.high,r.div⟩
      exact g.preserves _ r.mem 41 (by decide) r.reserve
        (apart_remote (hs _ (mem_map_of_mem hz)).symm (by decide))
    obtain ⟨e,he⟩ := ih g.nd sep pr (by rw [length_append,g.size]; omega)
    have perm : (values e ++ (xs ++ us)).Perm (values ((a x).verts.zip xs ++ e) ++ us) := by
      rw [values_append,zip_values g.size,perm_iff_count]
      intro w
      simp only [count_append]
      omega
    refine ⟨_,he.toBeneath.cons under g,perm.nodup he.distinct,?_,?_⟩
    · rw [values_append,zip_values g.size]
      intro w hw
      rcases mem_append.mp hw with hx | hx
      · have := g.bound w hx
        omega
      · exact he.range _ hx
    · intro w hw h₁ h₂
      obtain ⟨ht,hz⟩ := forall_mem_cons.mp h₂
      have hh := g.preserves w hw 41 (by decide) h₁ (apart_remote ht (by decide))
      exact (he.hold w (mem_append_right _ hw) hh hz).mono perm.symm.subset

#print axioms expand

end Rows

end Cut.Root
