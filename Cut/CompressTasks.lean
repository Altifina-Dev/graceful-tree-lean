import Cut.CompressDecor

/-!
Each collection of orders accounts for a specified set of new
vertices and a specified list of old child edges. The lists may
be reordered when put together.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

def agrees (K : Finset V) (f : V → Anchor) (a Q : ℤ) (g : V → ℤ) :=
  ∀ z ∈ K, g z = old f a Q z

def price (f : V → Anchor) (a Q : ℤ) (e : V × V) :=
  mag (old f a Q e.1 - old f a Q e.2)

def Task (R : Rooting V) (K : Finset V) (f : V → Anchor) (a Q : ℤ) (I : ℕ)
    (ls : List (Link V)) (xs : List V) :=
  ∃ (rs : List Order) (ys : List V), ys.Perm xs ∧ nodes rs = ys.length ∧
    (∀ r ∈ rs, r.valid I) ∧ ∀ {L}, Run rs L → ∀ g, agrees K f a Q g →
      Reads g a Q ys L →
      ((ls.map Link.bot ++ ys).map (cost R g)).Perm
        ((ls.map ends).map (price f a Q) ++ L.map (Edge.length a Q))

namespace Task

variable {R : Rooting V} {K : Finset V} {f : V → Anchor} {a Q : ℤ} {I : ℕ}
    {ls ts : List (Link V)} {xs ys : List V}

theorem empty : Task R K f a Q I [] [] := by
  refine ⟨[],[],Perm.refl [],rfl,by simp,?_⟩
  intro L h
  cases h
  exact fun _ _ _ => Perm.refl []

theorem append (u : Task R K f a Q I ls xs) (v : Task R K f a Q I ts ys) :
    Task R K f a Q I (ls ++ ts) (xs ++ ys) := by

  obtain ⟨rs,us,pm,n,h,c⟩ := u
  obtain ⟨ss,vs,q,m,j,d⟩ := v
  refine ⟨rs ++ ss,us ++ vs,pm.append q,by rw [nodes_append,length_append,n,m],
    forall_mem_append.mpr ⟨h,j⟩,?_⟩
  intro L run g keep read
  obtain ⟨B,C,rfl,b,e⟩ := split_run run
  obtain ⟨rb,rc⟩ := read.split (b.size.trans n)
  apply Perm.trans _ (((c b g keep rb).append (d e g keep rc)).trans _)
  all_goals
    rw [perm_iff_count]
    intro i
    simp only [map_append,count_append]
    omega

theorem single {x : V} (hx : x ∈ K) (avail : Ready R x xs)
    (bound : mag (f x).x ≤ I ∧ (4 : ℤ) ∣ (f x).x) :
    Task R K f a Q I [] xs := by
  have prog : Can R x xs (if (f x).x = 0 then .zero else .regular) := by
    split
    · exact avail.1
    · exact avail.2
  obtain ⟨s,ys,pm,ok⟩ := prog
  refine ⟨[Order.branches (f x) s],ys,pm,by simp [nodes,Order.size,ok.1],
    forall_mem_singleton.mpr bound,?_⟩
  intro L h g keep read
  cases single_run h with
  | branches v => exact Perm.of_eq (ok.2 v _ _ _ (keep _ hx) read)

theorem roots {ps : Roots V} (keys : ∀ z ∈ ps, z.1 ∈ K)
    (avail : ∀ z ∈ ps, Ready R z.1 z.2)
    (bound : ∀ z ∈ K, mag (f z).x ≤ I ∧ (4 : ℤ) ∣ (f z).x) :
    Task R K f a Q I [] (branches ps) := by

  induction ps with
  | nil => exact empty
  | cons z ps ih =>
    obtain ⟨k,ks⟩ := forall_mem_cons.mp keys
    obtain ⟨r,rs⟩ := forall_mem_cons.mp avail
    exact (single k r (bound _ k)).append (ih ks rs)

#print axioms roots

end Task
end Cut.Compress
