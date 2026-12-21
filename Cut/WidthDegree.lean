import Cut.WidthTotal
import Cut.JoinStemPaths

/-!
Cancelling the incidences on a union of prescribed paths. We do this
with an arbitrary test function so that the same cancellation gives
the moment, the capped moment and both prefix counts.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}

theorem flat_sum {α β M : Type*} [AddMonoid M] (xs : List α) (f : α → List β) (g : β → M) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem sum_fin {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ i, f i := by
  have he : (List.finRange m).toFinset = univ := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange m),he]

theorem sum_split (I : Initial L p K J B E h g N) {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    (I.short.map f).sum + ((List.range I.n).map (fun j => f (I.name j))).sum = ∑ i, f i := by
  have he := (I.selected.split.map f).sum_eq
  rw [List.map_append,List.sum_append,List.map_map,sum_fin] at he
  exact he

theorem sub_lists {α : Type*} (xs : List α) (f g : α → ℤ) :
    (xs.map (fun i => f i - g i)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

def incidenceSum (f : Vertex → ℤ) (e : Step) := f e.1 + f e.2

def continuous (xs : List Step) (x y : Vertex) :=
  xs.map Prod.fst ++ [y] = x :: xs.map Prod.snd

theorem endpoints {xs : List Step} {x y : Vertex} (h : continuous xs x y) (f : Vertex → ℤ) :
    (xs.map (incidenceSum f)).sum =
      2*((xs.map Prod.snd).map f).sum + f x - f y ∧
    (xs.map (incidenceSum f)).sum =
      2*((xs.map Prod.fst).map f).sum + f y - f x := by
  have ht := congrArg (fun vs => (List.map f vs).sum) h
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,List.map_map,Function.comp_def] at ht
  unfold incidenceSum
  simp only [List.sum_map_add,List.map_map,Function.comp_def]
  constructor <;> linarith only [ht]

theorem internal {xs : List Step} {x y : Vertex} (h : continuous xs x y)
    (ne : xs ≠ []) (f : Vertex → ℤ) :
    (xs.map (incidenceSum f)).sum =
      2*((xs.map Prod.fst).tail.map f).sum + (f x + f y) := by
  have he := (endpoints h f).2
  cases xs with
  | nil => contradiction
  | cons e xs =>
    have eq : e.1 = x := (List.cons.inj h).1
    simp only [List.map_cons,List.sum_cons,eq,List.tail_cons] at he ⊢
    omega

def localValue (s : Bool) (f : ℕ → ℤ) (x : Vertex) := if x.side = s then f x.rank else 0

def inc (z : Principal m → ℤ) (p : SkeletonShape m) (i : Fin m) :=
  z (some i) + z (p i)

theorem split_incidence (I : Initial L p K J B E h g N) (root : p.Rooted)
    (z : Principal m → ℤ) :
    2*(∑ x, z x) - (∑ i, inc z p i) = z (some I.cut) + z (p I.cut) +
      ∑ x ∈ descend I.parent univ, (z x-z (I.parent x)) := by
  have hn : some I.cut ≠ p I.cut := fun e => I.selected.separated (congrArg I.side e)
  have he := sum_sdiff (subset_univ ({some I.cut,p I.cut} : Finset (Principal m))) (f := z)
  rw [sum_pair hn,← nonroots I.roots] at he
  obtain ⟨img,inj⟩ := children_image I.roots I.selected.toDivision root
  have edge : ∑ i ∈ univ.erase I.cut, inc z p i =
      ∑ x ∈ descend I.parent univ, (z x+z (I.parent x)) := by
    rw [← img,sum_image inj]
    apply Finset.sum_congr rfl
    intro i hi
    rcases orientation I.roots i (mem_erase.mp hi).1 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₂,h₁,inc]
    · rw [h₂,h₁,inc,add_comm]
  rw [← add_sum_erase _ (inc z p) (mem_univ I.cut),edge,inc,sum_sub_distrib,sum_add_distrib]
  omega

theorem local_incidence (I : Initial L p K J B E h g N) (root : p.Rooted)
    (s : Bool) (f : ℕ → ℤ) :
    let z := localValue s f ∘ I.principal
    2*(∑ x, z x) - (∑ i, inc z p i) =
      f (I.base s) + ∑ x ∈ I.children s, (f (I.rank s x)-f (I.rank s (I.parent x))) := by
  dsimp only
  rw [split_incidence I root]
  apply congrArg₂ (· + ·)
  · have one (x : Principal m) (hx : I.parent x = x) :
        (localValue s f ∘ I.principal) x = if I.side x = s then f (I.base s) else 0 := by
      simp only [Function.comp_def,localValue,Initial.principal,Initial.rank,
        (I.ordered _).zero _ hx]
      split
      · rename_i h
        rw [h,Nat.add_zero]
      · rfl
    rw [one _ ((I.roots.roots _).mpr (Or.inl rfl)),one _ ((I.roots.roots _).mpr (Or.inr rfl))]
    have hs := I.selected.separated
    cases s <;> cases a : I.side (some I.cut) <;> cases b : I.side (p I.cut) <;>
      simp [a,b] at hs ⊢
  · have eq : I.children s = (descend I.parent univ).filter (fun x => I.side x = s) := by
      ext x
      simp [I.mem_children,descend,and_comm]
    rw [eq]
    conv => rhs; rw [sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Function.comp_def,localValue,Initial.principal,I.roots.same]
    split <;> simp_all only [sub_zero]

#print axioms endpoints
#print axioms split_incidence
#print axioms local_incidence

end Cut.Join.Grid.Width
