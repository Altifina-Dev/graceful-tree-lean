import Cut.MixRepairExtend

/-!
Pack a list of ordered columns as a list of tagged entries.
The equal counts and row of sums survive subtraction of full rows.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

def tagged (e : Edge) (xs : List ℤ) := xs.map (Prod.mk e)
def collect (es : List Edge) (xs : Orders) := es.flatMap (fun e => tagged e (xs e))

def extract (e : Edge) (ps : List Port) := (ps.filter (fun z => z.1 == e)).map Prod.snd

def totals (fs : List Pot) : Pot := fun a => (fs.map (fun f => f a)).sum

def Balanced (path : Bool) (xs : Orders) (s : ℕ) (S : Pot) :=
  ∀ e ∈ edges path, (xs e).length = s ∧ (xs e).sum = read e S

def Small (path : Bool) (K : ℤ) (xs : Orders) :=
  ∀ e ∈ edges path, ∀ x ∈ xs e, Within K x

variable {path : Bool} {K : ℤ} {s : ℕ} {S : Pot} {es : List Edge} {e : Edge} {xs : Orders}

theorem mem_collect {z : Port} :
    z ∈ collect es xs ↔ z.1 ∈ es ∧ z.2 ∈ xs z.1 := by
  cases z
  simp [collect,tagged,mem_flatMap]

theorem collect_length (h : ∀ e ∈ es, (xs e).length = s) :
    (collect es xs).length = es.length*s := by
  induction es with
  | nil => simp [collect]
  | cons e es ih =>
    have step : collect (e::es) xs = tagged e (xs e) ++ collect es xs := by
      simp only [collect,flatMap_cons]
    rw [step,length_append,tagged,length_map,h _ mem_cons_self,
      ih (fun _ m => h _ (mem_cons_of_mem _ m)),length_cons,Nat.succ_mul,Nat.add_comm]

theorem extract_append (e : Edge) (u v : List Port) :
    extract e (u ++ v) = extract e u ++ extract e v := by
  simp only [extract,filter_append,map_append]

theorem extract_cons (e : Edge) (v : List Port) (d : Edge) (x : ℤ) :
    extract e ((d,x)::v) = if d = e then x :: extract e v else extract e v := by
  by_cases eq : d = e <;> simp [extract,eq]

theorem extract_tagged (e d : Edge) (zs : List ℤ) :
    extract e (tagged d zs) = if d = e then zs else [] := by
  induction zs with
  | nil => simp [extract,tagged]
  | cons z zs ih =>
    change extract e ((d,z)::tagged d zs) = _
    rw [extract_cons,ih]
    split <;> rfl

theorem extract_collect (nd : es.Nodup) (xs : Orders) (e : Edge) :
    extract e (collect es xs) = if e ∈ es then xs e else [] := by
  induction es with
  | nil => simp [extract,collect]
  | cons d es ih =>
    have step : collect (d::es) xs = tagged d (xs d) ++ collect es xs := by
      simp only [collect,flatMap_cons]
    obtain ⟨avoid,nd⟩ := nodup_cons.mp nd
    rw [step,extract_append,extract_tagged,ih nd]
    by_cases eq : d = e
    · subst d
      simp [avoid]
    · simp [eq,Ne.symm eq]

theorem read_totals (e : Edge) (fs : List Pot) :
    read e (totals fs) = (fs.map (read e)).sum := by
  induction fs with
  | nil => simp [totals,Rotation.read,col]
  | cons f fs ih =>
    simp only [totals,Rotation.read,col,map_cons,sum_cons] at ih ⊢
    omega

theorem Balanced.subtract {fs : List Pot} {req : Orders} (h : Balanced path xs s S)
    (perm : ∀ e ∈ edges path, (fs.map (read e)).Perm (xs e ++ req e)) :
    Balanced path req (fs.length-s) (fun a => totals fs a-S a) := by
  intro e he
  have n := (perm e he).length_eq
  have q := (perm e he).sum_eq
  rw [length_map,length_append,(h _ he).1] at n
  rw [sum_append,(h _ he).2,← read_totals] at q
  simp only [Rotation.read,col] at q ⊢
  omega

theorem Balanced.append (h : Balanced path xs s S) (fs : List Pot) :
    Balanced path (fun e => xs e ++ fs.map (read e)) (s+fs.length)
      (fun a => S a+totals fs a) := by
  intro e he
  rw [length_append,length_map,(h e he).1,sum_append,(h e he).2,← read_totals]
  simp [Rotation.read,col]
  ring

#print axioms Balanced.subtract
#print axioms Balanced.append

end Cut.MixRepair
