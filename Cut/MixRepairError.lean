import Cut.MixRepairSigned

/-!
The anchor and label columns determine the potential totals.
Only the length columns can have errors. Errors add under
concatenation and vanish on an unaltered row.
-/

namespace Cut.MixRepair
open Rotation Rotation.Point List

def anchorEdge : Edge := (q,p)
def leafEdge : Edge := (p,r)
def xEdge : Edge := (r,p)
def yEdge : Edge := (t,p)
def first : Edge := (r,q)
def middle : Edge := (t,r)
def last : Edge := (q,t)

def lengths (path : Bool) : List Edge := if path then [first,middle,last] else [first]

def amount (js : List Port) (e : Edge) := (extract e js).sum
def number (js : List Port) (e : Edge) := (extract e js).length

def totalsFrom (path : Bool) (js : List Port) : Pot
  | p => 0
  | q => amount js anchorEdge
  | r => if path then amount js xEdge else -amount js leafEdge
  | t => amount js yEdge

def err (path : Bool) (js : List Port) (e : Edge) :=
  amount js e - read e (totalsFrom path js)

def EqualCounts (path : Bool) (js : List Port) :=
  ∃ n : ℕ, ∀ e ∈ edges path, number js e = n

def Signed (M : ℤ) (e : Edge) (w : ℤ) : Port := (e,w-signedCenter M e)

def Good (path : Bool) (M : ℤ) (z : Port) :=
  z.1 ∈ edges path ∧ 100*|z.2| ≤ 49*M ∧
  (path = true → z.1 = anchorEdge → 100*|z.2| ≤ 4*M) ∧
  (z.1 ∈ lengths path →
    signedCenter M z.1 + z.2 ≠ 0 ∧ (path = true → signedCenter M z.1 + z.2 ≠ gap M))

variable {path : Bool} {M : ℤ} {e : Edge} {js us vs : List Port}

theorem mem_length : e ∈ lengths path → e ∈ edges path := by
  cases path <;> simp [lengths,edges,three,six,first,middle,last] <;> tauto

theorem length_decode (he : e ∈ lengths path) (M x : ℤ) :
    decode path M e x = .length |signedCenter M e+x| := by
  have h : e = first ∨ e = middle ∨ e = last := by
    cases path <;> simp [lengths] at he <;> tauto
  rcases h with rfl|rfl|rfl <;> rfl

theorem actual_signed (he : e ∈ lengths path) (M x : ℤ) :
    actual path M (Signed M e x) = .length |x| := by
  rw [actual,Signed]
  simp only [length_decode he,add_sub_cancel]

theorem number_append (us vs : List Port) (e : Edge) :
    number (us ++ vs) e = number us e + number vs e := by
  rw [number,extract_append,length_append]
  rfl

theorem amount_append (us vs : List Port) (e : Edge) :
    amount (us ++ vs) e = amount us e + amount vs e := by
  rw [amount,extract_append,sum_append]
  rfl

theorem EqualCounts.append (a : EqualCounts path us) (b : EqualCounts path vs) :
    EqualCounts path (us ++ vs) := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  exact ⟨i+j,fun e he => by rw [number_append,x e he,y e he]⟩

theorem totals_append (path : Bool) (us vs : List Port) (a : Point) :
    totalsFrom path (us ++ vs) a = totalsFrom path us a+totalsFrom path vs a := by
  cases a <;> cases path <;> simp [totalsFrom,amount_append]
  omega

theorem err_append (path : Bool) (us vs : List Port) (e : Edge) :
    err path (us ++ vs) e = err path us e + err path vs e := by
  simp only [err,amount_append,Rotation.read,col,totals_append]
  omega

theorem err_perm (h : us.Perm vs) (path : Bool) (e : Edge) :
    err path us e = err path vs e := by
  have eq : amount us = amount vs := funext (fun d => (extract_perm h d).sum_eq)
  have same : totalsFrom path us = totalsFrom path vs := by
    funext a
    cases a <;> simp only [totalsFrom,eq]
  rw [err,err,eq,same]

theorem read_row (path : Bool) (f : Pot) {e : Edge} (he : e ∈ edges path) :
    amount (ports path f) e = read e f ∧ number (ports path f) e = 1 := by
  have p := extract_contents [f] he
  rw [contents,flatMap_cons,flatMap_nil,append_nil,map_singleton] at p
  exact ⟨by simpa [amount] using p.sum_eq,p.length_eq⟩

theorem row_counts (path : Bool) (f : Pot) : EqualCounts path (ports path f) :=
  ⟨1,fun _ he => (read_row path f he).2⟩

theorem err_row (path : Bool) (f : Pot) {e : Edge} (he : e ∈ lengths path) :
    err path (ports path f) e = 0 := by
  rw [err,(read_row _ _ (mem_length he)).1]
  cases path
  · have one := (read_row false f (e := anchorEdge) (by decide)).1
    have two := (read_row false f (e := leafEdge) (by decide)).1
    simp [lengths] at he
    subst e
    simp only [Rotation.read,col,first,totalsFrom,Bool.false_eq_true,if_false,one,two]
    simp only [anchorEdge,leafEdge]
    omega
  · have one := (read_row true f (e := anchorEdge) (by decide)).1
    have two := (read_row true f (e := xEdge) (by decide)).1
    have three := (read_row true f (e := yEdge) (by decide)).1
    simp [lengths] at he
    rcases he with rfl|rfl|rfl <;>
      simp only [Rotation.read,col,first,middle,last,totalsFrom,if_true,one,two,three] <;>
      simp [anchorEdge,xEdge,yEdge]

theorem consistent_of_zero (eq : EqualCounts path js) (zero : ∀ e ∈ lengths path, err path js e = 0) :
    Consistent path js := by
  obtain ⟨n,len⟩ := eq
  refine ⟨n,totalsFrom path js,fun e he => ⟨len _ he,?_⟩⟩
  by_cases h : e ∈ lengths path
  · exact sub_eq_zero.mp (zero e h)
  change amount js e = _
  cases path <;> simp [edges,lengths,three,six,first,middle,last] at he h
  · rcases he with rfl|rfl|rfl <;> simp_all [Rotation.read,col,totalsFrom,anchorEdge,leafEdge]
  · rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp_all [Rotation.read,col,totalsFrom,anchorEdge,xEdge,yEdge]

#print axioms consistent_of_zero

end Cut.MixRepair
