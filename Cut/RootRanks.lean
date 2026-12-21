import Cut.RootPrefix

/-!
The next three issued heads go to the end of the queue.
Their indices at least double. The bound on a head's loss
can therefore be propagated by a linear function of its rank.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*}

def Levels (F k : ℕ) : ℕ → Queue V → Prop
  | _, [] => True
  | i, z::ps => 9994*F ≤ z.2 + 12*(k*i) ∧ Levels F k (i+1) ps

variable {F k i h : ℕ} {w : Block V} {ps qs : Queue V}

theorem Levels.append (a : Levels F k i ps) (b : Levels F k (i+ps.length) qs) :
    Levels F k i (ps ++ qs) := by
  induction ps generalizing i with
  | nil => exact b
  | cons z ps ih =>
    rw [length_cons,← Nat.add_assoc,Nat.add_right_comm] at b
    exact ⟨a.1,ih a.2 b⟩

theorem levels_grow (qs : Queue V) (b : ∀ z ∈ qs, 9994*F ≤ z.2 + 12*(k*i)) :
    Levels F k i qs := by
  induction qs generalizing i with
  | nil => exact trivial
  | cons z qs ih =>
    obtain ⟨a,b⟩ := forall_mem_cons.mp b
    refine ⟨a,ih ?_⟩
    intro w hw
    have := b w hw
    rw [Nat.mul_succ]
    omega

theorem Levels.push (a : Levels F k i ((w,h)::ps)) (len : ps.length = 2*i)
    (b : ∀ z ∈ qs, h ≤ z.2 + 12*(k*(i+1))) :
    Levels F k (i+1) (ps ++ qs) := by
  rw [Levels] at a
  refine a.2.append (levels_grow qs ?_)
  intro z hz

  have low : 9994*F ≤ h + 12*(k*i) := a.1
  have := b z hz
  have he := Nat.mul_le_mul_left k (show i + (i+1) ≤ i+1+ps.length by omega)
  rw [Nat.mul_add] at he
  omega

namespace Scaffold

variable {S : Scaffold V} {s : ℕ} {done later : List (Block V)}

structure Order (S : Scaffold V) (done : List (Block V)) (ps : Queue V)
    (later : List (Block V)) : Prop where
  contents : (done ++ (ps.map Prod.fst ++ later)).Perm S.blocks
  many : ps.length = 2*done.length + 1
  group : 3 ∣ later.length

theorem Order.front (o : S.Order done ((w,h)::ps) later) : w ∈ S.blocks :=
  o.contents.subset (mem_append_right _ (mem_append_left _ mem_cons_self))

theorem Order.limit (o : S.Order done ((w,h)::ps) later) :
    done.length + 1 ≤ S.blocks.length := by
  have := o.contents.length_eq
  simp only [length_append,length_map,length_cons] at this
  omega

theorem Order.above (o : S.Order done ((w,h)::ps) later)
    (l : Levels (factor*s) (factor*S.rate s) done.length ((w,h)::ps)) :
    9950*(factor*s) ≤ h := by
  have a : 9994*(factor*s) ≤ h + 12*((factor*S.rate s)*done.length) := l.1
  rw [Nat.mul_assoc factor] at a
  have := Nat.mul_le_mul_left factor (S.scale s _ (Nat.le_of_succ_le o.limit))
  omega

theorem Order.next {u v t : Block V} (o : S.Order done ((w,h)::ps) (u::v::t::later))
    (e : qs.map Prod.fst = [u,v,t]) :
    S.Order (w::done) (ps ++ qs) later := by
  classical
  constructor

  · apply Perm.trans _ o.contents
    rw [map_append,e,map_cons,perm_iff_count]
    intro i
    simp only [count_cons,count_append,count_nil]
    omega
  · have := o.many
    have q := congrArg List.length e
    simp only [length_map,length_append,length_cons,length_nil] at this q ⊢
    omega
  · have := o.group
    simp only [length_cons] at this
    omega

theorem Plan.ok {R : Rooting V} {a : V → Forest V} [Fintype V] (b : S.Plan R a s)
    (hw : w ∈ S.blocks) : ∀ x ∈ w.lows, (a x).under R.parent x ∧ (a x).shallow 41 := by
  intro x hx
  apply b.attach.grow
  apply mem_append_right
  refine mem_flatMap.mpr ⟨w,hw,?_⟩
  apply mem_append_right
  simp [Block.lows] at hx
  simp [Block.back]
  tauto

end Scaffold

#print axioms Levels.push

end Cut.Root
