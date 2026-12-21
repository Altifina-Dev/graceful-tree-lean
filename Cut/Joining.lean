import Cut.JoinMeetings

/-!
Joining the two openings at the level of their marked paths.
The input lengths in this file are actual numbers of edges with no
credits added. The marks belonging to one opening are numbered locally.
-/

namespace Cut.Join

open List Exchange Packets Transfers

def credit (A B : ℕ) (inner : Bool) := if inner then 2 * B + 1 else 2 * A

def Incidence.add (A B : ℕ) (x : Incidence) :=
  {x with value := x.value + credit A B x.inner}

def Link.add (A B : ℕ) (c : Link) : Link :=
  ⟨c.left.add A B, c.right.add A B, c.target⟩

def Aux.add (amount : ℕ) (x : Aux) := {x with value := x.value + 2 * amount}

/-- Path inventories of two openings. The parity comparison records the
colors of the attachments. Incidence paths are crossing paths. Outer
auxiliary paths have even length. Every odd inner auxiliary path requires
an exception. -/
structure Raw (k K D N h n₁ n₂ : ℕ) (cs : List Link) (xs ys : List Aux) : Prop where
  outer : (available cs xs false).Perm (range (2*k-1))
  inner : (available cs ys true).Perm (range (2*k-1))
  evenOuter : ∀ x ∈ xs, x.value % 2 = 0
  exceptions : 2 * (ys.filter (fun y => !y.even)).length < k
  long : ∀ c ∈ cs, K*h ≤ c.target
  parity : ∀ c ∈ cs, c.target % 2 =
    (c.base + c.left.inner.toNat + c.right.inner.toNat) % 2
  incidences : ∀ c ∈ cs, c.left.value ≤ D*h ∧ c.right.value ≤ D*h
  paths : ∀ x ∈ xs ++ ys, 0 < x.value ∧ x.value ≤ D*h
  total : (cs.map Link.target).sum = (cs.map Link.base).sum + mass xs + mass ys +
    (N + 1 - n₁ - n₂) + (2*k-1)

variable {C D F V L K N h k s n₁ n₂ v R A B : ℕ}
    {cs : List Link} {xs ys : List Aux}

theorem credit_total (cs : List Link) (A B : ℕ) :
    ((cs.map (Link.add A B)).map Link.base).sum = (cs.map Link.base).sum +
      (cs.flatMap (Link.marks false)).length * (2 * A) +
      (cs.flatMap (Link.marks true)).length * (2 * B + 1) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [map_cons,map_cons,sum_cons,ih,map_cons,sum_cons,flatMap_cons,flatMap_cons,
      length_append,length_append,Nat.add_mul,Nat.add_mul]
    have hc : (c.add A B).base = c.base + (c.marks false).length * (2*A) +
        (c.marks true).length * (2*B+1) := by
      cases hl : c.left.inner <;> cases hr : c.right.inner <;>
        simp [Link.add,Incidence.add,Link.base,Link.marks,Incidence.marks,credit,hl,hr] <;> omega
    rw [hc]
    omega

theorem credit_aux (xs : List Aux) (amount : ℕ) :
    mass (xs.map (Aux.add amount)) = mass xs + (2 * xs.length) * amount := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    unfold mass at *
    rw [map_cons,map_cons,sum_cons,ih,map_cons,sum_cons,length_cons,
      Nat.mul_succ,Nat.add_mul]
    simp only [Aux.add]
    omega

theorem credit_preserves_marks (cs : List Link) (xs : List Aux) (side : Bool)
    (A B t : ℕ) :
    available (cs.map (Link.add A B)) (xs.map (Aux.add t)) side = available cs xs side := by
  rw [available,flatMap_map,flatMap_map]
  rfl

theorem credit_preserves_odd (xs : List Aux) (t : ℕ) :
    ((xs.map (Aux.add t)).filter (fun x => !x.even)).length =
      (xs.filter (fun x => !x.even)).length := by
  have he (x : Aux) : (x.add t).even = x.even := by
    simp [Aux.add,Aux.even,Nat.add_mul_mod_self_left]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [map_cons,filter_cons,filter_cons (x := x),he]
    split <;> simp only [length_cons, ih]

theorem Raw.credited (raw : Raw k K D N h n₁ n₂ cs xs ys)
    (alloc : Allocation F V L C D N h k s n₁ n₂ v R A B) :
    Inventory k K D h (cs.map (Link.add (4 * R + A) B))
      (xs.map (Aux.add (2 * (4 * R + A)))) (ys.map (Aux.add (2 * B + 1))) := by
  let P := 4 * R + A
  have hx : 2 * P ≤ D * h + 2 := alloc.outerCredit
  have hy := alloc.innerCredit
  have cost (side : Bool) : credit (4*R+A) B side ≤ D*h + 2 := by
    cases side
    · exact hx
    · exact hy
  constructor
  · rw [credit_preserves_marks]
    exact raw.outer
  · rw [credit_preserves_marks]
    exact raw.inner
  · intro x hw
    obtain ⟨x,hm,rfl⟩ := mem_map.mp hw
    have := raw.evenOuter _ hm
    simp only [Aux.add]
    omega
  · rw [credit_preserves_odd]
    exact raw.exceptions
  · intro x hw
    obtain ⟨x,hm,rfl⟩ := mem_map.mp hw
    exact raw.long x hm
  · intro c hm
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hm
    have := raw.parity _ hc
    cases hl : c.left.inner <;> cases hr : c.right.inner <;>
      simp [Link.add,Incidence.add,Link.base,credit,hl,hr,Bool.toNat] at this ⊢ <;> omega
  · intro c hm
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hm
    have := raw.incidences _ hc
    have := cost c.left.inner
    have := cost c.right.inner
    simp only [Link.add,Incidence.add,Link.base]
    omega
  · intro x hw
    rcases mem_append.mp hw with hx' | hy'
    · obtain ⟨x,hm,rfl⟩ := mem_map.mp hx'
      have := raw.paths x (mem_append_left _ hm)
      change 0 < x.value + 2 * (2 * P) ∧ x.value + 2 * (2 * P) ≤ _
      omega
    · obtain ⟨x,hm,rfl⟩ := mem_map.mp hy'
      have := raw.paths x (mem_append_right _ hm)
      simp only [Aux.add]
      omega
  · have ho := raw.outer.length_eq
    have hi := raw.inner.length_eq
    rw [available,length_append,aux_count,length_range] at ho hi
    have size := alloc.size
    rw [← alloc.width] at ho hi
    have he : N + 1 - n₁ - n₂ + (2*k-1) =
        3*v * (2*(4*R+A)) + 3*v * (2*B+1) := by
      rw [← alloc.width,Nat.mul_add (3*v) (2*B),Nat.mul_one,Nat.mul_comm (3*v),
        Nat.mul_comm (3*v) (2*B)]
      omega
    rw [credit_total,credit_aux,credit_aux,map_map]
    change (cs.map Link.target).sum = _
    rw [raw.total, Nat.add_assoc _ (N+1-n₁-n₂),he,
      ← congrArg (· * (2*(4*R+A))) ho, ← congrArg (· * (2*B+1)) hi,Nat.add_mul,Nat.add_mul]
    omega

#print axioms Raw.credited

/-- In the resulting record, each original mark occurs in a unique
meeting. Every meeting is implemented by two extension paths and the
joining edge, as specified by Joined.pairing. -/
structure Complete (k K D N h n₁ n₂ P B H M : ℕ) (old₁ old₂ : List ℕ)
    (cs : List Link) (xs ys : List Aux) (ss : List Start) (qs : List Packet)
    (j d mate len : ℕ → ℕ) (ps ws : List Path) : Prop where
  packets : Prepared K D h (cs.map (Link.add P B))
    (xs.map (Aux.add (2 * P))) (ys.map (Aux.add (2 * B + 1))) ss qs
  plan : Plan (needAt ss) (valueAt qs) cs.length qs.length H M j d
  outer : ((allMeetings ss qs j).map Prod.fst).Perm (range (2*k-1))
  inner : ((allMeetings ss qs j).map Prod.snd).Perm (range (2*k-1))
  paired : ∀ e ∈ allMeetings ss qs j, mate e.1 = e.2
  joined : Joined (2*k-1) k N n₁ n₂ P B old₁ old₂ mate ps ws len
  lengths : ∀ i, i < cs.length →
    let c := item ss i
    let om := outerMarks ss qs j i
    c.base + packetValue (rowsAt qs j i) + (om.map len).sum =
      c.link.target + om.length * (2 * P)

/-- Joining on lists of marked paths. All output lengths are in single
edges. The theorem leaves the identification of those lists with
vertices and edges of a specified subdivision to the caller. -/
def Joining : Prop :=
  ∃ F V L : ℕ, 0 < F ∧
    ∀ {C D K N h k n₁ n₂ : ℕ} {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux},
      Fit C D K N h k cs.length n₁ n₂ → threshold F C D ≤ K →
      3 * V ≤ k → 128 * C * (L + 8) ≤ h →
      old₁.Perm (range (n₁ - k)) → old₂.Perm (range (n₂ - k)) →
      Raw k K D N h n₁ n₂ cs xs ys →
      ∃ v R A B ss qs j d mate len ps ws,
        Allocation F V L C D N h k cs.length n₁ n₂ v R A B ∧
        Complete k K D N h n₁ n₂ (4 * R + A) B (weight D * h) (reserve C D)
          old₁ old₂ cs xs ys ss qs j d mate len ps ws

theorem joining_of_intervals (intervals : IntervalPrinciple) : Joining := by
  obtain ⟨F,V,L,hf,run⟩ := packet_assembly intervals
  refine ⟨F,V,L,hf,?_⟩
  intro C D K N h k n₁ n₂ old₁ old₂ cs xs ys fit hK hk hh ho hi raw
  obtain ⟨v,R,A,B,alloc,place⟩ := run fit hK hk hh ho hi
  have inv := raw.credited alloc
  obtain ⟨ss,qs,j,d,prep,plan,meet⟩ := place _ _ _ (length_map _) inv
  have plan' : Plan (needAt ss) (valueAt qs) (cs.map (Link.add (4*R+A) B)).length
      qs.length (weight D*h) (reserve C D) j d := by rw [length_map]; exact plan
  obtain ⟨mate,hp,paired⟩ := mate_exists inv prep plan'
  rw [← alloc.width] at hp
  obtain ⟨ps,ws,len,adj,joined⟩ := meet mate hp
  rw [alloc.width] at joined adj
  refine ⟨v,R,A,B,ss,qs,j,d,mate,len,ps,ws,alloc,prep,plan,?_,?_,paired,joined,?_⟩
  · exact (all_projections prep plan' false).trans inv.outer
  · exact (all_projections prep plan' true).trans inv.inner
  · intro i h
    rw [← length_map (Link.add (4*R+A) B) (as := cs)] at h adj
    exact exact_connection inv prep plan' adj h

#print axioms joining_of_intervals

end Cut.Join
