import Cut.RestoreInsert
import Cut.RestoreComplete

/-!
The input order of omitted forests and shortened paths is arbitrary. Each
specified path carries one attachment program per inserted vertex, listed
in insertion order. Its final middle edge retains the old length.
-/

namespace Cut.Restore.Signed
open Finset
open Cut.Hall.Walk (tally total support_tally tally_total)

inductive Order where
  | branches (p : Anchor) (a : Forest (if p.x = 0 then .zero else .regular))
  | shorten (p q : Anchor) (k : ℕ) (a : List (Forest .fresh))

def Order.size : Order → ℕ
  | .branches _ a => a.size
  | .shorten _ _ k a => 12*k + weight a

def Order.valid (I : ℕ) : Order → Prop
  | .branches p _ => mag p.x ≤ I ∧ (4 : ℤ) ∣ p.x
  | .shorten p q k a =>
    mag p.x ≤ I ∧ mag q.x ≤ I ∧ p.high = q.high ∧ p.x ≠ 0 ∧ q.x ≠ 0 ∧ p.x ≠ q.x ∧
    (4 : ℤ) ∣ p.x ∧ (4 : ℤ) ∣ q.x ∧ a.length = 12*k

inductive Restored : Order → List Edge → Prop
  | branches {p a B} (h : Realized a p B) : Restored (.branches p a) B
  | shorten {p q k a B C u v} (h : Chain k p q B u v) (s : Attached a (B.map Edge.dst) C)
      (length : ∀ a Q, mag (u.label a Q - v.label a Q) = mag (p.label a Q - q.label a Q)) :
      Restored (.shorten p q k a) (B ++ C)

inductive Run : List Order → List Edge → Prop
  | nil : Run [] []
  | cons {r rs A B} (h : Restored r A) (s : Run rs B) : Run (r :: rs) (A ++ B)

def nodes (rs : List Order) := (rs.map Order.size).sum

variable {L B : List Edge} {R F : Finset ℤ} {n I : ℕ} {r : Order} {rs : List Order}

theorem Restored.size (h : Restored r B) : B.length = r.size := by
  cases h with
  | branches h => exact h.size
  | shorten h s _ => rw [List.length_append, h.size, s.size]; rfl

theorem Run.size (h : Run rs B) : B.length = nodes rs := by
  induction h with
  | nil => rfl
  | cons h k ih => rw [List.length_append,h.size,ih]; simp [nodes]

private theorem execute_one (g : Good L R F n I) (pos : 0 < I) (hf : F.card ≤ I)
    (valid : r.valid I) (room : L.length + r.size ≤ n) :
    ∃ B R', Restored r B ∧ Good (L ++ B) R' F n I := by
  cases r with
  | branches p a =>
    obtain ⟨B,R',h,g'⟩ := g.branches pos hf valid.1 valid.2 a room
    exact ⟨_, R', .branches h, g'⟩
  | shorten p q k a =>
    obtain ⟨pl,pr,e,nl,nr,ne,dl,dr,count⟩ := valid
    obtain ⟨B,C,u,v,R',h,s,d,g'⟩ := g.insert_decorated pos hf
      (Middle.old pl pr e nl nr ne dl dr) a count room
    exact ⟨_, R', .shorten h s d, g'⟩

private theorem execute_all (g : Good L R F n I) (pos : 0 < I) (hf : F.card ≤ I)
    (valid : ∀ r ∈ rs, r.valid I) (room : L.length + nodes rs ≤ n) :
    ∃ B R', Run rs B ∧ Good (L ++ B) R' F n I := by
  induction rs generalizing L R with
  | nil => exact ⟨_, _, .nil, by simpa using g⟩
  | cons r rs ih =>
    rw [show nodes (r :: rs) = r.size + nodes rs by simp [nodes]] at room
    obtain ⟨A,X,h,g'⟩ := execute_one g pos hf (valid r List.mem_cons_self) (by omega)
    obtain ⟨B,Y,s,g''⟩ := ih g' (fun z hz => valid z (List.mem_cons_of_mem _ hz))
      (by rw [List.length_append,h.size]; omega)
    exact ⟨_, Y, .cons h s, by rwa [← List.append_assoc]⟩

/-- Signed restoration for every prescribed list of valid operations.
The forbidden depths may be any integers whatsoever. -/
theorem restore (pos : 0 < I) (hf : F.card ≤ I) (valid : ∀ r ∈ rs, r.valid I)
    (count : nodes rs = n) :
    ∃ L R, Run rs L ∧ L.length = n ∧ Good L R F n I := by
  obtain ⟨B,R,h,g⟩ := execute_all (Good.start F n I) pos hf valid (by simp [count])
  exact ⟨B, R, h, h.size.trans count, by simpa using g⟩

variable {U : Type*} [Fintype U] {D μ q : ℕ} {Q S b E : ℤ}

/-- From prescribed restoration operations to the complete pair of intervals.
The parent of each named leaf is specified by a side and an offset, in units
of four. The resource bounds pay for column exchanges and the final walk. -/
theorem restoration (P : Finset UnitSlot) (a : ℤ) (hi : U → Bool) (d : U → ℤ)
    (valid : ∀ r ∈ rs, r.valid I) (count : nodes rs = n)
    (hQ : (4 : ℤ) ∣ Q) (pos : 0 < I)
    (upper : 2 * (ceiling n I + S) < Q) (hμ : 64 ≤ μ) (small : μ ≤ D)
    (hm : 4 * (D : ℤ) < ceiling n I + S + 1)
    (wide : 4 * (μ : ℤ) ≤ S) (cap : 2 * S ≤ q * (4 * (μ : ℤ)))
    (start : 0 < b) (spread : 0 ≤ E) (span : 8 * (b + E) < S) (res : b % 3 = 1)
    (bounds : ∀ z ∈ P, b ≤ (ofLex z).1 ∧ (ofLex z).1 ≤ b + E ∧ (ofLex z).1 % 3 = 1)
    (room : (bases I (ceiling n I)).card ≤ P.card)
    (few : 16 * E < (μ : ℤ) / 3) (budget : 32 * E ≤ I)
    (resources : Resources (tally univ hi d) D μ q P)
    (quota : (Fintype.card U : ℤ) + n = Q - 2 * (I : ℤ) + 1) :
    ∃ L, Run rs L ∧ L.length = n ∧ L.Nodup ∧ Complete L a Q I hi d := by
  have total_size : total (Hall.band D) (tally univ hi d) = Fintype.card U := by
    rw [tally_total (support_tally resources.outside), card_univ]
  obtain ⟨F, hf, fill⟩ := restore_and_fill P a hi d hQ pos upper hμ small hm wide cap start
    spread span res bounds room few budget resources (by rwa [total_size])
  obtain ⟨L, R, h, size, g⟩ := restore pos hf valid count
  exact ⟨L, h, size, List.Nodup.of_map _ g.unique, fill L R g size⟩

#print axioms restore
#print axioms restoration

end Cut.Restore.Signed
