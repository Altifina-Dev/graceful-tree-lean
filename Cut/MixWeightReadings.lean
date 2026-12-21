import Cut.MixWeightParameters

/-! Recover numerical indices from a proposal with a given pattern
of pending windows. The two retained ends of a pending path use
one coordinate with fixed shifts. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)

def index (σ : W → Bool) (x : V) : Index V W path :=
  match U.owner x with
  | none => .inl x
  | some (w,i) => .inr ⟨w,if σ w then none else some i⟩

def bias (H : ℤ) (σ : W → Bool) (x : V) :=
  match U.owner x with
  | none => 0
  | some (w,i) => if σ w then Reserve.endAt H 0 i else 0

def mode (z : Proposal V W path) := fun w => (z.windows w).isRight

theorem index_active {z : Proposal V W path} {σ : W → Bool} (m : mode z = σ) (x : V) :
    Index.active z (U.index σ x) := by
  subst σ
  cases h : U.owner x with
  | none => simp [index,h,Index.active]
  | some t =>
    obtain ⟨w,i⟩ := t
    cases e : z.windows w <;> simp [index,h,mode,e,Index.active]

theorem value_read (H : ℤ) {z : Proposal V W path} {σ : W → Bool} (m : mode z = σ) (x : V) :
    U.value H z x = z.read (U.index σ x) + U.bias H σ x := by
  subst σ
  cases h : U.owner x with
  | none => simp [index,bias,h,value,Proposal.read]
  | some t =>
    obtain ⟨w,i⟩ := t
    cases e : z.windows w <;>
      simp [index,bias,h,mode,e,value,Proposal.read,Outcome.atPos,Request.read,Reserve.endAt]
    split <;> simp

theorem equal_index {x y : V} (n : x ≠ y) {σ : W → Bool} (eq : U.index σ x = U.index σ y) :
    ∃ w i j, U.slot w i = x ∧ U.slot w j = y ∧ σ w = true := by
  by_cases a : U.Inside x
  · obtain ⟨w,i,rfl⟩ := a
    by_cases b : U.Inside y
    · obtain ⟨u,j,rfl⟩ := b
      simp only [index,U.owner_slot,Sum.inr.injEq] at eq
      have e : w = u := congrArg Sigma.fst eq
      subst u
      cases h : σ w
      · simp [h] at eq
        exact (n (congrArg (U.slot w) eq)).elim
      exact ⟨w,i,j,rfl,rfl,h⟩
    simp [index,U.owner_slot,U.owner_out b] at eq
  by_cases b : U.Inside y
  · obtain ⟨u,j,rfl⟩ := b
    simp [index,U.owner_slot,U.owner_out a] at eq
  simp [index,U.owner_out a,U.owner_out b,n] at eq

def resolve : Index V W path → V
  | .inl x => x
  | .inr ⟨w,none⟩ => U.slot w (Reserve.first path)
  | .inr ⟨w,some i⟩ => U.slot w i

def repr (σ : W → Bool) (x : V) := U.resolve (U.index σ x)

def Held (σ : W → Bool) (x : V) := ∃ w i, U.slot w i = x ∧ σ w = true

def Live (σ : W → Bool) (x : V) :=
  ∀ w i, U.slot w i = x → σ w = true → retained i

theorem held_slot (σ : W → Bool) (w : W) (i : Pos path) :
    U.Held σ (U.slot w i) ↔ σ w = true := by
  constructor
  · rintro ⟨u,j,h,g⟩
    rwa [← (U.inj h).1]
  exact fun h => ⟨w,i,rfl,h⟩

theorem live_slot (σ : W → Bool) (w : W) (i : Pos path) :
    U.Live σ (U.slot w i) ↔ (σ w = true → retained i) := by
  constructor
  · exact fun h => h w i rfl
  intro h u j g a
  obtain ⟨rfl,rfl⟩ := U.inj g
  exact h a

theorem not_held_live {σ : W → Bool} {x : V} (h : ¬ U.Held σ x) : U.Live σ x :=
  fun w i g a => (h ⟨w,i,g,a⟩).elim

#print axioms value_read
#print axioms equal_index
end Windows

end Cut.MixWeight
