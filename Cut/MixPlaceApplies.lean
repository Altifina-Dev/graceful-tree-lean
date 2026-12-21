import Cut.MixPlaceFinish
import Cut.MixPlaceModel
import Cut.MixWeightCensus

/-!
Interface common to the three openings. The graph supplies
whole components, windows and exchanges. The number of windows
and the contact threshold may be chosen after fixing the other
constants.
-/

namespace Cut.MixPlace
open G57 MixSupply MixClose MixOpen MixWeight MixInput Finset
open scoped Classical
noncomputable section

universe v

def Layouts {T : Tree} (F : Board T) (mobile : Finset T.V) (f : T.V → T.V)
    (path : Bool) (L h bias K l n : ℕ) :=
  ∀ w ≤ l, ∃ (Q : Core ↥mobile (Option T.V) T.V (Fin w) path) (R : Finset ↥mobile),
    Q.Sizes R ((5*h:ℤ)*stride L) bias (2*K) l ∧ Linked F f Q n

def Rosters {T : Tree} (F : Board T) (mobile : Finset T.V) (path : Bool) (M L n : ℕ) :=
  ∀ w : ℕ, ∀ P : Plan ↥mobile (Option T.V) T.V (Fin w) path, Model F mobile P M →
    ∃ r : Roster P T.V T.size L, r.tiny n

def Bounds (N M S G L b u d Δ n g a e q c z : ℕ) :=
  ∀ ψ δ ε : ℝ, 0 < ε → ε ≤ δ → 0 < ψ → 1 ≤ ε*c → 1 ≤ late Δ ψ δ*z →
    RosterLimits N M S G L b u d Δ n g a e q ψ δ ε

def Applies (p bias d c Δ z L q t K m : ℕ) :=
  ∀ {M : ℕ}, m ≤ M →
    ∀ {path : Bool} {T : Tree.{v}} {F : Board T} {A : ℕ → Finset T.V} {y : ℕ → T.V → ℤ}
      {S X G b u l a e : ℕ} {mobile H V Y : Finset T.V} {f : T.V → T.V},
    T.size ≤ p*l → t*H.card ≤ T.size →
    T.size = M+S+1 → F.Sound X S M → (path = true → Central T F.P F.p M) →
    MixOpen.Sparse T F.P F.p M G b → Menu T F.P F.p M S L A y →
    Regular F H mobile f path K → Later F path X S Δ d A mobile Y V →
    Loss T F.P mobile a e →
    Bounds T.size M S G L b u d Δ F.P.card Y.card a e q c z →
    Layouts F mobile f path L H.card bias K l (T.size/m) →
    Rosters F mobile path M L (T.size/m) → Graceful T.G

end
end Cut.MixPlace
