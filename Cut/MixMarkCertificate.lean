import Cut.MixMarkWatch
import Cut.MixCloseFinish

/-!
A single monitored choice gives the stock and all lists needed
for the last insertions, including every possible anchor and
both parities for every possible neighbor set.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset MixClose
open scoped Classical
noncomputable section

def Success {A J : Type*} (js : Finset J) (u : J → Finset A) (f : J → A → Finset Asset)
    (marked : Finset Asset) (α ε : ℝ) :=
  ∀ j ∈ js, α*(u j).card ≤ ((MixClose.wins (u j) (f j) marked).card:ℝ) + ε

variable {path : Bool} {M S d Δ L r : ℕ} {K : ℤ} (p : Library path M K r)
    (c : Rates (MixMark.width r)) {ε : ℝ} {x : p.State c}

theorem pass {V J : Type*} {js : Finset J} {u : J → Finset V}
    {f : J → V → Finset Asset} {h : ℕ}
    (valid : ∀ j ∈ js, ValidList path M h (u j) (f j))
    (ok : Tracks (Pick.menus (p.menu c)) (p.request c js u f) ε x) :
    Success js u f (p.pool.store.marked c x) (c.ψ^h) ε :=
  p.request_pass c ok (fun j m i hi => ((valid j m).2 i hi).1)
    (fun j m i hi => ((valid j m).2 i hi).2.1)
    (fun j m i hi => ((valid j m).2 i hi).2.2)

theorem reserve_ready (thin : Limited c)
    (ok : Tracks (Pick.menus (p.menu c)) (p.audit c) ε x)
    (large : 1 ≤ fraction r c.θ*M) (err : ε ≤ fraction r c.θ*M)
    {b : ℕ} (edit : (b:ℝ) ≤ fraction r c.θ*M) :
    MixClose.Reserve path M b (p.pool.store.marked c x) := by
  obtain ⟨owner,pool,active,extras,n,st,room⟩ :=
    p.guaranteed c thin ok (by simpa using large) (by simpa using err) (b := b) (by simpa using edit)
  have hk := p.scale.size
  have hm := p.scale.small
  refine ⟨(p.marked_safe c x).legal,K,25*r,owner,pool,active,extras,n,hk,by omega,?_,st,room⟩
  have cmp := Int.ofNat_le.mpr p.scale.enough
  rw [Int.toNat_natCast,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ K)] at cmp
  push_cast
  linarith

structure Certified {V : Type*} (A : ℕ → Finset V) (z : ℕ → V → ℤ)
    (S d Δ : ℕ) (ε : ℝ) (x : p.State c) : Prop where
  stock : ∀ b : ℕ, (b:ℝ) ≤ fraction r c.θ*M →
    MixClose.Reserve path M b (p.pool.store.marked c x)
  counts : Tracks (Pick.menus (p.menu c)) (p.readCounts c p.monitors) ε x
  offers : Success (offerCases S) A (offerAsk z) (p.pool.store.marked c x) c.ψ ε
  long : Success (longCases path M) (longList path M) (longAsk path M)
    (p.pool.store.marked c x) (c.ψ^4) ε
  middle : Success (middleCases M d) (middleList M) middleAsk
    (p.pool.store.marked c x) (c.ψ^middleLoad d) ε
  first : Success (middleCases M Δ) (middleList M) middleAsk
    (p.pool.store.marked c x) (c.ψ^middleLoad Δ) ε

theorem certificate {T : MixSupply.Tree} {B : Board T} {A : ℕ → Finset T.V}
    {z : ℕ → T.V → ℤ} (a : MixOpen.Menu T B.P B.p M S L A z) (zero : 0 ∈ B.labels)
    (thin : Limited c) (ok : Tracks (Pick.menus (p.menu c)) (p.watch c A z S d Δ) ε x)
    (large : 1 ≤ fraction r c.θ*M) (err : ε ≤ fraction r c.θ*M) :
    p.Certified c A z S d Δ ε x := by
  have big : 1 ≤ M := by have := p.scale.size; have := p.scale.small; omega
  simp only [watch,Tracks.union] at ok
  obtain ⟨⟨⟨⟨⟨stock,counts⟩,offers⟩,long⟩,mid⟩,fam⟩ := ok
  refine ⟨fun _ h => p.reserve_ready c thin stock large err h,counts,?_,
    p.pass c (fun _ m => long_valid m) long,p.pass c (fun _ m => middle_valid path big m) mid,
    p.pass c (fun _ m => middle_valid path big m) fam⟩
  simpa only [pow_one] using p.pass c (fun _ m => offer_valid path a zero m) offers

#print axioms certificate

end
end Cut.MixMark.Library
