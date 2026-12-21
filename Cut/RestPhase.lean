import Cut.RestAmple
import Cut.ReserveEndsFinish

/-!
Choose all two-edge extensions simultaneously. A single change of
lists suffices. Before it, none of the positions or payments that
may be reserved have entered the working prefixes.
-/

namespace Cut.Opening.Prepare.Rest
open List Exchange Schedule

def Phase (G A : Goal) (F z P t : ℕ) (xs : List ℕ) : Prop :=
  (t ≤ P ∧ A = G) ∨ (P < t ∧ ∃ f g, Reserved G F z xs f g ∧ A = trim G xs f g)

variable {G A : Goal} {F z P t u n B D N L : ℕ} {xs : List ℕ} {W : ℕ → ℤ}

theorem Phase.simple (ph : Phase G A F z P t xs) (h : G.simple) : A.simple := by
  rcases ph with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · exact h
  · exact trim_simple h

theorem Phase.sorted (ph : Phase G A F z P t xs) (h : Sorted G) : Sorted A := by
  rcases ph with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · exact h
  · exact trim_sorted h

theorem empty (G : Goal) (F z P t : ℕ) : Phase G G F z P t [] := by
  by_cases test : t ≤ P
  · exact .inl ⟨test,rfl⟩
  refine .inr ⟨by omega,id,id,?_,?_⟩
  · constructor <;> simp
  · simp [trim,unused]

theorem Phase.remaining (ph : Phase G A F z P u xs) (h : G.simple) (sub : G.marks ⊆ G.x)
    (low : t+z ≤ F) : Remaining G A t xs.length := by
  rcases ph with ⟨_,rfl⟩ | ⟨_,f,g,r,rfl⟩
  · exact unchanged _ _ _
  have rem := r.perms h sub
  refine ⟨⟨_,rem.x,by simp,?_⟩,⟨_,rem.y,by simp,?_⟩,⟨_,rem.sums,?_⟩⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have := r.markBand x hx
    omega
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have := r.yBand x hx
    omega
  · simp only [length_append,length_map]
    omega

structure Plan (U V p k B D N d l F z g n P : ℕ) (Δ : ℤ) (m : ℕ)
    (px py pm : List ℕ) (es : List Edge) : Prop where
  prof : Schedule.Profile U V p k B D N d l F z g n Δ m px py pm es
  fund : Funding (measured px py es) (first d l).t F z B n P
  ample : 4 ≤ B+1

variable {U V p k d l g m : ℕ} {Δ : ℤ} {px py pm : List ℕ} {es : List Edge}
    {s : Boundary} {new live : List ℕ}

namespace Plan

local notation "W0" => measured px py es
local notation "goal₀" => free U V p k px py pm es
local notation "last₀" => stop U px F (height W0 F) n z
local notation "L0" => Cutoff.t (first d l)
local notation "bd" => boundary U px W0 n (first d l) last₀

variable (pl : Plan U V p k B D N d l F z g n P Δ m px py pm es)
include pl

theorem clear (lo : L0 ≤ t) (endroom : t + 2*height W0 t ≤ F) :
    t+z ≤ F := by
  have hn := pl.prof.size.large
  have high := pl.prof.width F (by omega) le_rfl
  have cmp := (pl.prof.slow.compare lo (show t ≤ F by omega) le_rfl).1
  have large : 10 ≤ speed n := by
    have pos : 0 < n := by omega
    unfold speed
    have q := Nat.le_mul_of_pos_right (100*n*n) pos
    have r := Nat.le_mul_of_pos_right (100*n) pos
    omega
  have close := Nat.mul_le_mul_right (height W0 F-(height W0 t+1)) large
  rw [Nat.mul_sub,Nat.mul_sub] at close
  have tiny := (precision hn
    (show 100*n*n ≤ height W0 F by
      linarith only [high.2.1,Nat.zero_le N,Nat.zero_le (n*n)])).2.2
  have up := pl.prof.finish.1
  have big := pl.fund.big
  omega

theorem basics (lo : L0 ≤ t) (hi : t ≤ F) :
    (bd t).t = t ∧ (bd t).b ≤ t ∧ 2*(bd t).w ≤ t ∧
    2*(bd t).l ≤ t ∧ (bd t).e ≤ (bd t).w ∧ (bd t).l+(bd t).e ≤ t := by
  obtain ⟨ft,fs,fr⟩ := pl.prof.data.info lo hi
  have deep := (pl.prof.localTest t lo hi).deep
  have small := (precision pl.prof.size.large (pl.prof.data.range.many t lo hi)).2.2
  have a := fs.lower
  have b := fs.upper
  have c := fs.wide
  have e := fs.small
  omega

end Plan
end Cut.Opening.Prepare.Rest
