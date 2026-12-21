import Cut.WidthPlan
import Cut.JoinStemSelection
import Cut.RestFunding

/-!
Select all fixed parameters before the scale h and the tree are given.
The coefficient of the length budget is independent of the lower
threshold K for long skeleton chains.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}

variable {D T : ℕ}

open Opening.Prepare.Schedule

theorem funding (c : Conditions J B h W Q n R)
    (big : 10000000000000000*(B*B)*(n*n) ≤ h) (hb : 100000000*h ≤ b) :
    Rest.Funding (square d false) (h*h) (I.finalRank false) (I.k-I.components false)
      b n (upper h B m) := by
  obtain ⟨depth,many,early,_⟩ := outer_end d c big
  exact ⟨depth,many,early,fun _ _ => outer_reserved d c big hb,
    fun _ e => (outer_terminal d c big hb e).1⟩

structure Fixed (D R K B h W Q J E g n : ℕ) : Prop where
  size : Schedule.Size n D
  gap : 1000000*n*n ≤ g
  big : 10000000000000000*(B*B)*(n*n) ≤ h
  conditions : Conditions J B h W Q n R
  grid : ∀ {m : ℕ} (p : SkeletonShape m), p.Rooted → 3 ≤ m → Parameters p K J B E h g W Q

theorem choose (hD : 4 ≤ D) (hK : 1 ≤ K) (R : ℕ) :
    ∃ B H W Q J E g n, 0 < B ∧ ∀ h, H ≤ h → Fixed D R K B h W Q J E g n := by
  obtain ⟨n,hn,hs⟩ : ∃ n, 1000000000 ≤ n ∧ 100000000*(D*D) ≤ n :=
    ⟨_,Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  obtain ⟨g,hg,gap⟩ : ∃ g, 0 < g ∧ 1000000*n*n ≤ g :=
    ⟨1+1000000*n*n,by omega,Nat.le_add_left _ _⟩
  obtain ⟨J,hJ,hj⟩ : ∃ J, 200 ≤ J ∧ 120*n ≤ J :=
    ⟨_,Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  obtain ⟨W,hw⟩ : ∃ W : ℕ, 12582912 ≤ W := ⟨_,le_rfl⟩
  obtain ⟨Q,hq⟩ : ∃ Q, Q = 3*W*W := ⟨_,rfl⟩
  obtain ⟨E,he,room⟩ : ∃ E, 1 ≤ E ∧ 10000*g*(Q+K+10) ≤ E :=
    ⟨_,Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  obtain ⟨B,hB,space,unit,stride,load⟩ : ∃ B,
      0 < B ∧ Sites.needed W Q g ≤ B ∧ 2000000*J*E ≤ B ∧ 10000*(K+1)*E ≤ B ∧
      10000000000000*Q*(n*n+Schedule.speed n+1)*J ≤ B := by
    refine ⟨1 + Sites.needed W Q g + 2000000*J*E + 10000*(K+1)*E +
      10000000000000*Q*(n*n+Schedule.speed n+1)*J,?_⟩
    omega
  have space' : Sites.needed W Q g ≤ B*B := space.trans (Nat.le_mul_of_pos_left _ hB)
  let H := 10000000000000000*(B*B)*(n*n)+2048*B+128*(100000*n*n+2*R)+Q+1
  refine ⟨B,H,W,Q,J,E,g,n,hB,?_⟩
  intro h hh
  unfold H at hh
  refine ⟨⟨hD,hn,hs⟩,gap,by omega,⟨hw,by omega,hj,by omega,load,by omega⟩,?_⟩
  intro m p root hm
  exact ⟨root,hm,⟨hJ,he,unit,stride,by omega⟩,hK,hg,by omega,hq,by omega,room,space'⟩

theorem limit (hh : 1 ≤ h) :
    2*(100000000*h)+14+8*(3*h+131*h+3) ≤ 1280000000*h := by omega

theorem layout (strips : Strips I.u false D R (1280000000*h) (d.used false) ∧
      Strips I.u true D R (1280000000*h) (d.used true)) :
    LayoutData L p D R 2 1280000000 K N h I.k I.d :=
  ⟨I.n₁,I.n₂,I.t,0,I.u,d.used false,d.used true,d.connections,[],d.records,d.stems,d.auxiliary,
    I.primary,I.short,I.name,d.paths,I.pieces,I.bound,I.space,d.prescribed (by decide),strips⟩

#print axioms choose
#print axioms layout
#print axioms funding

end Cut.Join.Grid.Width
