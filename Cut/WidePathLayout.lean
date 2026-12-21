import Cut.WidePathStart
import Cut.WideLayout

/-!
The Boolean for the inner endpoint accounts for the parity of the
path length. Varying the last index of the outer opening then solves
the congruence for the free passes.
-/

namespace Cut.Join.One

open Opening.Prepare

variable {N G h B k n D R F : ℕ}

theorem choose_k (h : ℕ) : ∃ k, h ≤ k ∧ k ≤ h+2 ∧ 3 ∣ 2*k-1 := by
  refine ⟨3*(h/3)+2,by omega,by omega,2*(h/3)+1,by omega⟩

theorem Spec.size_bound (s : Spec n D R k F) (kh : k ≤ 2*h) (b : Bool) :
    U k F + V F b ≤ 20*(h*h) := by
  obtain ⟨_,_,ub,_,_⟩ := s.room
  have hk := s.plenty.1
  have sq := Nat.mul_self_le_mul_self kh
  rw [show 2*h*(2*h) = 4*(h*h) by ring] at sq
  have := Nat.le_mul_of_pos_left k (show 0 < k by omega)
  unfold U V
  omega

theorem allocate (size : Schedule.Size n D) (large : threshold n R ≤ k)
    (kh : k ≤ 2*h) (space : 100*(h*h) ≤ N) (b : Bool) (par : N%2 = b.toNat) :
    ∃ (F L n₁ n₂ A : ℕ) (u : Layout (2*k-1) N n₁ n₂ A 0),
      Spec n D R k F ∧ Spec n D R k L ∧
      u.U false = U k F ∧ u.V false = V F true ∧
      u.U true = U k L ∧ u.V true = V L b ∧ n₁+n₂ ≤ 40*(h*h) := by
  let L := start k n
  have a : Spec n D R k L := ⟨size,large,le_rfl,Nat.le_add_right _ _⟩
  have hk := a.plenty.1
  have lb : base k+3*k ≤ L := a.room.1
  have sum : U k L + V L true + (U k L + V L b) ≤ N+1 := by
    have := a.size_bound kh true
    have := a.size_bound kh b
    omega
  have e : (U k L + V L true + (U k L + V L b)) % 2 = (N+1)%2 := by
    cases b <;> simp [U,V] at par ⊢ <;> omega
  obtain ⟨v,A,hv,t⟩ := Grid.adjust_order (p := 2*k-1) (by omega) sum e
  let F := L+v
  have o : Spec n D R k F := ⟨size,large,Nat.le_add_right _ _,Nat.add_le_add_left (by omega) _⟩
  have offset : U k L + V L true + 2*v = U k F + V F true := by
    unfold F U V
    simp
    omega
  rw [offset,show 2*(2*k-1)*A = 2*A*(2*k-1) by ring] at t
  have order : U k F + V F true + 2*A*(2*k-1) +
      (U k L + V L b + 2*0*(2*k-1)) = N+1 := by
    simp only [Nat.mul_zero,Nat.zero_mul]
    omega
  have left : 2*k-1 ≤ U k F := by unfold F U; omega
  have right : 2*k-1 ≤ U k L := by unfold U; omega
  exact ⟨F,L,U k F + V F true,U k L + V L b,A,
    ⟨U k F,V F true,V L b,U k L,rfl,Nat.add_comm _ _,left,right,order,by omega⟩,
    o,a,rfl,rfl,rfl,rfl,by have := o.size_bound kh true; have := a.size_bound kh b; omega⟩

#print axioms choose_k
#print axioms allocate

end Cut.Join.One
