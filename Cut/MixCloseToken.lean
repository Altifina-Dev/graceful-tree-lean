import Cut.MixCloseCertified
import Cut.MixCloseModel
import Cut.MixPlaceSetting

/-!
Each selected local value is requested either directly or through
a pending anchor. An anchor forbids the corresponding direct test.
For the contact at zero its reserved length is used implicitly.
-/

namespace Cut.MixClose
open MixMark MixRepair Finset
open scoped Classical
noncomputable section

def direct : Resource → Asset := Sum.elim Asset.label Asset.length

def Covers (path : Bool) (M : ℕ) (zero : Bool) (marked U : Finset Asset) (v : Resource) :=
  direct v ∈ U ∨ ∃ a ∈ U, a ≠ direct v ∧ a ∈ marked ∧ v ∈ claim path a ∧
    ¬accept path M zero marked (direct v)

def Admitted (path : Bool) (M : ℕ) (zero : Bool) (marked U : Finset Asset) :=
  ∀ a ∈ U, accept path M zero marked a

variable {path zero : Bool} {M : ℕ} {marked U V : Finset Asset} {v : Resource} {x y : ℤ}

theorem Covers.free (h : Covers path M zero marked U v)
    (ok : Admitted path M zero marked U) (s : Safe path M marked.toList) :
    direct v ∉ marked := by
  rcases h with m|⟨a,_,ne,hit,use,_⟩
  · have g := ok _ m
    cases v <;> exact g.1
  intro t
  exact disjoint_left.mp (separate_members s.apart (mem_toList.mpr hit)
    (mem_toList.mpr t) ne) use (by cases v <;> exact mem_singleton_self _)

theorem Covers.shared (h : Covers path M zero marked U v) (g : Covers path M zero marked V v)
    (a : Admitted path M zero marked U) (b : Admitted path M zero marked V)
    (s : Safe path M marked.toList) : ¬Disjoint U V := by
  intro d
  rcases h with u|⟨i,ui,_,mi,claimI,noI⟩ <;> rcases g with w|⟨j,vj,_,mj,claimJ,noJ⟩
  · exact disjoint_left.mp d u w
  · exact noJ (a _ u)
  · exact noI (b _ w)
  have ne : i ≠ j := fun e => disjoint_left.mp d ui (e.symm ▸ vj)
  exact disjoint_left.mp (separate_members s.apart (mem_toList.mpr mi)
    (mem_toList.mpr mj) ne) claimI claimJ

theorem Admitted.anchor (a : Admitted path M zero marked U)
    (h : head path M y ∈ U) (fit : x = y ∨ path = true ∧ x = y+gap M) :
    Covers path M zero marked U (.inl x) := by
  refine .inr ⟨_,h,by simp [direct,head],a _ h,?_,?_⟩
  · rcases fit with rfl|⟨rfl,rfl⟩
    · cases path <;> simp [head,claim]
    simp [head,claim]
  intro act
  change accept path M zero marked (.label x) at act
  rcases fit with rfl|⟨hp,rfl⟩
  · exact act.2.1 (a _ h)
  exact act.2.2 hp (by rw [add_sub_cancel_right]; exact a _ h)

theorem Admitted.contact (a : Admitted false M true marked U)
    (h : head false M x ∈ U) : Covers false M true marked U (.inr x) := by
  refine .inr ⟨_,h,by simp [direct,head],a _ h,by simp [head,claim],?_⟩
  exact fun act => act.2 rfl (a _ h)

#print axioms Covers.free
#print axioms Covers.shared

end
end Cut.MixClose
