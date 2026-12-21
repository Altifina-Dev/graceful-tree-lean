import Cut.ScaleHighBase
import Mathlib.Tactic.Choose

/-!
Prescribed supplier slots. Each large scale uses one index interval
starting at the number of suppliers on that side at that scale.
Those intervals are disjoint, including with the exceptional slot at
index zero.
-/

namespace Cut.ScaleHigh
open List
open scoped Classical

variable {S s t i j : ℤ} {w v : Slot}

/-- The whole band for the donors and heavy groups. -/
def Band (S d : ℤ) : Prop := 2742*S ≤ 1000*d ∧ 1000*d ≤ 2758*S

/-- The two windows used for extra high vertices in the closure. -/
def Closure (S d : ℤ) : Prop :=
  (2800*T S ≤ 1000*d ∧ 1000*d ≤ 2820*T S) ∨
  (78000*T S ≤ 100000*d ∧ 100000*d ≤ 78000*T S+2*S)

structure SlotOK (S : ℤ) (w : Slot) : Prop where
  positive : 2 ≤ w.depth
  even : w.depth % 2 = 0
  residue : w.high = false → w.depth % 24 = 6
  low : w.high = false → 1000*w.depth ≤ 310*T S
  high : w.high = true → 1000*w.depth ≤ 194*T S
  separated : 1000*w.depth ≤ 2480*S ∨ 3072*S ≤ 1000*w.depth

theorem SlotOK.far (h : SlotOK S w) (g : Band S i) :
    2*S < 100000*|w.depth-i| := by
  have := h.positive
  have := h.separated
  unfold Band at g
  rw [abs_eq_max_neg]
  omega

theorem SlotOK.clear (h : SlotOK S w) : w ∉ path := by
  have := h.positive
  simp only [path,mem_cons,not_mem_nil,or_false,zero]
  rintro (rfl | rfl | rfl)
  · contradiction
  · contradiction
  · have := h.residue rfl
    contradiction

theorem SlotOK.limit (h : SlotOK S w) : w.depth ≤ 2048*S := by
  have := h.positive
  cases e : w.high
  · have l := h.low e
    unfold T at l
    omega
  · have l := h.high e
    unfold T at l
    omega

theorem SlotOK.closure (h : SlotOK S w) : ¬ Closure S w.depth := by
  have := h.positive
  have := h.limit
  have le : 1000*w.depth ≤ 310*T S := by
    cases e : w.high
    · exact h.low e
    · have a := h.high e
      omega
  unfold Closure
  unfold T at *
  omega

theorem Offered.ok (a : Large S) (h : Offered S w) : SlotOK S w := by
  have big := a.big
  rcases h with rfl | ⟨s,i,sc,late,lo,hi,eq⟩
  · constructor <;> simp [one,T] <;> omega
  have g : Window s w := eq.symm ▸ offer_window w.high late lo hi
  have p := sc.pos
  have u := sc.upper
  have l := g.limits
  refine ⟨by omega,g.even,g.residue,fun e => ?_,fun e => ?_,?_⟩
  · have := g.low e
    omega
  · have := g.high e
    omega
  · rcases a.dyad.around sc.dyad with small|large
    · exact .inl (by omega)
    · exact .inr (by omega)

noncomputable def slots (S : ℤ) : List Slot :=
  ((((Finset.univ : Finset Bool) ×ˢ Finset.Icc (1:ℤ) (2048*S)).image
    (fun p => Slot.mk p.1 p.2)).filter (Offered S)).toList

theorem slots_nodup (S : ℤ) : (slots S).Nodup := Finset.nodup_toList _

theorem mem_slots (a : Large S) : w ∈ slots S ↔ Offered S w := by
  simp only [slots,Finset.mem_toList,Finset.mem_filter,Finset.mem_image,
    Finset.mem_product,Finset.mem_univ,Finset.mem_Icc,true_and]
  refine ⟨And.right,fun h => ⟨⟨(w.high,w.depth),?_,rfl⟩,h⟩⟩
  have g := h.ok a
  exact ⟨le_trans (by decide) g.positive,g.limit⟩

private def Code (S : ℤ) (w : Slot) (q : ℤ) : Prop :=
  (w = one ∧ q = 0) ∨
  ∃ s i, Scale S s ∧ cutoff ≤ s ∧ 0 ≤ i ∧ i < s/radix ∧ w = offer s w.high i ∧
    q = s/radix+i

private theorem code_exists (h : Offered S w) : ∃ q, Code S w q := by
  rcases h with e|⟨s,i,sc,b,lo,hi,eq⟩
  · exact ⟨0,.inl ⟨e,rfl⟩⟩
  · exact ⟨_,.inr ⟨s,i,sc,b,lo,hi,eq,rfl⟩⟩

private theorem code_range (a : Large S) (h : Code S w j) :
    0 ≤ j ∧ j < 2100*mu S := by
  have := a.big
  unfold mu radix
  rcases h with ⟨_,rfl⟩ | ⟨s,i,sc,_,lo,hi,_,rfl⟩
  · omega
  · have u := sc.upper
    unfold T at u
    unfold radix at hi ⊢
    omega

private theorem code_inj (h : Code S w j) (g : Code S v j)
    (side : w.high = v.high) : w = v := by
  rcases h with ⟨rfl,z⟩ | ⟨s,i,sc,_,lo,hi,eq,e⟩ <;>
    rcases g with ⟨rfl,z'⟩ | ⟨t,k,tc,_,lk,hk,eq',e'⟩
  · rfl
  · omega
  · omega
  have st : s = t := by
    unfold radix at hi hk e e'
    rcases lt_trichotomy s t with l|l|l
    · have := sc.dyad.gap tc.dyad l
      omega
    · exact l
    · have := tc.dyad.gap sc.dyad l
      omega
  subst t
  have ik : i = k := by omega
  rw [side,ik] at eq
  exact eq.trans eq'.symm

theorem side_count (a : Large S) (b : Bool) :
    (((slots S).filter (fun w => w.high == b)).length : ℤ) ≤ 2100*mu S := by
  let ws := (slots S).filter (fun w => w.high == b)
  have cut (w : Slot) (h : w ∈ ws) : Offered S w ∧ w.high = b := by
    simpa [ws,mem_slots a] using h
  choose! code good using fun w (hw : w ∈ ws) => code_exists (cut w hw).1
  have nd : (ws.map code).Nodup := by
    apply ((slots_nodup S).filter _).map_on
    intro w hw v hv eq
    have e := good w hw
    rw [eq] at e
    exact code_inj e (good v hv) ((cut w hw).2.trans (cut v hv).2.symm)
  have sub : ws.map code ⊆ (Finset.Icc 0 (2100*mu S-1)).toList := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hq
    have := code_range a (good w hw)
    rw [Finset.mem_toList,Finset.mem_Icc]
    omega
  have result := (subperm_of_subset nd sub).length_le
  rw [length_map,Finset.length_toList,Int.card_Icc] at result
  have pos : 0 ≤ mu S := by have := a.big; unfold mu radix; omega
  change (ws.length : ℤ) ≤ _
  omega

#print axioms Offered.ok
#print axioms side_count

end Cut.ScaleHigh
