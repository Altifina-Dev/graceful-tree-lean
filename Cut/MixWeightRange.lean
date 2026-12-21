import Cut.MixWeightPlacement

/-! Ranges of the rank and label distributions. Ranks stay inside
the interval. The extra offsets may cause bounded overflow. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {V J C : Type*}

theorem expand_rank {A : Type*} (q : Pick.Law A) {H : ℤ} {l : Law} {z : A → ℤ}
    (m : ∀ a ∈ q.supp, z a ∈ ranks H)
    (test : ∀ f, q.avg (fun a => f (z a)) = l.test H f) (f : ℤ → ℝ) :
    q.avg (fun a => f (z a)) = ∑ x ∈ ranks H, Law.mass H l x * f x := by
  have one (a : A) (ha : a ∈ q.supp) :
      f (z a) = ∑ x ∈ ranks H, hit x (z a) * f x := by
    simp [hit,ite_mul,m a ha]
  rw [q.avg_congr one,Pick.Law.avg_sum]
  exact sum_congr rfl fun x _ => by rw [Pick.Law.avg_mul,test]; rfl

namespace Layout
variable (L : Layout V J C) (d : Draw)
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem raw_rank {z : V → ℤ} (hz : z ∈ (L.raw d).supp) (x : V) :
    z x ∈ ranks d.H := by
  obtain ⟨t,ht,htz⟩ := (Pick.Law.mem_bind _ _).mp hz
  have h := (Pick.mem_menus _).mp htz x
  have r : t (L.seed x) ∈ ranks d.H := (Pick.mem_menus _).mp ht (L.seed x)
  have oldm : L.old d t x ∈ ranks d.H := by
    simp only [mem_ranks,old,turn] at r ⊢
    split <;> omega
  unfold update at h
  cases b : L.role x with
  | none =>
    simp only [b,Draw.split,Pick.Law.point,mem_singleton] at h
    rwa [h]
  | some q =>
    simp only [b,Draw.split,dif_pos oldm] at h
    exact h

theorem shifted_range {e : C → ℤ} (he : ∀ c, e c ∈ offsets d.R)
    {z : V → ℤ} (hz : z ∈ (L.shiftedRaw d e).supp) (x : V) :
    -d.R ≤ z x ∧ z x < d.H+d.R := by
  obtain ⟨a,ha,ham⟩ := (Pick.Law.mem_bind _ _).mp hz
  obtain ⟨b,hb,rfl⟩ := (Pick.Law.mem_map _).mp ham
  have ra := L.raw_rank d ha x
  have rb : b x ∈ offsets d.R := (Pick.mem_menus _).mp hb x
  have rc := he (L.comp x)
  simp only [mem_ranks,mem_offsets,moved] at ra rb rc ⊢
  omega

variable [Fintype C] [DecidableEq C]

theorem place_range {z : V → ℤ} (hz : z ∈ (L.place d).supp) (x : V) :
    -d.R ≤ z x ∧ z x < d.H+d.R := by
  obtain ⟨e,he,h⟩ := (Pick.Law.mem_bind _ _).mp hz
  exact L.shifted_range d ((Pick.mem_menus _).mp he) h x

#print axioms place_range
end Layout

end Cut.MixWeight
