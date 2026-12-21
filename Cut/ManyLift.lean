import Cut.ManyDigit
import Cut.ManyGrid

/-! Fill each high row with a matching of the low digits. The high
digit separates rows from different blocks. Within a block we can
recover both low coordinates from the eventual full matching. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

def fill (r : ℕ) (S : List Row) (f : Row → List Row) :=
  S.flatMap fun t => (f t).map (combine r t)

variable {r b h : ℕ} {S R : List Row} {f g : Row → List Row} {a t : Row}

theorem mem_fill : a ∈ fill r S f ↔ ∃ t ∈ S, ∃ u ∈ f t, combine r t u = a := by
  simp [fill]

theorem column {c : Fin 3} {x : ℤ} :
    x ∈ (fill r S f).map (col c) ↔
      ∃ t ∈ S, ∃ y ∈ (f t).map (col c), put r (col c t) y = x := by
  simp [List.mem_map,mem_fill]
  constructor
  · rintro ⟨_,⟨t,ht,u,hu,rfl⟩,eq⟩
    exact ⟨t,ht,u,hu,(read _ _ _ _).symm.trans eq⟩
  rintro ⟨t,ht,u,hu,eq⟩
  exact ⟨_,⟨t,ht,u,hu,rfl⟩,(read _ _ _ _).trans eq⟩

theorem one_block (good : Valid b t) (u : Partial r (f t)) :
    Partial (radius r b) ((f t).map (combine r t)) := by
  constructor
  · intro c
    have e : (col c) ∘ (combine r t) = (put r (col c t)) ∘ (col c) :=
      funext fun _ => read _ _ _ _
    rw [List.map_map,e,← List.map_map]
    exact (u.1 c).map (fun x y h => add_left_cancel h)
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact combined good (u.2 v hv)

theorem low_coord {c : Fin 3} {x : ℤ} (good : Partial r S) (hx : x ∈ S.map (col c)) :
    x ∈ band r := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact (good.2 v hv).2 c

theorem filled (high : Partial b S) (ok : ∀ t ∈ S, Partial r (f t)) :
    Partial (radius r b) (fill r S f) := by
  induction S with
  | nil => exact ⟨fun _ => by simp [fill],by simp [fill]⟩
  | cons t S ih =>
    have tail : Partial b S :=
      ⟨fun c => (List.nodup_cons.mp (high.1 c)).2,fun _ hu => high.2 _ (List.mem_cons_of_mem _ hu)⟩
    have rest (u) (hu : u ∈ S) := ok u (List.mem_cons_of_mem _ hu)
    have head := ok t List.mem_cons_self
    rw [fill,List.flatMap_cons]
    refine partial_join (one_block (high.2 t List.mem_cons_self) head) (ih tail rest) ?_
    intro c x hx hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,y,hy,eq⟩ := column.mp hy
    rw [read] at eq
    have e := (equal_digits (low_coord (rest _ ha) hy) ((head.2 _ hu).2 c) eq).1
    exact (List.nodup_cons.mp (high.1 c)).1 (List.mem_map.mpr ⟨a,ha,e⟩)

theorem separate (high : Partial b (R++S)) (ok : ∀ t ∈ R, Partial r (f t))
    (ok' : ∀ t ∈ S, Partial r (g t)) :
    Partial (radius r b) (fill r R f ++ fill r S g) := by
  have p := high.1
  have nd (c) := List.nodup_append.mp (by rw [← List.map_append]; exact p c :
    (R.map (col c) ++ S.map (col c)).Nodup)
  have pre : Partial b R := ⟨fun c => (nd c).1,fun u hu => high.2 u (List.mem_append_left _ hu)⟩
  have post : Partial b S := ⟨fun c => (nd c).2.1,fun u hu => high.2 u (List.mem_append_right _ hu)⟩
  refine partial_join (filled pre ok) (filled post ok') ?_
  intro c x hx hy
  obtain ⟨a,ha,y,hy',e⟩ := column.mp hx
  obtain ⟨b,hb,z,hz,t⟩ := column.mp hy
  have eq := (equal_digits (low_coord (ok _ ha) hy') (low_coord (ok' _ hb) hz) (e.trans t.symm)).1
  exact (nd c).2.2 _ (List.mem_map.mpr ⟨_,ha,rfl⟩) _ (List.mem_map.mpr ⟨_,hb,rfl⟩) eq

theorem fill_agree (close : Agree (fill r S f) (fill r S g)) (ht : t ∈ S) :
    Agree (f t) (g t) := by
  intro u hu v hv e
  have c := close _ (mem_fill.mpr ⟨t,ht,u,hu,rfl⟩) _ (mem_fill.mpr ⟨t,ht,v,hv,rfl⟩)
    (congrArg (put r t.x) e)
  exact add_left_cancel c

theorem fill_length (L : List Row) :
    (fill r S (fun _ => L)).length = S.length * L.length := by
  induction S with
  | nil => simp [fill]
  | cons t S ih =>
    rw [fill,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    rw [fill] at ih
    rw [ih,add_comm]

#print axioms separate
#print axioms fill_agree

end
end Cut.Many
