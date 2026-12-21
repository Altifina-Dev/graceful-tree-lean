import Cut.JoinStemWalk

/-!
Insert a different number of free passes between the same two lists.
Shifting the occupied blocks preserves each local index. In particular
the passage of a prescribed edge through the cut is unchanged.
-/

namespace Cut.Join

open List Grid

namespace Layout

variable {k M N n₁ n₂ a A : ℕ} (u : Layout (2*k-1) M n₁ n₂ a 0)
    (size : n₁ + 2*A*(2*k-1) + (n₂ + 2*0*(2*k-1)) = N+1)

def resize : Layout (2*k-1) N n₁ n₂ A 0 :=
  ⟨u.x₁,u.y₁,u.x₂,u.y₂,u.outer,u.inner,u.left,u.right,size,u.positive⟩

local notation "v" => u.resize size

def relabel (x : ℕ) :=
  if x < u.x₁ then x else
  if x ≤ u.cut then (v).cut - (u.cut-x) else
  if M-x < u.y₁ then N-(M-x) else (v).width+(x-u.width)

local notation "f" => u.relabel size

theorem relabel_low (x : ℕ) : f x ≤ (v).cut ↔ x ≤ u.cut := by
  have hp := u.positive
  have ha := u.left
  have hd := (v).dimensions
  simp only [width,resize] at hd
  simp only [relabel,cut,width,resize]
  split_ifs <;> omega

theorem relabel_x (s : Bool) {x : ℕ} (hx : x < u.U s) : f (u.X s x) = (v).X s x := by
  have hp := u.positive
  have ha := u.left
  have hd := u.dimensions
  cases s <;> simp [X,relabel,U,cut,width,resize] at hx hd ⊢
  all_goals (try split_ifs) <;> omega

theorem relabel_y (s : Bool) {y : ℕ} (hy : y < u.V s) : f (u.Y s y) = (v).Y s y := by
  have hp := u.positive
  have ha := u.left
  have hd := u.dimensions
  cases s <;> simp [Y,relabel,V,cut,width,resize] at hy hd ⊢
  all_goals (try split_ifs) <;> omega

theorem relabel_mark (s : Bool) {i : ℕ} (hi : i < 2*k-1) :
    f (u.mark s i) = (v).mark s i := by
  have := u.enough s
  have eq := u.relabel_x size s (show u.origin s+i < u.U s by unfold origin; omega)
  cases s <;> exact eq

theorem relabel_vertex {x : Vertex} (hx : x.fits u) :
    f (x.label u) = x.label v := by
  unfold Vertex.label
  unfold Vertex.fits at hx
  split_ifs at hx ⊢
  · exact u.relabel_x size _ hx
  · exact u.relabel_y size _ hx

def changeEdge (e : Edge) : Edge := (f e.1,f e.2)
def changePaths (b : Paths) : Paths := fun s i => (b s i).map (u.changeEdge size)

theorem relabel_walk {x y : ℕ} {es : List Edge} (w : Walk x y es) :
    Walk (f x) (f y) (es.map (u.changeEdge size)) := by
  have ht := congrArg (List.map f) w
  simp only [Walk,map_cons,map_append,map_nil,map_map] at ht ⊢
  exact ht

theorem relabel_filter (es : List Edge) :
    (es.map (u.changeEdge size)).filter (missed (v).cut) =
      (es.filter (missed u.cut)).map (u.changeEdge size) := by
  have eq : missed (v).cut ∘ u.changeEdge size = missed u.cut := by
    funext e
    simp [missed,changeEdge,relabel_low]
  rw [filter_map,eq]

theorem relabel_steps (es : List Grid.Step) (legal : ∀ e ∈ es, Legal u e) :
    (drawSteps u es).map (u.changeEdge size) = drawSteps v es := by
  rw [drawSteps,drawSteps,map_map]
  apply map_congr_left
  intro e he
  simp only [Function.comp_def,changeEdge,leg,relabel_vertex u size (legal e he).start,
    relabel_vertex u size (legal e he).finish]

theorem relabel_used {s : Bool} {o : Used}
    (hx : o.x ⊆ range (u.U s)) (hy : o.y ⊆ range (u.V s)) :
    (o.labels u s).map f = o.labels v s := by
  rw [Used.labels,Used.labels,map_append,map_map,map_map]
  exact congrArg₂ (· ++ ·)
    (map_congr_left (fun _ hm => u.relabel_x size s (mem_range.mp (hx hm))))
    (map_congr_left (fun _ hm => u.relabel_y size s (mem_range.mp (hy hm))))

#print axioms relabel_walk
#print axioms relabel_filter
#print axioms relabel_steps
#print axioms relabel_used

end Layout

end Cut.Join
