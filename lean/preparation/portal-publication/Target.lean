import Mathlib

open scoped BigOperators

abbrev TrureturingFourfoldCup23Vertex := Fin 23
abbrev TrureturingFourfoldCup23Simplex4 := Fin 5 → TrureturingFourfoldCup23Vertex
abbrev TrureturingFourfoldCup23Simplex3 := Fin 4 → TrureturingFourfoldCup23Vertex

/-- A finite abstract simplicial complex with vertex set `Fin 23`. -/
structure TrureturingFourfoldCup23Complex where
  faces : Set (Finset TrureturingFourfoldCup23Vertex)
  downwardClosed : ∀ face larger : Finset TrureturingFourfoldCup23Vertex,
    face ⊆ larger → larger ∈ faces → face ∈ faces
  allVertices : ∀ v : TrureturingFourfoldCup23Vertex, ({v} : Finset TrureturingFourfoldCup23Vertex) ∈ faces

/-- A rational edge assignment is closed when its coboundary vanishes on each triangle. -/
def TrureturingFourfoldCup23IsCocycle (K : TrureturingFourfoldCup23Complex)
    (edge : TrureturingFourfoldCup23Vertex → TrureturingFourfoldCup23Vertex → ℚ) : Prop :=
  ∀ u v w : TrureturingFourfoldCup23Vertex, u < v → v < w →
    ({u, v, w} : Finset TrureturingFourfoldCup23Vertex) ∈ K.faces →
    edge v w - edge u w + edge u v = 0

/-- The coefficient of an oriented tetrahedron in the boundary of a rational 4-chain. -/
noncomputable def trureturingFourfoldCup23BoundaryCoefficient
    (simplices : Finset TrureturingFourfoldCup23Simplex4)
    (coefficient : TrureturingFourfoldCup23Simplex4 → ℚ)
    (face : TrureturingFourfoldCup23Simplex3) : ℚ := by
  classical
  exact ∑ s ∈ simplices, ∑ i : Fin 5,
    if (fun j : Fin 4 => s (i.succAbove j)) = face then
      ((-1 : ℚ) ^ i.val) * coefficient s
    else 0

/-- The ordered Alexander–Whitney product evaluated on one oriented 4-simplex. -/
def trureturingFourfoldCup23CupOnSimplex
    (edge : Fin 4 → TrureturingFourfoldCup23Vertex → TrureturingFourfoldCup23Vertex → ℚ)
    (s : TrureturingFourfoldCup23Simplex4) : ℚ :=
  edge 0 (s 0) (s 1) * edge 1 (s 1) (s 2) * edge 2 (s 2) (s 3) * edge 3 (s 3) (s 4)

/-- The existence question. Over `ℚ` a cup class is nonzero exactly when it
evaluates nontrivially on some cycle. -/
def wishpool_target_prop : Prop :=
  ∃ (K : TrureturingFourfoldCup23Complex)
    (edge : Fin 4 → TrureturingFourfoldCup23Vertex → TrureturingFourfoldCup23Vertex → ℚ)
    (simplices : Finset TrureturingFourfoldCup23Simplex4)
    (coefficient : TrureturingFourfoldCup23Simplex4 → ℚ),
    (∀ i : Fin 4, TrureturingFourfoldCup23IsCocycle K (edge i)) ∧
    (∀ s ∈ simplices, StrictMono s ∧ Finset.univ.image s ∈ K.faces) ∧
    (∀ face : TrureturingFourfoldCup23Simplex3,
      trureturingFourfoldCup23BoundaryCoefficient simplices coefficient face = 0) ∧
    (∑ s ∈ simplices, coefficient s * trureturingFourfoldCup23CupOnSimplex edge s) ≠ 0
