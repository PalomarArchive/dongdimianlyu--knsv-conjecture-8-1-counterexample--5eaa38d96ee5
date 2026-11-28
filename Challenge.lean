module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The ordinary Tutte symmetric functions of the parity graphs

The six terminal triples have distinct internal decorations. Each hub is
labelled by a permutation of six neighborhood roles. The sign selects which
hubs are in the graph. The finite-palette formula uses one common weight for
all monochromatic edges and an arbitrary vertex weight for each color.
-/

@[expose] public section

open scoped BigOperators

namespace KNSV

abbrev Slot := Fin 6
abbrev Position := Fin 3
abbrev Hub (s : ℤˣ) := {p : Equiv.Perm Slot // Equiv.Perm.sign p = s}

def decoration (i : Slot) : Finset (Position × Position) :=
  match i.val with
  | 0 => ∅
  | 1 => {(0, 1)}
  | 2 => {(0, 2)}
  | 3 => {(1, 2)}
  | 4 => {(0, 1), (0, 2)}
  | _ => {(0, 1), (0, 2), (1, 2)}

def neighbors (i : Slot) : Finset Position :=
  match i.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {1}
  | 3 => {0, 1}
  | 4 => {2}
  | _ => {0, 1, 2}

abbrev Coloring (s : ℤˣ) (Color : Type) :=
  (Slot → Position → Color) × (Hub s → Color)

def edgeWeight {Color R : Type} [DecidableEq Color] [One R]
    (y : R) (a b : Color) : R :=
  if a = b then y else 1

def coloringWeight {Color R : Type} [DecidableEq Color] [CommSemiring R]
    {s : ℤˣ} (w : Color → R) (y : R) (c : Coloring s Color) : R :=
  (∏ i : Slot, (∏ a : Position, w (c.1 i a)) *
    ∏ e ∈ decoration i, edgeWeight y (c.1 i e.1) (c.1 i e.2)) *
  ∏ p : Hub s, w (c.2 p) *
    ∏ i : Slot, ∏ a ∈ neighbors (p.val i), edgeWeight y (c.1 i a) (c.2 p)

def tutte {Color R : Type} [Fintype Color] [DecidableEq Color] [CommSemiring R]
    (s : ℤˣ) (w : Color → R) (y : R) : R :=
  ∑ c : Coloring s Color, coloringWeight w y c

/-- The two-color specialization uses the label `true` for red. -/
def vertexSpin (red : Bool) : ZMod 7 := if red then 2 else 5

def edgeSpin (a b : Bool) : ZMod 7 :=
  if a = b then (if a then 2 else 3) else 1

def terminalSpin (c : Slot → Position → Bool) : ZMod 7 :=
  ∏ i : Slot, (∏ a : Position, vertexSpin (c i a)) *
    ∏ e ∈ decoration i, edgeSpin (c i e.1) (c i e.2)

def singleHub (c : Slot → Position → Bool) (p : Equiv.Perm Slot) (red : Bool) :
    ZMod 7 :=
  vertexSpin red * ∏ i : Slot, ∏ a ∈ neighbors (p i), edgeSpin (c i a) red

/-- Sum over every coloring, retaining the two different monochromatic edge weights. -/
def spin (s : ℤˣ) : ZMod 7 :=
  ∑ c : Coloring s Bool, terminalSpin c.1 *
    ∏ p : Hub s, singleHub c.1 p.val (c.2 p)

def hubProduct (s : ℤˣ) (c : Slot → Position → Bool) : ZMod 7 :=
  ∏ p : Hub s, (singleHub c p.val false + singleHub c p.val true)

theorem tutte_even_eq_odd {Color R : Type} [Fintype Color] [DecidableEq Color]
    [CommSemiring R] (w : Color → R) (y : R) :
    tutte 1 w y = tutte (-1) w y := by
  sorry

/-- A graph with vertex type V and one list entry per edge, including loop
and parallel-edge occurrences. -/
def spinGraph {V : Type} [Fintype V] [DecidableEq V] (edges : List (V × V)) : ZMod 7 :=
  ∑ c : V → Bool, (∏ v : V, vertexSpin (c v)) *
    (edges.map fun e => edgeSpin (c e.1) (c e.2)).prod

/-- Contraction identifies the vertex `none` with the vertex `some v`. -/
def mergeVertex {V : Type} (v : V) (a : Option V) : V := a.getD v

/-- The specialization of the paper's loopy deletion–contraction rule.
The head edge has distinct endpoints and survives contraction as a loop. -/
theorem spinGraph_contract {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (edges : List (Option V × Option V)) :
    spinGraph ((none, some v) :: edges) =
      spinGraph edges + spinGraph
        ((v, v) :: edges.map (fun e => (mergeVertex v e.1, mergeVertex v e.2))) := by
  sorry

/-- The parity graphs have equal finite-palette Tutte coloring sums, and their
two-color loopy state sums differ in `ZMod 7`. -/
theorem parity_counterexample :
    (∀ (Color R : Type) [Fintype Color] [DecidableEq Color] [CommSemiring R]
      (w : Color → R) (y : R), tutte 1 w y = tutte (-1) w y) ∧
    spin 1 ≠ spin (-1) := by
  sorry

end KNSV
