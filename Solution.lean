module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin
import all Mathlib.Data.Finset.Insert

/-!
# The ordinary Tutte symmetric functions of the parity graphs

The six terminal triples have distinct internal decorations. Each hub is
labelled by a permutation of six neighborhood roles. The sign selects which
hubs are in the graph. The finite-palette formula uses one common weight for
all monochromatic edges and an arbitrary vertex weight for each color.
-/

@[expose] public section

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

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

private def pattern {Color : Type} [DecidableEq Color] (f : Position → Color) :
    Fin 5 :=
  if f 0 = f 1 then (if f 0 = f 2 then 0 else 1)
  else if f 0 = f 2 then 2
  else if f 1 = f 2 then 3 else 4

private theorem pattern_eq {Color : Type} [DecidableEq Color]
    (f g : Position → Color) (h : pattern f = pattern g) (a b : Position) :
    (f a = f b) ↔ (g a = g b) := by
  have test (x : Position → Color) :
      ((x 0 = x 1) ↔ pattern x = 0 ∨ pattern x = 1) ∧
      ((x 0 = x 2) ↔ pattern x = 0 ∨ pattern x = 2) ∧
      ((x 1 = x 2) ↔ pattern x = 0 ∨ pattern x = 3) := by
    by_cases h01 : x 0 = x 1 <;> by_cases h02 : x 0 = x 2 <;>
      by_cases h12 : x 1 = x 2 <;> simp_all [pattern]
  have h01 : (f 0 = f 1) ↔ (g 0 = g 1) := by
    rw [(test f).1, (test g).1, h]
  have h02 : (f 0 = f 2) ↔ (g 0 = g 2) := by
    rw [(test f).2.1, (test g).2.1, h]
  have h12 : (f 1 = f 2) ↔ (g 1 = g 2) := by
    rw [(test f).2.2, (test g).2.2, h]
  fin_cases a <;> fin_cases b
  all_goals
    first
    | solve | simp
    | exact h01
    | exact h02
    | exact h12
    | exact (eq_comm.trans h01).trans eq_comm
    | exact (eq_comm.trans h02).trans eq_comm
    | exact (eq_comm.trans h12).trans eq_comm

private theorem repeated (f : Slot → Fin 5) :
    ∃ pair : Slot × Slot, pair.1 ≠ pair.2 ∧ f pair.1 = f pair.2 := by
  by_contra! h
  have inj : Function.Injective f := fun i j hij => by_contra (fun hn => h (i, j) hn hij)
  have := Fintype.card_le_of_injective _ inj
  simp at this

private noncomputable def chosen (f : Slot → Fin 5) := Classical.choose (repeated f)

private noncomputable def exchange (f : Slot → Fin 5) : Equiv.Perm Slot :=
  Equiv.swap (chosen f).1 (chosen f).2

private theorem exchange_invol (f : Slot → Fin 5) (i : Slot) :
    exchange f (exchange f i) = i := by
  simp [exchange]

private theorem exchange_sign (f : Slot → Fin 5) :
    Equiv.Perm.sign (exchange f) = -1 :=
  Equiv.Perm.sign_swap (Classical.choose_spec (repeated f)).1

private theorem exchange_pattern (f : Slot → Fin 5) (i : Slot) :
    f (exchange f i) = f i := by
  have h := (Classical.choose_spec (repeated f)).2
  unfold exchange
  simp only [Equiv.swap_apply_def]
  split
  · subst i; exact h.symm
  split
  · subst i; exact h
  rfl

private def hubExchange (s : ℤˣ) (τ : Equiv.Perm Slot)
    (orderTwo : ∀ i, τ (τ i) = i) (odd : Equiv.Perm.sign τ = -1) :
    Hub s ≃ Hub (-s) where
  toFun p := ⟨p.val * τ, by rw [Equiv.Perm.sign_mul, p.property, odd]; simp⟩
  invFun p := ⟨p.val * τ, by rw [Equiv.Perm.sign_mul, p.property, odd]; simp⟩
  left_inv p := Subtype.ext (Equiv.ext fun i => congrArg p.val (orderTwo i))
  right_inv p := Subtype.ext (Equiv.ext fun i => congrArg p.val (orderTwo i))

private noncomputable def move {Color : Type} [DecidableEq Color] {s : ℤˣ}
    (c : Coloring s Color) : Coloring (-s) Color :=
  let f := fun i => pattern (c.1 i)
  let τ := exchange f
  (fun i => c.1 (τ i),
    fun p => c.2 ((hubExchange s τ (exchange_invol f) (exchange_sign f)).symm p))

private theorem move_pattern {Color : Type} [DecidableEq Color] {s : ℤˣ}
    (c : Coloring s Color) :
    (fun i => pattern ((move c).1 i)) = (fun i => pattern (c.1 i)) :=
  funext (exchange_pattern (fun i => pattern (c.1 i)))

private noncomputable def moveBack {Color : Type} [DecidableEq Color] {s : ℤˣ}
    (c : Coloring (-s) Color) : Coloring s Color :=
  let f := fun i => pattern (c.1 i)
  let τ := exchange f
  (fun i => c.1 (τ i),
    fun p => c.2 (hubExchange s τ (exchange_invol f) (exchange_sign f) p))

private theorem moveBack_pattern {Color : Type} [DecidableEq Color] {s : ℤˣ}
    (c : Coloring (-s) Color) :
    (fun i => pattern ((moveBack (s := s) c).1 i)) = (fun i => pattern (c.1 i)) :=
  funext (exchange_pattern (fun i => pattern (c.1 i)))

private noncomputable def coloringExchange {Color : Type} [DecidableEq Color] (s : ℤˣ) :
    Coloring s Color ≃ Coloring (-s) Color where
  toFun := move
  invFun := moveBack
  left_inv c := by
    dsimp [moveBack]
    rw [move_pattern c]
    apply Prod.ext
    · funext i
      exact congrArg c.1 (exchange_invol _ i)
    · funext p
      simp [move]
  right_inv c := by
    dsimp [move]
    rw [moveBack_pattern (s := s) c]
    apply Prod.ext
    · funext i
      exact congrArg c.1 (exchange_invol _ i)
    · funext p
      simp [moveBack]

private theorem move_weight {Color R : Type} [DecidableEq Color] [CommSemiring R]
    {s : ℤˣ} (w : Color → R) (y : R) (c : Coloring s Color) :
    coloringWeight w y (move c) = coloringWeight w y c := by
  let f := fun i => pattern (c.1 i)
  let τ := exchange f
  let e := hubExchange s τ (exchange_invol f) (exchange_sign f)
  change
    (∏ i : Slot, (∏ a : Position, w (c.1 (τ i) a)) *
      ∏ uv ∈ decoration i, edgeWeight y (c.1 (τ i) uv.1) (c.1 (τ i) uv.2)) *
    (∏ p : Hub (-s), w (c.2 (e.symm p)) *
      ∏ i : Slot, ∏ a ∈ neighbors (p.val i),
        edgeWeight y (c.1 (τ i) a) (c.2 (e.symm p))) = _
  unfold coloringWeight
  apply congrArg₂ (· * ·)
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    apply congrArg₂ (· * ·)
    · exact Fintype.prod_equiv τ _ _ (fun i => rfl)
    · apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro uv _
      unfold edgeWeight
      have same := pattern_eq _ _ (exchange_pattern f i) uv.1 uv.2
      change (c.1 (τ i) uv.1 = c.1 (τ i) uv.2) ↔ _ at same
      by_cases h : c.1 i uv.1 = c.1 i uv.2
      · simp [h, same.mpr h]
      · have h' : c.1 (τ i) uv.1 ≠ c.1 (τ i) uv.2 := fun he => h (same.mp he)
        simp [h, h']
  · apply Fintype.prod_equiv e.symm _ _
    intro p
    apply congrArg (w (c.2 (e.symm p)) * ·)
    apply Fintype.prod_equiv τ _ _
    intro i
    have h : (e.symm p).val (τ i) = p.val i := congrArg p.val (exchange_invol f i)
    rw [h]

theorem tutte_even_eq_odd {Color R : Type} [Fintype Color] [DecidableEq Color]
    [CommSemiring R] (w : Color → R) (y : R) :
    tutte 1 w y = tutte (-1) w y := by
  unfold tutte
  apply Fintype.sum_equiv (coloringExchange 1) _ _
  intro c
  exact (move_weight w y c).symm

/-- A graph with vertex type V and one list entry per edge, including loop
and parallel-edge occurrences. -/
def spinGraph {V : Type} [Fintype V] [DecidableEq V] (edges : List (V × V)) : ZMod 7 :=
  ∑ c : V → Bool, (∏ v : V, vertexSpin (c v)) *
    (edges.map fun e => edgeSpin (c e.1) (c e.2)).prod

/-- Contraction identifies the vertex `none` with the vertex `some v`. -/
def mergeVertex {V : Type} (v : V) (a : Option V) : V := a.getD v

private def extendColor {V : Type} (b : Bool) (c : V → Bool) : Option V → Bool
  | none => b
  | some v => c v

private theorem spinGraph_split {V : Type} [Fintype V] [DecidableEq V]
    (edges : List (Option V × Option V)) :
    spinGraph edges =
      ∑ c : V → Bool, ∑ b : Bool,
        (vertexSpin b * ∏ v, vertexSpin (c v)) *
          (edges.map fun e => edgeSpin (extendColor b c e.1) (extendColor b c e.2)).prod := by
  unfold spinGraph
  let e : (Option V → Bool) ≃ (V → Bool) × Bool :=
    (Equiv.piOptionEquivProd (β := fun _ => Bool)).trans (Equiv.prodComm _ _)
  rw [← Fintype.sum_prod_type (fun (p : (V → Bool) × Bool) =>
    (vertexSpin p.2 * ∏ v, vertexSpin (p.1 v)) *
      (edges.map fun a => edgeSpin (extendColor p.2 p.1 a.1) (extendColor p.2 p.1 a.2)).prod)]
  apply Fintype.sum_equiv e _ _
  intro c
  simp only [Fintype.prod_option]
  have same : extendColor (c none) (fun v => c (some v)) = c := by
    funext a
    cases a <;> rfl
  change _ = (vertexSpin (c none) * ∏ v, vertexSpin (c (some v))) *
    (edges.map fun a => edgeSpin
      (extendColor (c none) (fun v => c (some v)) a.1)
      (extendColor (c none) (fun v => c (some v)) a.2)).prod
  rw [same]

theorem spinGraph_contract {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (edges : List (Option V × Option V)) :
    spinGraph ((none, some v) :: edges) =
      spinGraph edges + spinGraph
        ((v, v) :: edges.map (fun e => (mergeVertex v e.1, mergeVertex v e.2))) := by
  rw [spinGraph_split, spinGraph_split]
  unfold spinGraph
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  let tails (b : Bool) := (edges.map fun e => edgeSpin (extendColor b c e.1) (extendColor b c e.2)).prod
  let weight := ∏ x, vertexSpin (c x)
  have merge (a : Option V) : c (mergeVertex v a) = extendColor (c v) c a := by
    cases a <;> rfl
  simp only [List.map_cons, List.prod_cons, Fintype.sum_bool, List.map_map]
  change vertexSpin true * weight * (edgeSpin true (c v) * tails true) +
    vertexSpin false * weight * (edgeSpin false (c v) * tails false) =
    (vertexSpin true * weight * tails true + vertexSpin false * weight * tails false) +
    weight * (edgeSpin (c v) (c v) *
      (edges.map fun e => edgeSpin (c (mergeVertex v e.1)) (c (mergeVertex v e.2))).prod)
  simp_rw [merge]
  change _ = _ + weight * (edgeSpin (c v) (c v) * tails (c v))
  cases h : c v
  · try rw [h]
    generalize tails true = A
    generalize tails false = B
    generalize weight = W
    change (2 * W * (1 * A) + 5 * W * (3 * B) : ZMod 7) =
      (2 * W * A + 5 * W * B) + W * (3 * B)
    have eq : (5 : ZMod 7) * 3 = 5 + 3 := by decide
    calc
      _ = 2 * W * A + (5 * 3) * (W * B) := by ring
      _ = _ := by rw [eq]; ring
  · try rw [h]
    generalize tails true = A
    generalize tails false = B
    generalize weight = W
    change (2 * W * (2 * A) + 5 * W * (1 * B) : ZMod 7) =
      (2 * W * A + 5 * W * B) + W * (2 * A)
    ring

private theorem spin_eliminate (s : ℤˣ) :
    spin s = ∑ c : Slot → Position → Bool, terminalSpin c * hubProduct s c := by
  classical
  unfold spin
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (∑ y : Hub s → Bool, terminalSpin c *
      ∏ p : Hub s, singleHub c p.val (y p)) =
    terminalSpin c * hubProduct s c
  rw [← Finset.mul_sum]
  unfold hubProduct
  rw [← Fintype.prod_sum]
  refine congrArg (terminalSpin c * ·) ?_
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [add_comm]

private theorem hubProduct_reindex (s : ℤˣ) (τ : Equiv.Perm Slot)
    (c : Slot → Position → Bool) :
    hubProduct s (c ∘ τ) = hubProduct (s * Equiv.Perm.sign τ) c := by
  let e : Hub s ≃ Hub (s * Equiv.Perm.sign τ) :=
    { toFun := fun p => ⟨p.val * τ⁻¹, by simp [p.property]⟩
      invFun := fun p => ⟨p.val * τ, by
        rw [Equiv.Perm.sign_mul, p.property]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]⟩
      left_inv := by intro p; apply Subtype.ext; simp [mul_assoc]
      right_inv := by intro p; apply Subtype.ext; simp [mul_assoc] }
  unfold hubProduct
  apply Fintype.prod_equiv e _ _
  intro p
  have h (b : Bool) : singleHub (c ∘ τ) p.val b = singleHub c (e p).val b := by
    unfold singleHub
    apply congrArg (vertexSpin b * ·)
    apply Fintype.prod_equiv τ _ _
    intro i
    show (∏ a ∈ neighbors (p.val i), edgeSpin (c (τ i) a) b) =
      ∏ a ∈ neighbors ((p.val * τ⁻¹) (τ i)), edgeSpin (c (τ i) a) b
    simp
  rw [h, h]

private def hubDifference (c : Slot → Position → Bool) : ZMod 7 :=
  hubProduct 1 c - hubProduct (-1) c

private theorem hubDifference_repeat (c : Slot → Position → Bool)
    (i j : Slot) (hne : i ≠ j) (heq : c i = c j) : hubDifference c = 0 := by
  have hcomp : c ∘ Equiv.swap i j = c := by
    funext x
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split
    · subst x; exact heq.symm
    split
    · subst x; exact heq
    rfl
  have h := hubProduct_reindex 1 (Equiv.swap i j) c
  rw [hcomp, Equiv.Perm.sign_swap hne, one_mul] at h
  exact sub_eq_zero.mpr h

private theorem spin_diff (heq : spin 1 = spin (-1)) :
    ∑ c : Slot → Position → Bool, terminalSpin c * hubDifference c = 0 := by
  rw [spin_eliminate, spin_eliminate] at heq
  simpa only [hubDifference, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using heq

private abbrev Row := Fin 8
private def red (r : Row) (a : Position) : Bool := r.val.testBit a.val

private theorem red_bijective : Function.Bijective red := by decide

private abbrev RowSets := {s : Finset Row // s.card = 6}
private def sortedRows (s : RowSets) : Slot → Row := s.val.orderEmbOfFin s.property

private theorem sortedRows_inj (s : RowSets) : Function.Injective (sortedRows s) :=
  (s.val.orderEmbOfFin s.property).injective

private theorem sortedRows_image (s : RowSets) :
    Finset.univ.image (sortedRows s) = s.val := s.val.image_orderEmbOfFin_univ s.property

private noncomputable def groupRows :
    (RowSets × Equiv.Perm Slot) ≃ {f : Slot → Row // Function.Injective f} := by
  classical
  refine Equiv.ofBijective
    (fun ⟨s, p⟩ => ⟨sortedRows s ∘ p, (sortedRows_inj s).comp p.injective⟩) ?_
  constructor
  · rintro ⟨s, p⟩ ⟨t, q⟩ h
    have he := congrArg Subtype.val h
    have image (s : RowSets) (p : Equiv.Perm Slot) :
        Finset.univ.image (sortedRows s ∘ p) = s.val := by
      rw [← Finset.image_image, Finset.image_univ_of_surjective p.surjective, sortedRows_image]
    have hst : s = t := Subtype.ext ((image s p).symm.trans
      ((congrArg (fun g : Slot → Row => Finset.univ.image g) he).trans (image t q)))
    subst t
    congr 1
    exact Equiv.ext fun i => sortedRows_inj s (congrFun he i)
  · intro f
    let t : RowSets :=
      ⟨Finset.univ.image f.val, by simpa using Finset.card_image_of_injective Finset.univ f.property⟩
    let u : Slot → t.val := fun i => ⟨f.val i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hu : Function.Bijective u := by
      refine ⟨fun i j h => f.property (congrArg Subtype.val h), ?_⟩
      intro a
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp a.property
      exact ⟨j, Subtype.ext hj⟩
    let e := t.val.orderIsoOfFin t.property
    refine ⟨(t, (Equiv.ofBijective u hu).trans e.toEquiv.symm), Subtype.ext ?_⟩
    funext i
    show ↑(e (e.symm (u i))) = f.val i
    simp [u]

private def onRows (f : Slot → Row) : Slot → Position → Bool := fun i => red (f i)

private def parityWeight (p : Equiv.Perm Slot) : ZMod 7 :=
  if Equiv.Perm.sign p = 1 then 1 else -1

private theorem hubDifference_permute (c : Slot → Position → Bool)
    (p : Equiv.Perm Slot) :
    hubDifference (c ∘ p) = parityWeight p * hubDifference c := by
  unfold hubDifference parityWeight
  rw [hubProduct_reindex, hubProduct_reindex]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp
  · simp [hp]
  · simp [hp, neg_sub]

private def compactTerm (s : RowSets) : ZMod 7 :=
  let c := onRows (sortedRows s)
  (∑ p : Equiv.Perm Slot, parityWeight p * terminalSpin (c ∘ p)) * hubDifference c

private theorem sum_subtype_zero {α : Type} [Fintype α] (P : α → Prop)
    [DecidablePred P] [Fintype (Subtype P)] (f : α → ZMod 7)
    (hf : ∀ a, ¬P a → f a = 0) :
    (∑ a : Subtype P, f a.val) = ∑ a : α, f a := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun a => by simp) f, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a
  · simp [h]
  · simp [h, hf a h]

set_option maxHeartbeats 1000000 in
private theorem compact (heq : spin 1 = spin (-1)) :
    ∑ s : RowSets, compactTerm s = 0 := by
  have h := spin_diff heq
  let reindex : (Slot → Row) ≃ (Slot → Position → Bool) :=
    Equiv.piCongrRight (fun _ => Equiv.ofBijective red red_bijective)
  have hre : (∑ f : Slot → Row, terminalSpin (onRows f) * hubDifference (onRows f)) = 0 :=
    (Fintype.sum_equiv reindex
      (fun f => terminalSpin (onRows f) * hubDifference (onRows f))
      (fun c => terminalSpin c * hubDifference c) (fun _ => rfl)).trans h
  have hf (f : Slot → Row) (hn : ¬ Function.Injective f) : hubDifference (onRows f) = 0 := by
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨a, b, hab, hn⟩ := hn
    exact hubDifference_repeat (onRows f) a b hn (congrArg red hab)
  have hinj :
      (∑ f : {f : Slot → Row // Function.Injective f},
        terminalSpin (onRows f.val) * hubDifference (onRows f.val)) = 0 := by
    refine (sum_subtype_zero (fun f : Slot → Row => Function.Injective f)
      (fun f => terminalSpin (onRows f) * hubDifference (onRows f)) ?_).trans hre
    intro x hx
    rw [hf x hx, mul_zero]
  have hsum := (Fintype.sum_equiv groupRows
    (fun sp => terminalSpin (onRows (sortedRows sp.1) ∘ sp.2) *
      hubDifference (onRows (sortedRows sp.1) ∘ sp.2))
    (fun f => terminalSpin (onRows f.val) * hubDifference (onRows f.val))
    (fun _ => rfl)).trans hinj
  rw [Fintype.sum_prod_type] at hsum
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  intro s _
  unfold compactTerm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  let c := onRows (sortedRows s)
  let A := parityWeight p
  let B := terminalSpin (c ∘ p)
  let C := hubDifference c
  change (A * B) * C = B * hubDifference (c ∘ p)
  calc
    (A * B) * C = B * (A * C) := by rw [mul_comm A B, mul_assoc]
    _ = B * hubDifference (c ∘ p) := congrArg (B * ·) (hubDifference_permute c p).symm

private def permList : List (Equiv.Perm Slot) := permsOfList (List.finRange 6)

private theorem permList_nodup : permList.Nodup :=
  nodup_permsOfList (by decide)

private theorem permList_univ : permList.toFinset = Finset.univ := by
  ext p
  simp [permList, mem_permsOfList_iff, List.mem_finRange]

private theorem sum_permList (f : Equiv.Perm Slot → ZMod 7) :
    ∑ p, f p = (permList.map f).sum := by
  rw [← permList_univ, List.sum_toFinset _ permList_nodup]

private theorem product_permList (f : Equiv.Perm Slot → ZMod 7) :
    ∏ p, f p = (permList.map f).prod := by
  rw [← permList_univ, List.prod_toFinset _ permList_nodup]

private theorem hubProduct_list (s : ℤˣ) (c : Slot → Position → Bool) :
    hubProduct s c = (permList.map fun p =>
      if Equiv.Perm.sign p = s then singleHub c p false + singleHub c p true else 1).prod := by
  unfold hubProduct
  rw [← Finset.prod_subtype (p := fun p : Equiv.Perm Slot => Equiv.Perm.sign p = s)
    (Finset.univ.filter (fun p : Equiv.Perm Slot => Equiv.Perm.sign p = s))
    (fun p => by simp) (fun p => singleHub c p false + singleHub c p true),
    Finset.prod_filter, product_permList]

private def rowList (s : RowSets) : List Row :=
  (List.finRange 8).filter (fun r => decide (r ∈ s.val))

private theorem rowList_eq_sort (s : RowSets) : rowList s = s.val.sort := by
  have hs : (rowList s).toFinset = s.val := by ext r; simp [rowList]
  have hn : (rowList s).Nodup := (List.nodup_finRange 8).filter _
  have hp : (rowList s).Pairwise (· ≤ ·) := (List.pairwise_le_finRange 8).filter _
  have eqSorted := ((List.toFinset_sort (· ≤ ·) hn).mpr hp).symm
  rw [hs] at eqSorted
  convert eqSorted using 1

private def rowFast (s : RowSets) (i : Slot) : Row := (rowList s)[i.val]?.getD 0

private theorem rowFast_eq (s : RowSets) (i : Slot) : rowFast s i = sortedRows s i := by
  rw [rowFast, rowList_eq_sort, sortedRows, Finset.orderEmbOfFin_apply]
  rw [List.getElem?_eq_getElem (by rw [Finset.length_sort, s.property]; exact i.isLt)]
  rfl

private def localTerm (i : Slot) (r : Row) : ZMod 7 :=
  (∏ a : Position, vertexSpin (red r a)) *
    ∏ e ∈ decoration i, edgeSpin (red r e.1) (red r e.2)

private def localHub (i : Slot) (r : Row) (b : Bool) : ZMod 7 :=
  ∏ a ∈ neighbors i, edgeSpin (red r a) b

private def localTermTable (i : Slot) (r : Row) : Nat :=
  let table : List (List Nat) := [[6,1,1,6,1,6,6,1],[4,1,1,5,3,6,6,2],[4,1,3,6,1,5,6,2],
    [4,3,1,6,1,6,5,2],[5,1,3,5,3,5,6,4],[1,3,3,5,3,5,5,1]]
  (table[i.val]!)[r.val]!

private def localHubTable (i : Slot) (r : Row) (b : Bool) : Nat :=
  let m := ([0,1,2,3,4,7] : List Nat)[i.val]! &&& r.val
  let k := ([0,1,1,2,1,2,2,3] : List Nat)[m]!
  let n := ([0,1,1,2,1,3] : List Nat)[i.val]!
  if b then 2^k % 7 else 3^(n-k) % 7

private theorem localTermTable_eq (i : Slot) (r : Row) :
    localTerm i r = (localTermTable i r : ZMod 7) := by
  fin_cases i <;> fin_cases r <;>
    simp (disch := decide) [localTerm, decoration, Fin.prod_univ_succ] <;> decide +kernel

private theorem localHubTable_eq (i : Slot) (r : Row) (b : Bool) :
    localHub i r b = (localHubTable i r b : ZMod 7) := by
  fin_cases i <;> fin_cases r <;> cases b <;>
    simp (disch := decide) [localHub, neighbors] <;> decide +kernel

private def slotList := List.finRange 6

private theorem slotList_univ : slotList.toFinset = Finset.univ := by
  ext i; simp [slotList]

private theorem product_slotList (f : Slot → ZMod 7) :
    ∏ i, f i = (slotList.map f).prod := by
  rw [← slotList_univ]
  exact List.prod_toFinset _ (List.nodup_finRange 6)

private def calcSign (p : Equiv.Perm Slot) : ℤˣ := Equiv.Perm.signAux2 slotList p

private theorem calcSign_eq (p : Equiv.Perm Slot) :
    calcSign p = Equiv.Perm.sign p := by
  unfold calcSign Equiv.Perm.sign
  rfl

private def fastTerm (s : RowSets) : ZMod 7 :=
  let t (p : Equiv.Perm Slot) :=
    (slotList.map fun i => (localTermTable i (rowFast s (p i)) : ZMod 7)).prod
  let u (p : Equiv.Perm Slot) (b : Bool) :=
    (slotList.map fun i => (localHubTable (p i) (rowFast s i) b : ZMod 7)).prod
  let H (z : ℤˣ) := (permList.map fun p =>
    if calcSign p = z then 5 * u p false + 2 * u p true else 1).prod
  (permList.map fun p => (if calcSign p = 1 then 1 else -1) * t p).sum * (H 1 - H (-1))

private theorem fastTerm_eq (s : RowSets) : fastTerm s = compactTerm s := by
  have ht (p : Equiv.Perm Slot) :
      (slotList.map fun i => (localTermTable i (rowFast s (p i)) : ZMod 7)).prod =
        terminalSpin (onRows (sortedRows s) ∘ p) := by
    rw [terminalSpin, product_slotList]
    congr 1
    apply List.map_congr_left
    intro i _
    change (localTermTable i (rowFast s (p i)) : ZMod 7) = localTerm i (sortedRows s (p i))
    rw [rowFast_eq, localTermTable_eq]
  have hu (p : Equiv.Perm Slot) (b : Bool) :
      (slotList.map fun i => (localHubTable (p i) (rowFast s i) b : ZMod 7)).prod =
        ∏ i, ∏ a ∈ neighbors (p i), edgeSpin (onRows (sortedRows s) i a) b := by
    rw [product_slotList]
    congr 1
    apply List.map_congr_left
    intro i _
    change (localHubTable (p i) (rowFast s i) b : ZMod 7) = localHub (p i) (sortedRows s i) b
    rw [rowFast_eq, localHubTable_eq]
  simp only [fastTerm, compactTerm, hubDifference, sum_permList, hubProduct_list,
    calcSign_eq, parityWeight, ht, hu, singleHub, vertexSpin, Bool.false_eq_true,
    ite_false, ite_true]

private def mulMod (xs : List Nat) := xs.foldl (fun acc x => (acc * x) % 7) 1
private def addMod (xs : List Nat) := xs.foldl (fun acc x => (acc + x) % 7) 0

private theorem cast_mulMod (xs : List Nat) :
    (mulMod xs : ZMod 7) = (xs.map (fun x : Nat => (x : ZMod 7))).prod := by
  have go (l : List Nat) (a : Nat) :
      ((l.foldl (fun acc x => (acc * x) % 7) a : Nat) : ZMod 7) =
        (a : ZMod 7) * (l.map (fun x : Nat => (x : ZMod 7))).prod := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih => simp [ih, ZMod.natCast_mod, mul_assoc]
  simpa [mulMod] using go xs 1

private theorem cast_addMod (xs : List Nat) :
    (addMod xs : ZMod 7) = (xs.map (fun x : Nat => (x : ZMod 7))).sum := by
  have go (l : List Nat) (a : Nat) :
      ((l.foldl (fun acc x => (acc + x) % 7) a : Nat) : ZMod 7) =
        (a : ZMod 7) + (l.map (fun x : Nat => (x : ZMod 7))).sum := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih => simp [ih, ZMod.natCast_mod, add_assoc]
  simpa [addMod] using go xs 0

private def fastNat (s : RowSets) : Nat :=
  let t (p : Equiv.Perm Slot) := mulMod (slotList.map fun i => localTermTable i (rowFast s (p i)))
  let u (p : Equiv.Perm Slot) (b : Bool) :=
    mulMod (slotList.map fun i => localHubTable (p i) (rowFast s i) b)
  let H (z : ℤˣ) := mulMod (permList.map fun p =>
    if calcSign p = z then (5 * u p false + 2 * u p true) % 7 else 1)
  (addMod (permList.map fun p => (if calcSign p = 1 then 1 else 6) * t p) *
    (H 1 + 6 * H (-1))) % 7

private theorem fastNat_eq (s : RowSets) : (fastNat s : ZMod 7) = fastTerm s := by
  have negsix : ((6 : Nat) : ZMod 7) = -1 := by decide
  have signs (p : Equiv.Perm Slot) :
      ((if calcSign p = 1 then (1 : Nat) else 6 : Nat) : ZMod 7) =
      (if calcSign p = 1 then 1 else -1) := by
    split <;> simp_all
  have hubs (z : ℤˣ) (p : Equiv.Perm Slot) :
      ((if calcSign p = z then
        (5 * mulMod (slotList.map fun i => localHubTable (p i) (rowFast s i) false) +
         2 * mulMod (slotList.map fun i => localHubTable (p i) (rowFast s i) true)) % 7
         else 1 : Nat) : ZMod 7) =
      if calcSign p = z then
        5 * (slotList.map fun i => (localHubTable (p i) (rowFast s i) false : ZMod 7)).prod +
        2 * (slotList.map fun i => (localHubTable (p i) (rowFast s i) true : ZMod 7)).prod
        else 1 := by
    split <;> simp [ZMod.natCast_mod, cast_mulMod, List.map_map, Function.comp_def]
  simp only [fastNat, fastTerm, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
    cast_mulMod, cast_addMod, List.map_map, Function.comp_def, signs, hubs, negsix,
    neg_one_mul, sub_eq_add_neg]

private theorem sum_dite_subtype {α : Type} [Fintype α] (P : α → Prop)
    [DecidablePred P] [subtypeFinite : Fintype (Subtype P)] (t : Finset α)
    (mem : ∀ a, a ∈ t ↔ P a) (f : Subtype P → ZMod 7) :
    (∑ s : Subtype P, f s) = ∑ a ∈ t, if h : P a then f ⟨a,h⟩ else 0 := by
  let g (a : α) : ZMod 7 := if h : P a then f ⟨a,h⟩ else 0
  change _ = ∑ a ∈ t, g a
  refine Eq.trans ?_ (Finset.sum_subtype (F := subtypeFinite) t mem g).symm
  apply Finset.sum_congr rfl
  intro i _
  rcases i with ⟨a, ha⟩
  simp [g, ha]


private def casesList : List (Finset Row) := [
  {0, 1, 2, 3, 4, 5},
  {0, 1, 2, 3, 4, 6},
  {0, 1, 2, 3, 4, 7},
  {0, 1, 2, 3, 5, 6},
  {0, 1, 2, 3, 5, 7},
  {0, 1, 2, 3, 6, 7},
  {0, 1, 2, 4, 5, 6},
  {0, 1, 2, 4, 5, 7},
  {0, 1, 2, 4, 6, 7},
  {0, 1, 2, 5, 6, 7},
  {0, 1, 3, 4, 5, 6},
  {0, 1, 3, 4, 5, 7},
  {0, 1, 3, 4, 6, 7},
  {0, 1, 3, 5, 6, 7},
  {0, 1, 4, 5, 6, 7},
  {0, 2, 3, 4, 5, 6},
  {0, 2, 3, 4, 5, 7},
  {0, 2, 3, 4, 6, 7},
  {0, 2, 3, 5, 6, 7},
  {0, 2, 4, 5, 6, 7},
  {0, 3, 4, 5, 6, 7},
  {1, 2, 3, 4, 5, 6},
  {1, 2, 3, 4, 5, 7},
  {1, 2, 3, 4, 6, 7},
  {1, 2, 3, 5, 6, 7},
  {1, 2, 4, 5, 6, 7},
  {1, 3, 4, 5, 6, 7},
  {2, 3, 4, 5, 6, 7}]

private theorem casesList_nodup : casesList.Nodup := by decide +kernel

private theorem casesList_complete :
    casesList.toFinset = (Finset.univ : Finset Row).powersetCard 6 := by decide +kernel

private def evalCase (s : Finset Row) : Nat :=
  if h : s.card = 6 then fastNat ⟨s,h⟩ else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_0 : evalCase {0, 1, 2, 3, 4, 5} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_1 : evalCase {0, 1, 2, 3, 4, 6} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_2 : evalCase {0, 1, 2, 3, 4, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_3 : evalCase {0, 1, 2, 3, 5, 6} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_4 : evalCase {0, 1, 2, 3, 5, 7} = 2 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_5 : evalCase {0, 1, 2, 3, 6, 7} = 2 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_6 : evalCase {0, 1, 2, 4, 5, 6} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_7 : evalCase {0, 1, 2, 4, 5, 7} = 4 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_8 : evalCase {0, 1, 2, 4, 6, 7} = 4 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_9 : evalCase {0, 1, 2, 5, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_10 : evalCase {0, 1, 3, 4, 5, 6} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_11 : evalCase {0, 1, 3, 4, 5, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_12 : evalCase {0, 1, 3, 4, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_13 : evalCase {0, 1, 3, 5, 6, 7} = 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_14 : evalCase {0, 1, 4, 5, 6, 7} = 2 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_15 : evalCase {0, 2, 3, 4, 5, 6} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_16 : evalCase {0, 2, 3, 4, 5, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_17 : evalCase {0, 2, 3, 4, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_18 : evalCase {0, 2, 3, 5, 6, 7} = 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_19 : evalCase {0, 2, 4, 5, 6, 7} = 2 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_20 : evalCase {0, 3, 4, 5, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_21 : evalCase {1, 2, 3, 4, 5, 6} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_22 : evalCase {1, 2, 3, 4, 5, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_23 : evalCase {1, 2, 3, 4, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_24 : evalCase {1, 2, 3, 5, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_25 : evalCase {1, 2, 4, 5, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_26 : evalCase {1, 3, 4, 5, 6, 7} = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evalCase_27 : evalCase {2, 3, 4, 5, 6, 7} = 0 := by decide +kernel

private theorem compactTotal :
    (∑ s : RowSets, compactTerm s) = (4 : ZMod 7) := by
  have reform : (∑ s : RowSets, compactTerm s) = ∑ s : RowSets, fastTerm s :=
    Finset.sum_congr rfl (fun s _ => (fastTerm_eq s).symm)
  rw [reform, sum_dite_subtype (fun s : Finset Row => s.card = 6)
    ((Finset.univ : Finset Row).powersetCard 6)
    (fun _ => Finset.mem_powersetCard_univ) fastTerm, ← casesList_complete]
  have h (s : Finset Row) : (if h : s.card = 6 then fastTerm ⟨s,h⟩ else 0) =
      (evalCase s : ZMod 7) := by
    unfold evalCase
    split <;> rename_i hs
    · exact (fastNat_eq ⟨s, hs⟩).symm
    · exact (Nat.cast_zero : ((0 : Nat) : ZMod 7) = 0).symm
  simp only [h]
  rw [List.sum_toFinset _ casesList_nodup]
  simp only [casesList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    evalCase_0, evalCase_1, evalCase_2, evalCase_3, evalCase_4, evalCase_5, evalCase_6, evalCase_7, evalCase_8, evalCase_9, evalCase_10, evalCase_11, evalCase_12, evalCase_13, evalCase_14, evalCase_15, evalCase_16, evalCase_17, evalCase_18, evalCase_19, evalCase_20, evalCase_21, evalCase_22, evalCase_23, evalCase_24, evalCase_25, evalCase_26, evalCase_27]
  decide

/-- The full Tutte coloring sums coincide and the loopy specialization separates the pair. -/
theorem parity_counterexample :
    (∀ (Color R : Type) [Fintype Color] [DecidableEq Color] [CommSemiring R]
      (w : Color → R) (y : R), tutte 1 w y = tutte (-1) w y) ∧
    spin 1 ≠ spin (-1) := by
  refine ⟨fun _ _ _ _ _ => tutte_even_eq_odd, ?_⟩
  intro h
  exact (by decide : (4 : ZMod 7) ≠ 0) (compactTotal.symm.trans (compact h))

end KNSV

#print axioms KNSV.parity_counterexample
#print axioms KNSV.spinGraph_contract
