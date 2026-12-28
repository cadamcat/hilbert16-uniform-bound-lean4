import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayExpansion
import Hilbert16.CleanRoom.Calculus.ArrayExpansionInverse
import Hilbert16.CleanRoom.Calculus.ArrayExpansionRules
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayLeading
import Hilbert16.CleanRoom.Calculus.ArrayPairs
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ChartRing
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetExpansion
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The transitions of the re-expanded raw functions

One node of a family of points on two adjacent sheets of a regular square: readings of the old atlases at the two
depths, the differentiated transitions of the old raw functions at the inner sheet, order zero of their children on the
segments between the sheets, and the equations of the two sheets. Then the re-expanded raw functions of the inner
depth, read on the inner sheet, have the transition with the re-expanded raw functions of the next depth, read on the
outer sheet, with all derivatives in the inputs and every order.
Source: `04-calculus.tex:95–109,494–537,1005–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean sign : Bool) (j : Fin m)
  {I T : Type} [SemilatticeSup T] [OrderBot T] (H : T → Filter I) (Λ : I → ℝ) (X : I → ComplexSpace (n + k))

/-- A family at one node of the re-expansion. Source: `04-calculus.tex:95–109,494–537,978–1017`. -/
structure NodeFamily where
  sheets : SheetPair H Λ X (unknownCoordinate n k (q := q))
  here : I → Reading (sourceAtlas symbols A) sign j.castSucc
  next : I → Reading (sourceAtlas symbols A) sign j.succ
  /-- The step between the sheets has at most the order of the first increment. -/
  low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), sheets.gain ≤ g
  /-- The old raw functions of the next depth, on the segments between the sheets. -/
  tube : ∀ s ν, Source.At (j.val + 1) s → ν ∈ reachable (sourceAtlas symbols A s).tree sign (j.val + 1) ∩ sourceLabels clean s →
    sheets.Tube fun i => Reading.value s (prefixOf j.succ ν) (next i)
  /-- The old transitions at the inner sheet. The negative children of the equations and of the symbol of this node at
  the zero prefix have every order. -/
  transition : ∀ s ν, Source.At (j.val + 1) s → ν ∈ reachable (sourceAtlas symbols A s).tree sign j.val ∩ sourceLabels clean s →
    ∀ B, ∃ G : Finset ℝ,
      (∀ a < B, ν + unit j a ∈ reachable (sourceAtlas symbols A s).tree sign (j.val + 1) ∩ sourceLabels clean s → a ∈ G) ∧
      (∀ a ∈ G, ν + unit j a ∈ reachable (sourceAtlas symbols A s).tree sign (j.val + 1) ∩ sourceLabels clean s) ∧
      Order H Λ (fun i => sheets.inner i (X i)) B fun i x => Reading.value s (prefixOf j.castSucc ν) (here i) x -
        ∑ a ∈ G, Complex.exp (-(a : ℂ) * sheets.rate i x) * Reading.value s (prefixOf j.succ (ν + unit j a)) (next i) x
  /-- The symbol of this node is the logarithmic derivative of its extracted monomial. -/
  rate : ∀ l, ∀ᶠ i in H ⊥, ∀ᶠ x in 𝓝 (sheets.inner i (X i)), wirt (unknownCoordinate n k l) (sheets.rate i) x =
    -((1 / 2) * (Reading.value (.symbol j l false) 0 (here i) x -
      Complex.I * Reading.value (.symbol j l true) 0 (here i) x))
  inner_equation : ∀ᶠ i in H ⊥, ∀ r, ∀ᶠ y in 𝓝 (X i),
    Reading.value (.equation r) 0 (here i) (sheets.inner i y) = 0
  outer_equation : ∀ᶠ i in H ⊥, ∀ r, ∀ᶠ y in 𝓝 (X i),
    Reading.value (.equation r) 0 (next i) (sheets.outer i y) = 0
  inner_regular : ∃ c > 0, ∀ᶠ i in H ⊥, c ≤ ‖zeroJacobian symbols A sign j.castSucc (here i) (sheets.inner i (X i))‖
  outer_regular : ∃ c > 0, ∀ᶠ p in segments (H ⊥),
    c ≤ ‖zeroJacobian symbols A sign j.succ (next p.1) (segmentPoint sheets.outer (unknownCoordinate n k) sheets.step p.1 p.2 (X p.1))‖

/-! ### Pairs of expanded arrays -/

section Pairs

variable {E : Type*} [CommRing E]

/-- The pairs of an array and its expansion form a ring. Source: `04-calculus.tex:291–313`. -/
def expansionRing (Q : ScaleRing E) (p : Fin m) : Subring (CoefficientArray m E × CoefficientArray m E) where
  carrier := {X | Expands Q p X.1 X.2}
  zero_mem' := zero_expands
  one_mem' := by
    have := const_expands (Q := Q) (p := p) Q.one_mem
    rwa [_root_.map_one] at this
  add_mem' h k := Expands.add h k
  neg_mem' h := Expands.neg h
  mul_mem' h k := Expands.mul h k

theorem Expands.half {Q : ScaleRing E} {p : Fin m} {X X' Y Y' : CoefficientArray m E} (h : Expands Q p X X')
    (k : Expands Q p Y Y') (a c : ℂ) :
    Expands Q p (CoefficientArray.constantHom m E (Q.scalar a) * (X - CoefficientArray.constantHom m E (Q.scalar c) * Y))
      (CoefficientArray.constantHom m E (Q.scalar a) * (X' - CoefficientArray.constantHom m E (Q.scalar c) * Y')) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (const_expands (Q.scalar_mem a)).mul (h.add ((const_expands (Q.scalar_mem c)).mul k).neg)

/-- The leading coefficient of an array has order zero when its expansion is nonnegative. -/
theorem Expands.leading_order {Q : ScaleRing E} {p : Fin m} {X X' : CoefficientArray m E} (h : Expands Q p X X')
    (positive : Nonneg X') : X.coeff 0 ∈ Q.order 0 := by
  obtain ⟨G, hG⟩ := eventually_atTop.mp (h.series 0 (cut_zero _) 0)
  have := (Q.order 0).add_mem (hG G le_rfl) ((Q.order 0).sum_mem (t := G)
    (f := fun a => Q.symbol a * X'.coeff (0 + unit p a)) fun a _ => ?_)
  · rwa [sub_add_cancel] at this
  · by_cases z : X'.coeff (0 + unit p a) = 0
    · rw [z, mul_zero]
      exact (Q.order 0).zero_mem
    · have := positive _ z
      rw [zero_add] at this
      exact Q.symbol_mul_mem_of_le (h.bounded _) (unit_nonneg this)

end Pairs

/-! ### Functions along a family of readings -/

section Along

variable {N : ℕ} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b} {sign : Bool} {p : Fin (m + 1)}

/-- The values along a family of readings. -/
def along (r : I → Reading At sign p) : Readings At sign p →+* (I → ComplexSpace (N + k) → ℂ) where
  toFun f i := f (r i)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Along

section Rules

variable (p : Fin (m + 1)) (r : I → Reading (sourceAtlas symbols A) sign p)

/-- The formal derivatives along a family of readings. -/
theorem along_D (l : Fin q) (Y : CoefficientArray m (Readings (sourceAtlas symbols A) sign p)) :
    arrayMap m (along r) ((openRules symbols A sign p).D l Y) =
      mapArray (fun f i => wirt (unknownCoordinate n k l) (f i)) (funext fun _ => wirt_zero _) (arrayMap m (along r) Y) +
        ∑ i, weightArray (constantFn I _) i (arrayMap m (along r) Y) *
          arrayMap m (along r) ((openRules symbols A sign p).symbol i l) := by
  rw [ArrayRules.D, _root_.map_add, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [_root_.map_mul, arrayMap_weight (along r) _ (constantFn I _) (fun _ => rfl)]

theorem along_jet (w : List (Fin q)) (f : Readings (sourceAtlas symbols A) sign p) (i : I) :
    along r ((rawRules symbols A sign p).coefficientJet w f) i = wirtJet (unknownCoordinate n k) w (along r f i) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change wirt _ (along r ((rawRules symbols A sign p).coefficientJet w f) i) = _
    rw [ih]
    rfl

end Rules

variable {symbols A clean sign j H Λ X}

namespace NodeFamily

variable (Φ : NodeFamily symbols A clean sign j H Λ X)

/-- An array over the raw functions of the inner depth along the family. -/
abbrev atHere : CoefficientArray m (Readings (sourceAtlas symbols A) sign j.castSucc) →+*
    CoefficientArray m (I → ComplexSpace ((n + q) + k) → ℂ) := arrayMap m (along Φ.here)

/-- An array over the raw functions of the next depth along the family. -/
abbrev atNext : CoefficientArray m (Readings (sourceAtlas symbols A) sign j.succ) →+*
    CoefficientArray m (I → ComplexSpace ((n + q) + k) → ℂ) := arrayMap m (along Φ.next)

/-- The pairs of arrays at the two depths which expand along the family. Source: `04-calculus.tex:291–313`. -/
def pairs : Subring (CoefficientArray m (Readings (sourceAtlas symbols A) sign j.castSucc) ×
    CoefficientArray m (Readings (sourceAtlas symbols A) sign j.succ)) :=
  (expansionRing Φ.sheets.innerRing j).comap (Φ.atHere.prodMap Φ.atNext)

theorem mem_pairs {Y Y'} : (Y, Y') ∈ Φ.pairs ↔ Expands Φ.sheets.innerRing j (Φ.atHere Y) (Φ.atNext Y') := Iff.rfl

/-- A label of a source at the next depth has its part at this depth among the labels. -/
theorem labels_parent {s : Source m q} (hs : Source.At (j.val + 1) s) {ν : FlagExponent m} (hν : cut j.val ν = ν) {a : ℝ}
    (h : ν + unit j a ∈ sourceLabels clean s) : ν ∈ sourceLabels clean s := by
  cases s with
  | main =>
    cases clean with
    | false => trivial
    | true =>
      have := cut_monotone j.val (show 0 ≤ ν + unit j a from h)
      rwa [cut_zero, cut_add, hν, cut_unit_ge le_rfl, add_zero] at this
  | equation r =>
    have := cut_monotone j.val (show 0 ≤ ν + unit j a from h)
    rwa [cut_zero, cut_add, hν, cut_unit_ge le_rfl, add_zero] at this
  | symbol i l im =>
    have hi : i.val < j.val + 1 := hs
    obtain ⟨h1, h2⟩ := h
    rw [cut_add, cut_unit_ge (by omega), add_zero] at h1
    refine ⟨h1, ?_⟩
    rcases Nat.lt_or_ge i.val j.val with lt | ge
    · rw [coordinates_add, unit_coordinates, ite_eq_right fun e => by rw [e] at lt; exact lt_irrefl _ lt, add_zero] at h2
      exact h2
    · rw [coordinate_of_cut hν ge]

theorem reachable_parent {T : PacketTree m (n + q) (Fin.append b u)} {ν : FlagExponent m} (hν : cut j.val ν = ν) {a : ℝ}
    (h : ν + unit j a ∈ reachable T sign (j.val + 1)) : ν ∈ reachable T sign j.val := by
  refine ⟨hν, fun l hl => ?_⟩
  have same (i : Fin m) (hi : i.val < j.val) : exponentCoordinates m (ν + unit j a) i = exponentCoordinates m ν i := by
    rw [coordinates_add, unit_coordinates, ite_eq_right fun e => by rw [e] at hi; exact lt_irrefl _ hi, add_zero]
  have := h.2 l (by omega)
  rw [same l hl] at this
  convert this using 1
  exact congrArg _ (funext fun i => (same ⟨i.val, i.isLt.trans l.isLt⟩ (i.isLt.trans hl)).symm)

/-- The raw functions of a source expand. Source: `04-calculus.tex:95–109,494–537`. -/
theorem raw_expands {s : Source m q} (hs : Source.At (j.val + 1) s) :
    (rawArray (sourceAtlas symbols A) sign j.castSucc s (sourceLabels clean s),
      rawArray (sourceAtlas symbols A) sign j.succ s (sourceLabels clean s)) ∈ Φ.pairs := by
  classical
  rw [mem_pairs]
  have value {ν : FlagExponent m} (h : ν ∈ reachable (sourceAtlas symbols A s).tree sign (j.val + 1) ∩ sourceLabels clean s) :
      (Φ.atNext (rawArray (sourceAtlas symbols A) sign j.succ s (sourceLabels clean s))).coeff ν =
        fun i => Reading.value s (prefixOf j.succ ν) (Φ.next i) := by
    rw [arrayMap_coeff, rawArray_of_mem h]
    rfl
  have absent {ν : FlagExponent m} (h : ν ∉ reachable (sourceAtlas symbols A s).tree sign (j.val + 1) ∩ sourceLabels clean s) :
      (Φ.atNext (rawArray (sourceAtlas symbols A) sign j.succ s (sourceLabels clean s))).coeff ν = 0 := by
    rw [arrayMap_coeff, rawArray_of_notMem h, _root_.map_zero]
  have bounded (μ : FlagExponent m) :
      (Φ.atNext (rawArray (sourceAtlas symbols A) sign j.succ s (sourceLabels clean s))).coeff μ ∈ Φ.sheets.innerRing.order 0 := by
    by_cases h : μ ∈ reachable (sourceAtlas symbols A s).tree sign (j.val + 1) ∩ sourceLabels clean s
    · rw [value h]
      exact (Φ.tube s μ hs h).inner_order
    · rw [absent h]
      exact (Φ.sheets.innerRing.order 0).zero_mem
  refine Expands.of_finite (fun ν hν => ?_) (fun ν hν => ?_) bounded fun ν hν B => ?_
  · refine rawArray_depth (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) s (sourceLabels clean s) ν fun z => hν ?_
    rw [arrayMap_coeff, z, _root_.map_zero]
  · refine rawArray_depth (At := sourceAtlas symbols A) (sign := sign) (p := j.succ) s (sourceLabels clean s) ν fun z => hν ?_
    rw [arrayMap_coeff, z, _root_.map_zero]
  by_cases h : ν ∈ reachable (sourceAtlas symbols A s).tree sign j.val ∩ sourceLabels clean s
  · obtain ⟨G, all, sub, near⟩ := Φ.transition s ν hs h B
    refine ⟨G, fun a lt nz => all a lt (by
      by_contra out
      exact nz (absent out)), near.same fun i x => ?_⟩
    have here : (Φ.atHere (rawArray (sourceAtlas symbols A) sign j.castSucc s (sourceLabels clean s))).coeff ν =
        fun i => Reading.value s (prefixOf j.castSucc ν) (Φ.here i) := by
      rw [arrayMap_coeff, rawArray_of_mem h]
      rfl
    have first : (∑ a ∈ G, Φ.sheets.innerRing.symbol a *
        (Φ.atNext (rawArray (sourceAtlas symbols A) sign j.succ s (sourceLabels clean s))).coeff (ν + unit j a)) i x =
          ∑ a ∈ G, Complex.exp (-(a : ℂ) * Φ.sheets.rate i x) *
            Reading.value s (prefixOf j.succ (ν + unit j a)) (Φ.next i) x := by
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [value (sub a ha)]
      rfl
    rw [here]
    simp only [Pi.sub_apply]
    rw [first]
  · have none (a : ℝ) : (Φ.atNext (rawArray (sourceAtlas symbols A) sign j.succ s (sourceLabels clean s))).coeff (ν + unit j a) = 0 :=
      absent fun h' => h ⟨reachable_parent hν h'.1, labels_parent hs hν h'.2⟩
    refine ⟨∅, fun a _ nz => (nz (none a)).elim, ?_⟩
    rw [arrayMap_coeff, rawArray_of_notMem h, _root_.map_zero, Finset.sum_empty, sub_zero]
    exact (Φ.sheets.innerRing.order B).zero_mem

/-- The logarithmic derivative of the extracted monomial. -/
def symbolRate (l : Fin q) : I → ComplexSpace ((n + q) + k) → ℂ := fun i x =>
  (1 / 2) * (Reading.value (.symbol j l false) 0 (Φ.here i) x - Complex.I * Reading.value (.symbol j l true) 0 (Φ.here i) x)

/-- The complex derivative in an unknown as a derivation of the filtered ring. -/
def derivation (l : Fin q) : ScaleDeriv Φ.sheets.innerRing :=
  chartDeriv Φ.sheets.stages Φ.sheets.rate Φ.sheets.rate_tame Φ.sheets.rate_value (unknownCoordinate n k l) (Φ.symbolRate l)
    (Φ.rate l)

/-- The symbol of an earlier node expands. -/
theorem symbol_expands {i : Fin m} (hi : i.val < j.val) (l : Fin q) :
    ((openRules symbols A sign j.castSucc).symbol i l, (openRules symbols A sign j.succ).symbol i l) ∈ Φ.pairs := by
  rw [mem_pairs, openRules_symbol symbols A sign j.castSucc hi, openRules_symbol symbols A sign j.succ (Nat.lt_succ_of_lt hi)]
  have h (im : Bool) := Φ.raw_expands (s := .symbol i l im) (Nat.lt_succ_of_lt hi)
  have := Expands.half (h false) (h true) (1 / 2) Complex.I
  simp only [_root_.map_mul, _root_.map_sub, arrayMap_const]
  exact this

/-- The logarithmic derivative of the monomial of this node expands in the symbol of the node. -/
theorem rate_expands (l : Fin q) : Expands Φ.sheets.innerRing j
    (CoefficientArray.constantHom m _ (Φ.symbolRate l)) (Φ.atNext ((openRules symbols A sign j.succ).symbol j l)) := by
  have h (im : Bool) := Φ.raw_expands (s := .symbol j l im) (Nat.lt_succ_self j.val)
  have e (im : Bool) : Φ.atHere (rawArray (sourceAtlas symbols A) sign j.castSucc (.symbol j l im) (firstExponents j)) =
      CoefficientArray.constantHom m _ fun i => Reading.value (.symbol j l im) 0 (Φ.here i) := by
    rw [← monomial_zero_eq]
    refine CoefficientArray.ext (funext fun ν => ?_)
    rw [arrayMap_coeff]
    by_cases z : ν = 0
    · subst z
      rw [monomial_self, rawArray_of_mem ⟨zero_reached _ _ _, (firstExponents j).zero_mem⟩, prefixOf_zero]
      rfl
    · rw [monomial_ne _ z, rawArray_of_notMem fun h => z ?_, _root_.map_zero]
      have h1 : cut j.val ν = ν := h.1.1
      rw [← h1]
      exact h.2.1
  have := Expands.half (h false) (h true) (1 / 2) Complex.I
  rw [openRules_symbol symbols A sign j.succ (Nat.lt_succ_self j.val)]
  simp only [_root_.map_mul, _root_.map_sub, arrayMap_const]
  convert this using 1
  swap
  · rfl
  change _ = CoefficientArray.constantHom m _ _ * (Φ.atHere (rawArray _ _ _ (.symbol j l false) (firstExponents j)) -
    CoefficientArray.constantHom m _ _ * Φ.atHere (rawArray _ _ _ (.symbol j l true) (firstExponents j)))
  rw [e, e, ← _root_.map_mul, ← _root_.map_sub, ← _root_.map_mul]
  rfl

/-- The formal derivatives keep the pairs. Source: `04-calculus.tex:356–402`. -/
theorem pairs_deriv (l : Fin q) {Y Y'} (h : (Y, Y') ∈ Φ.pairs) :
    ((openRules symbols A sign j.castSucc).D l Y, (openRules symbols A sign j.succ).D l Y') ∈ Φ.pairs := by
  rw [mem_pairs, along_D, along_D]
  have first (μ : FlagExponent m) (hμ : (Φ.atNext ((openRules symbols A sign j.succ).symbol j l)).coeff μ ≠ 0) :
      cut j.val μ = 0 ∧ 0 ≤ exponentCoordinates m μ j := by
    refine openRules_first symbols A sign j.succ j l μ fun z => hμ ?_
    rw [arrayMap_coeff, z, _root_.map_zero]
  exact Expands.rule_deriv (Φ.derivation l) (Y := fun i => Φ.atHere ((openRules symbols A sign j.castSucc).symbol i l))
    (Y' := fun i => Φ.atNext ((openRules symbols A sign j.succ).symbol i l)) (fun i hi => Φ.symbol_expands hi l)
    (Φ.rate_expands l) first h

theorem pairs_const (c : ℂ) : ((openRules symbols A sign j.castSucc).const c, (openRules symbols A sign j.succ).const c) ∈
    Φ.pairs := by
  rw [mem_pairs, ArrayRules.const, ArrayRules.const, arrayMap_const, arrayMap_const]
  exact const_expands (Φ.sheets.innerRing.scalar_mem c)

theorem pairs_slice {i : Fin m} (hi : i.val < j.val) (a : ℝ) {Y Y'} (h : (Y, Y') ∈ Φ.pairs) :
    (headSlice i a Y, headSlice i a Y') ∈ Φ.pairs := by
  rw [mem_pairs, arrayMap_slice, arrayMap_slice]
  exact Expands.slice hi a h

theorem pairs_linear {i : Fin m} (hi : i.val < j.val) (r l : Fin q) :
    ((openRules symbols A sign j.castSucc).linearPart i r l, (openRules symbols A sign j.succ).linearPart i r l) ∈ Φ.pairs :=
  Φ.pairs_deriv l (Φ.pairs_slice hi 0 (Φ.raw_expands (s := .equation r) trivial))

/-! ### Order zero at the next depth -/

/-- The functions of the next depth of order zero on the segments. -/
def nextTube : Subring (Readings (sourceAtlas symbols A) sign j.succ) := Φ.sheets.tubeRing.comap (along Φ.next)

theorem nextTube_order {f : Readings (sourceAtlas symbols A) sign j.succ} (h : f ∈ Φ.nextTube) :
    along Φ.next f ∈ Φ.sheets.innerRing.order 0 := SheetPair.Tube.inner_order Φ.sheets h

theorem nextTube_raw {s : Source m q} (hs : Source.At (j.val + 1) s) :
    rawArray (sourceAtlas symbols A) sign j.succ s (sourceLabels clean s) ∈ coefficientSubring m Φ.nextTube :=
  rawArray_coefficient _ fun ν hν => Φ.tube s ν hs hν

theorem nextTube_scalar (c : ℂ) : (fun _ _ => c : Readings (sourceAtlas symbols A) sign j.succ) ∈ Φ.nextTube :=
  Φ.sheets.tube_const c

theorem nextTube_deriv (i : Fin q) (f : Readings (sourceAtlas symbols A) sign j.succ) (h : f ∈ Φ.nextTube) :
    (openRules symbols A sign j.succ).deriv i f ∈ Φ.nextTube := SheetPair.Tube.wirt Φ.sheets h i

theorem nextTube_symbol (i : Fin m) (l : Fin q) :
    (openRules symbols A sign j.succ).symbol i l ∈ coefficientSubring m Φ.nextTube :=
  openRules_symbol_mem symbols A sign j.succ _ (fun c => constantHom_mem_coefficient (Φ.nextTube_scalar c))
    (fun i l im hi => Φ.nextTube_raw (s := .symbol i l im) hi) i l

theorem nextTube_jacobian : zeroJacobian symbols A sign j.succ ∈ Φ.nextTube :=
  det_mem _ fun r l => Φ.nextTube_deriv l _ (Φ.nextTube_raw (s := .equation r) trivial 0)

theorem nextTube_reciprocal : (fun ρ x => (zeroJacobian symbols A sign j.succ ρ x)⁻¹) ∈ Φ.nextTube := by
  obtain ⟨c, c0, low⟩ := Φ.outer_regular
  exact SheetPair.Tube.inv Φ.sheets Φ.nextTube_jacobian c0 low

theorem nextTube_closed (p : ℕ) : Closed (rawRules symbols A sign j.succ) p (coefficientSubring m Φ.nextTube) :=
  closed_coefficient _ Φ.nextTube Φ.nextTube_scalar Φ.nextTube_deriv Φ.nextTube_symbol
    (fun r => Φ.nextTube_raw (s := .equation r) trivial) Φ.nextTube_reciprocal p

/-! ### The inverses -/

/-- A family with an order which does not vanish at the inner sheet has there its pointwise reciprocal. -/
theorem reciprocal_null {f : I → ComplexSpace ((n + q) + k) → ℂ} {t : T} (smooth : ∀ᶠ i in H t, SmoothAt (f i) (Φ.sheets.inner i (X i)))
    (nz : ∀ᶠ i in H ⊥, f i (Φ.sheets.inner i (X i)) ≠ 0) (g : I → ComplexSpace ((n + q) + k) → ℂ) :
    (fun i x => ((f i x)⁻¹ * f i x - 1) * g i x) ∈ Φ.sheets.innerRing.null := by
  refine chart_null _ _ _ _ (t := t) ?_
  filter_upwards [smooth, Φ.sheets.stages.first nz t] with i a b
  filter_upwards [a.continuousAt.eventually_ne b] with x hx
  change ((f i x)⁻¹ * f i x - 1) * g i x = 0
  rw [inv_mul_cancel₀ hx, sub_self, zero_mul]

theorem inner_nonzero {f : I → ComplexSpace ((n + q) + k) → ℂ}
    (h : ∃ c > 0, ∀ᶠ i in H ⊥, c ≤ ‖f i (Φ.sheets.inner i (X i))‖) : ∀ᶠ i in H ⊥, f i (Φ.sheets.inner i (X i)) ≠ 0 := by
  obtain ⟨c, c0, low⟩ := h
  exact low.mono fun i hi z => by
    rw [z, norm_zero] at hi
    exact absurd hi (not_le.mpr c0)

theorem next_regular : ∃ c > 0, ∀ᶠ i in H ⊥, c ≤ ‖along Φ.next (zeroJacobian symbols A sign j.succ) i (Φ.sheets.inner i (X i))‖ := by
  obtain ⟨c, c0, low⟩ := Φ.outer_regular
  exact ⟨c, c0, (eventually_segments.mp low).mono fun i hi => hi 1 ⟨zero_le_one, le_rfl⟩⟩

/-- The product with the inverse is one up to every order. -/
theorem inverse_null {p : Fin (m + 1)} (r : I → Reading (sourceAtlas symbols A) sign p) (i : Fin m)
    {t : T} (smooth : ∀ᶠ i in H t, SmoothAt (along r (zeroJacobian symbols A sign p) i) (Φ.sheets.inner i (X i)))
    (nz : ∀ᶠ i in H ⊥, along r (zeroJacobian symbols A sign p) i (Φ.sheets.inner i (X i)) ≠ 0) (ν : FlagExponent m) :
    (arrayMap m (along r) ((openRules symbols A sign p).linearPart i).det * arrayMap m (along r)
      (arrayReciprocal (fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹) ((openRules symbols A sign p).linearPart i).det) -
        1).coeff ν ∈ Φ.sheets.innerRing.null := by
  have nonneg : Nonneg ((openRules symbols A sign p).linearPart i).det := det_mem _ (rawRules_linear symbols A sign p i)
  rw [← _root_.map_one (arrayMap m (along r)), ← _root_.map_mul, ← _root_.map_sub, mul_arrayReciprocal _ nonneg,
    add_sub_cancel_left, arrayMap_coeff, coeff_const_mul, zeroJacobian_eq, _root_.map_mul]
  exact Φ.reciprocal_null smooth nz _

/-- The inverses of the linear parts at the earlier nodes expand. Source: `04-calculus.tex:1018–1049`. -/
theorem pairs_inverse {i : Fin m} (hi : i.val < j.val) (r l : Fin q) :
    ((rawRules symbols A sign j.castSucc).inverse i r l, (rawRules symbols A sign j.succ).inverse i r l) ∈ Φ.pairs := by
  refine pair_mul Φ.pairs (pair_adjugate Φ.pairs (Φ.pairs_linear hi) r l) ?_
  have det := Φ.mem_pairs.mp (pair_det Φ.pairs (Φ.pairs_linear hi))
  have nonneg (p : Fin (m + 1)) : Nonneg ((openRules symbols A sign p).linearPart i).det :=
    det_mem _ (rawRules_linear symbols A sign p i)
  have depth (p : Fin (m + 1)) (hp : i.val < p.val) :
      ((openRules symbols A sign p).linearPart i).det ∈ supportSubring _ (cutExponents m p.val) :=
    det_mem _ fun r l => D_support _ _ (openRules_depth_symbol symbols A sign p) l
      (slice_depth hp 0 (openRules_depth_equation symbols A sign p r))
  have support {p : Fin (m + 1)} (r : I → Reading (sourceAtlas symbols A) sign p) (M : AddSubmonoid (FlagExponent m))
      {Y : CoefficientArray m (Readings (sourceAtlas symbols A) sign p)} (hY : Y ∈ supportSubring _ M) :
      arrayMap m (along r) Y ∈ supportSubring _ M := fun ν hν => hY ν fun z => hν (by
    rw [arrayMap_coeff, z, _root_.map_zero])
  have order : along Φ.here (zeroJacobian symbols A sign j.castSucc) ∈ Φ.sheets.innerRing.order 0 := by
    have := Expands.leading_order det (support Φ.next _ (nonneg j.succ))
    rwa [arrayMap_coeff, zeroJacobian_eq] at this
  obtain ⟨c, c0, low⟩ := Φ.inner_regular
  obtain ⟨t, smooth⟩ := Order.smooth order
  obtain ⟨t', smooth'⟩ := Order.smooth (Φ.nextTube_order Φ.nextTube_jacobian)
  have nz := Φ.inner_nonzero (f := along Φ.here (zeroJacobian symbols A sign j.castSucc)) ⟨c, c0, low⟩
  refine Φ.mem_pairs.mpr ?_
  refine Expands.inverse det (support Φ.here _ (nonneg j.castSucc)) (support Φ.next _ (nonneg j.succ))
    (support Φ.here _ (arrayReciprocal_support _ _ (depth j.castSucc hi)))
    (support Φ.next _ (arrayReciprocal_support _ _ (depth j.succ (Nat.lt_succ_of_lt hi))))
    (fun μ => Φ.nextTube_order (arrayReciprocal_coefficient Φ.nextTube_reciprocal (det_mem _ fun r l =>
      D_coefficient _ Φ.nextTube Φ.nextTube_scalar Φ.nextTube_deriv Φ.nextTube_symbol l
        (slice_coefficient _ i 0 (Φ.nextTube_raw (s := .equation r) trivial))) μ))
    (Φ.inverse_null Φ.here i smooth nz)
    (Φ.inverse_null Φ.next i smooth' (Φ.inner_nonzero Φ.next_regular))
    (v := along Φ.here fun ρ x => (zeroJacobian symbols A sign j.castSucc ρ x)⁻¹)
    (Order.inv Φ.sheets.stages order c0 low) ?_ fun ν => ?_
  · rw [arrayMap_coeff, zeroJacobian_eq]
    have := Φ.reciprocal_null smooth nz 1
    convert this using 1
    funext i x
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, mul_one]
    rfl
  · rw [arrayMap_coeff, arrayMap_coeff, ← _root_.map_mul, ← _root_.map_mul]
    refine congrArg _ (arrayReciprocal_keep _ ?_ ν)
    rw [zeroJacobian_eq]
    funext ρ x
    simp only [Pi.mul_apply]
    by_cases z : zeroJacobian symbols A sign j.castSucc ρ x = 0
    · rw [z, inv_zero, zero_mul, zero_mul]
    · rw [inv_mul_cancel₀ z, one_mul]

/-- The rules at the two depths keep the pairs up to the node. Source: `04-calculus.tex:1018–1105`. -/
theorem pairs_kept : Kept (rawRules symbols A sign j.castSucc) (rawRules symbols A sign j.succ) j.val Φ.pairs where
  seeds := rfl
  const := Φ.pairs_const
  deriv i _ _ h := Φ.pairs_deriv i h
  slice _ a _ _ hi h := Φ.pairs_slice hi a h
  equation r := Φ.raw_expands (s := .equation r) trivial
  inverse i r l hi := Φ.pairs_inverse hi r l

/-- The re-expanded array of this depth expands in the array of its children.
Source: `04-calculus.tex:1060–1105`. -/
theorem series_expands (ν : FlagExponent m) :
    (seriesArray symbols A clean sign j.castSucc ν, parentArray symbols A clean sign j ν) ∈ Φ.pairs :=
  Φ.pairs_kept.run (exponentCoordinates m ν) 0 j.val (by simp) (Φ.raw_expands (s := .main) trivial)

theorem parent_tube (ν : FlagExponent m) : parentArray symbols A clean sign j ν ∈ coefficientSubring m Φ.nextTube :=
  (Φ.nextTube_closed j.val).run _ 0 j.val (by simp) (Φ.nextTube_raw (s := .main) trivial)

#print axioms series_expands

end NodeFamily

end Hilbert16.CleanRoom.Series
