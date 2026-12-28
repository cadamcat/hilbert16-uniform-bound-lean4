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
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayLeading
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The rules over the raw functions of one depth

A subring of arrays which the coefficient rules keep holds the whole recursion. The arrays of the raw functions of a
depth have this depth, the equations are nonnegative, the symbols start at their node, and the linear parts have the
Jacobian at the zero prefix as leading determinant. The re-expanded raw function of a child is the finite collision
sum of the leading coefficients of the re-expanded array of its parent.
Source: `04-calculus.tex:95–158,356–402,968–977,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

section Generic

variable {m q : ℕ} {R : Type*} [CommRing R]

/-- A subring of arrays which the rules keep up to the node `p`. -/
structure Closed (ρ : ArrayRules m q R) (p : ℕ) (T : Subring (CoefficientArray m R)) : Prop where
  const : ∀ c, ρ.const c ∈ T
  deriv : ∀ i X, X ∈ T → ρ.D i X ∈ T
  slice : ∀ (j : Fin m) a X, j.val < p → X ∈ T → headSlice j a X ∈ T
  equation : ∀ i, ρ.equation i ∈ T
  inverse : ∀ (j : Fin m) r l, j.val < p → ρ.inverse j r l ∈ T

theorem Closed.kept {ρ : ArrayRules m q R} {p : ℕ} {T : Subring (CoefficientArray m R)} (h : Closed ρ p T) :
    Kept ρ ρ p (T.prod ⊤) where
  seeds := rfl
  const c := ⟨h.const c, trivial⟩
  deriv i X X' hX := ⟨h.deriv i X hX.1, trivial⟩
  slice j a X X' hj hX := ⟨h.slice j a X hj hX.1, trivial⟩
  equation i := ⟨h.equation i, trivial⟩
  inverse j r l hj := ⟨h.inverse j r l hj, trivial⟩

theorem Closed.run {ρ : ArrayRules m q R} {p : ℕ} {T : Subring (CoefficientArray m R)} (h : Closed ρ p T) (ν : Space m)
    (s n : ℕ) (le : s + n ≤ p) {X : CoefficientArray m R} (hX : X ∈ T) : ρ.run ν s n X ∈ T :=
  (h.kept.run ν s n le (X := X) (X' := X) ⟨hX, trivial⟩).1

theorem weight_support (M : AddSubmonoid (FlagExponent m)) (s : ℂ →+* R) (j : Fin m) {X : CoefficientArray m R}
    (hX : X ∈ supportSubring R M) : weightArray s j X ∈ supportSubring R M := fun ν hν =>
  hX ν fun z => hν (by change s _ * X.coeff ν = 0; rw [z, mul_zero])

/-- The formal derivatives keep supports which hold the symbols. -/
theorem D_support (ρ : ArrayRules m q R) (M : AddSubmonoid (FlagExponent m)) (symbol : ∀ j i, ρ.symbol j i ∈ supportSubring R M)
    (i : Fin q) {X : CoefficientArray m R} (hX : X ∈ supportSubring R M) : ρ.D i X ∈ supportSubring R M := by
  refine (supportSubring R M).add_mem (fun ν hν => hX ν fun z => hν ?_)
    ((supportSubring R M).sum_mem fun j _ => (supportSubring R M).mul_mem (weight_support M _ j hX) (symbol j i))
  change ρ.deriv i (X.coeff ν) = 0
  rw [z, ρ.deriv_zero]

/-- The formal derivatives keep coefficients in a subring with derivations which holds the symbols. -/
theorem D_coefficient (ρ : ArrayRules m q R) (T : Subring R) (scalar : ∀ c, ρ.scalar c ∈ T) (deriv : ∀ i x, x ∈ T → ρ.deriv i x ∈ T)
    (symbol : ∀ j i, ρ.symbol j i ∈ coefficientSubring m T) (i : Fin q) {X : CoefficientArray m R}
    (hX : X ∈ coefficientSubring m T) : ρ.D i X ∈ coefficientSubring m T := by
  refine (coefficientSubring m T).add_mem (fun ν => deriv i _ (hX ν)) ((coefficientSubring m T).sum_mem fun j _ =>
    (coefficientSubring m T).mul_mem (fun ν => ?_) (symbol j i))
  exact T.mul_mem (scalar _) (hX ν)

theorem slice_depth {p : ℕ} {j : Fin m} (hj : j.val < p) (a : ℝ) {X : CoefficientArray m R}
    (hX : X ∈ supportSubring R (cutExponents m p)) : headSlice j a X ∈ supportSubring R (cutExponents m p) := by
  classical
  intro ν hν
  rw [headSlice_apply] at hν
  split_ifs at hν with h
  · have := hX _ hν
    change cut p (ν + unit j a) = ν + unit j a at this
    rw [cut_add, cut_unit_lt hj] at this
    exact add_right_cancel this
  · exact (hν rfl).elim

theorem slice_coefficient (T : Subring R) (j : Fin m) (a : ℝ) {X : CoefficientArray m R}
    (hX : X ∈ coefficientSubring m T) : headSlice j a X ∈ coefficientSubring m T := by
  classical
  intro ν
  rw [headSlice_apply]
  split_ifs
  · exact hX _
  · exact T.zero_mem

/-- The inverses keep supports and coefficients of the linear part. -/
theorem matrixReciprocal_support (M : AddSubmonoid (FlagExponent m)) (v : R) {N : Matrix (Fin q) (Fin q) (CoefficientArray m R)}
    (h : ∀ r l, N r l ∈ supportSubring R M) (r l : Fin q) : matrixReciprocal v N r l ∈ supportSubring R M :=
  (supportSubring R M).mul_mem (adjugate_mem _ h r l) (arrayReciprocal_support M v (det_mem _ h))

theorem matrixReciprocal_coefficient (T : Subring R) {v : R} (hv : v ∈ T) {N : Matrix (Fin q) (Fin q) (CoefficientArray m R)}
    (h : ∀ r l, N r l ∈ coefficientSubring m T) (r l : Fin q) : matrixReciprocal v N r l ∈ coefficientSubring m T :=
  (coefficientSubring m T).mul_mem (adjugate_mem _ h r l) (arrayReciprocal_coefficient hv (det_mem _ h))

/-- The solved rules keep the arrays with coefficients in a subring with derivations which holds the symbols, the
equations and the reciprocal of the Jacobian. -/
theorem closed_coefficient (ρ : ArrayRules m q R) (T : Subring R) (scalar : ∀ c, ρ.scalar c ∈ T)
    (deriv : ∀ i x, x ∈ T → ρ.deriv i x ∈ T) (symbol : ∀ j i, ρ.symbol j i ∈ coefficientSubring m T)
    (equation : ∀ r, ρ.equation r ∈ coefficientSubring m T) {v : R} (hv : v ∈ T) (p : ℕ) :
    Closed (ρ.solve v) p (coefficientSubring m T) where
  const c := constantHom_mem_coefficient (scalar c)
  deriv i _ hX := D_coefficient ρ T scalar deriv symbol i hX
  slice j a _ _ hX := slice_coefficient T j a hX
  equation := equation
  inverse j r l _ := matrixReciprocal_coefficient T hv
    (fun r l => D_coefficient ρ T scalar deriv symbol l (slice_coefficient T j 0 (equation r))) r l

/-- The solved rules keep the arrays of a depth. -/
theorem closed_depth (ρ : ArrayRules m q R) (p : ℕ) (symbol : ∀ j i, ρ.symbol j i ∈ supportSubring R (cutExponents m p))
    (equation : ∀ r, ρ.equation r ∈ supportSubring R (cutExponents m p)) (v : R) :
    Closed (ρ.solve v) p (supportSubring R (cutExponents m p)) where
  const _ := constantHom_mem_support _ _
  deriv i _ hX := D_support ρ _ symbol i hX
  slice _ a _ hj hX := slice_depth hj a hX
  equation := equation
  inverse j r l hj := matrixReciprocal_support _ v (fun r l => D_support ρ _ symbol l (slice_depth hj 0 (equation r))) r l

end Generic

variable {Tag : Type} {m k : ℕ} {F : FlagSignature m k}

section Raw

variable {N : ℕ} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b} {sign : Bool} {p : Fin (m + 1)}

theorem rawArray_ne {s : σ} {L : Set (FlagExponent m)} {ν : FlagExponent m} (h : (rawArray At sign p s L).coeff ν ≠ 0) :
    ν ∈ reachable (At s).tree sign p.val ∩ L := by
  by_contra out
  exact h (rawArray_of_notMem out)

theorem rawArray_depth (s : σ) (L : Set (FlagExponent m)) :
    rawArray At sign p s L ∈ supportSubring _ (cutExponents m p.val) := fun _ h => (rawArray_ne h).1.1

theorem rawArray_labels (s : σ) (L : AddSubmonoid (FlagExponent m)) :
    rawArray At sign p s L ∈ supportSubring _ L := fun _ h => (rawArray_ne h).2

theorem rawArray_coefficient (T : Subring (Readings At sign p)) {s : σ} {L : Set (FlagExponent m)}
    (h : ∀ ν ∈ reachable (At s).tree sign p.val ∩ L, Reading.value s (prefixOf p ν) ∈ T) :
    rawArray At sign p s L ∈ coefficientSubring m T := fun ν => by
  by_cases hν : ν ∈ reachable (At s).tree sign p.val ∩ L
  · rw [rawArray_of_mem hν]
    exact h ν hν
  · rw [rawArray_of_notMem hν]
    exact T.zero_mem

end Raw

section Rules

variable {n q : ℕ} {b : Space n} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool) (p : Fin (m + 1))

/-- The symbol of a node before the depth. -/
theorem openRules_symbol {j : Fin m} (hj : j.val < p.val) (i : Fin q) : (openRules symbols A sign p).symbol j i =
    CoefficientArray.constantHom m _ (fun _ _ => 1 / 2) * (rawArray (sourceAtlas symbols A) sign p (.symbol j i false)
        (firstExponents j) - CoefficientArray.constantHom m _ (fun _ _ => Complex.I) *
      rawArray (sourceAtlas symbols A) sign p (.symbol j i true) (firstExponents j)) := by
  classical
  exact ite_eq_left hj

theorem openRules_symbol_late {j : Fin m} (hj : ¬j.val < p.val) (i : Fin q) :
    (openRules symbols A sign p).symbol j i = 0 := by
  classical
  exact ite_eq_right hj

/-- The symbols lie in a subring which holds the constants and their raw arrays. -/
theorem openRules_symbol_mem (T : Subring (CoefficientArray m (Readings (sourceAtlas symbols A) sign p)))
    (const : ∀ c : ℂ, CoefficientArray.constantHom m _ (fun _ _ => c) ∈ T)
    (raw : ∀ (j : Fin m) i im, j.val < p.val → rawArray (sourceAtlas symbols A) sign p (.symbol j i im) (firstExponents j) ∈ T)
    (j : Fin m) (i : Fin q) : (openRules symbols A sign p).symbol j i ∈ T := by
  by_cases hj : j.val < p.val
  · rw [openRules_symbol symbols A sign p hj]
    exact T.mul_mem (const _) (T.sub_mem (raw j i false hj) (T.mul_mem (const _) (raw j i true hj)))
  · rw [openRules_symbol_late symbols A sign p hj]
    exact T.zero_mem

theorem openRules_first (j : Fin m) (i : Fin q) : (openRules symbols A sign p).symbol j i ∈ supportSubring _ (firstExponents j) := by
  by_cases hj : j.val < p.val
  · rw [openRules_symbol symbols A sign p hj]
    exact (supportSubring _ _).mul_mem (constantHom_mem_support _ _) ((supportSubring _ _).sub_mem (rawArray_labels _ _)
      ((supportSubring _ _).mul_mem (constantHom_mem_support _ _) (rawArray_labels _ _)))
  · rw [openRules_symbol_late symbols A sign p hj]
    exact (supportSubring _ _).zero_mem

theorem openRules_positive (r : Fin q) :
    (openRules symbols A sign p).equation r ∈ supportSubring _ (nonnegExponents m) := rawArray_labels _ _

theorem openRules_depth_symbol (j : Fin m) (i : Fin q) :
    (openRules symbols A sign p).symbol j i ∈ supportSubring _ (cutExponents m p.val) :=
  openRules_symbol_mem symbols A sign p _ (fun _ => constantHom_mem_support _ _) (fun _ _ _ _ => rawArray_depth _ _) j i

theorem openRules_depth_equation (r : Fin q) :
    (openRules symbols A sign p).equation r ∈ supportSubring _ (cutExponents m p.val) := rawArray_depth _ _

/-- The leading determinant of the linear parts is the Jacobian at the zero prefix. -/
theorem zeroJacobian_eq (j : Fin m) :
    ((openRules symbols A sign p).linearPart j).det.coeff 0 = zeroJacobian symbols A sign p :=
  ArrayRules.linearPart_leading (openRules_first symbols A sign p) (openRules_positive symbols A sign p) j

theorem rawRules_linear (j : Fin m) (r l : Fin q) : Nonneg ((openRules symbols A sign p).linearPart j r l) :=
  ArrayRules.linearPart_nonneg (openRules_first symbols A sign p) (openRules_positive symbols A sign p) j r l

theorem rawRules_inverse_nonneg (j : Fin m) (r l : Fin q) : Nonneg ((rawRules symbols A sign p).inverse j r l) :=
  matrixReciprocal_support _ _ (rawRules_linear symbols A sign p j) r l

theorem rawRules_depth : Closed (rawRules symbols A sign p) p.val (supportSubring _ (cutExponents m p.val)) :=
  closed_depth _ _ (openRules_depth_symbol symbols A sign p) (openRules_depth_equation symbols A sign p) _

end Rules

section Parent

variable {n q : ℕ} {b : Space n} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean sign : Bool)

/-- The re-expanded array of a parent, over the raw functions of the next depth. -/
def parentArray (j : Fin m) (ν : FlagExponent m) : CoefficientArray m (Readings (sourceAtlas symbols A) sign j.succ) :=
  (rawRules symbols A sign j.succ).run (exponentCoordinates m ν) 0 j.val
    (rawArray (sourceAtlas symbols A) sign j.succ .main (mainLabels m clean))

theorem parentArray_depth (j : Fin m) (ν : FlagExponent m) : Depth (j.val + 1) (parentArray symbols A clean sign j ν) :=
  (rawRules_depth symbols A sign j.succ).run _ 0 j.val (by simp) (rawArray_depth _ _)

theorem child_exponent (j : Fin m) (α : Space j.castSucc.val) (a : ℝ) :
    ofPrefix j.succ (PacketLabel.child j α a).2 = ofPrefix j.castSucc α + unit j a := by
  refine coordinates_ext fun l => ?_
  refine (ofPrefix_coordinates j.succ (PacketLabel.child j α a).2 l).trans ?_
  rw [coordinates_add, ofPrefix_coordinates, unit_coordinates]
  change (if h : l.val < j.val + 1 then (Fin.snoc α a : Space (j.val + 1)) ⟨l.val, h⟩ else 0) = _
  by_cases e : l = j
  · subst e
    rw [dite_eq_left (Nat.lt_succ_self _), dite_eq_right (by simp), ite_eq_left rfl, zero_add]
    exact Fin.snoc_last (α := fun _ => ℝ) a α
  · have ne : l.val ≠ j.val := fun h => e (Fin.ext h)
    rw [ite_eq_right e, add_zero]
    by_cases h : l.val < j.val
    · rw [dite_eq_left (by omega), dite_eq_left (show l.val < j.castSucc.val from h)]
      exact Fin.snoc_castSucc (α := fun _ => ℝ) a α ⟨l.val, h⟩
    · rw [dite_eq_right (by omega), dite_eq_right (show ¬l.val < j.castSucc.val from h)]

/-- The re-expanded raw function of a child is the leading coefficient of one step.
Source: `04-calculus.tex:1086–1105`. -/
theorem seriesValue_child (j : Fin m) (α : Space j.castSucc.val) (a : ℝ) :
    seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 =
      ((rawRules symbols A sign j.succ).step j a (parentArray symbols A clean sign j (ofPrefix j.castSucc α))).coeff 0 := by
  unfold seriesValue seriesArray parentArray
  rw [child_exponent]
  change ((rawRules symbols A sign j.succ).run _ 0 (j.val + 1) _).coeff 0 = _
  rw [ArrayRules.run_last, dite_eq_left (by rw [zero_add]; exact j.isLt)]
  have e : (⟨0 + j.val, by rw [zero_add]; exact j.isLt⟩ : Fin m) = j := Fin.ext (zero_add _)
  have coordinate : exponentCoordinates m (ofPrefix j.castSucc α + unit j a) j = a := by
    rw [coordinates_add, ofPrefix_coordinates, unit_coordinates, dite_eq_right (by simp), ite_eq_left rfl, zero_add]
  rw [e, coordinate]
  congr 2
  refine ArrayRules.run_congr _ 0 j.val _ fun l _ hl => ?_
  rw [coordinates_add, unit_coordinates, ite_eq_right fun h => by rw [h] at hl; omega, add_zero]

/-- The finite collision sum of a child. Source: `04-calculus.tex:1086–1093`. -/
theorem seriesValue_collisions (j : Fin m) (α : Space j.castSucc.val) (a : ℝ) :
    seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 =
      ∑ c ∈ collisions (heads_finite j (parentArray symbols A clean sign j (ofPrefix j.castSucc α))) (fullOwningSeeds P sign j) a,
        ScaleRing.collisionWeight (fun a h color => (rawRules symbols A sign j.succ).scalar (1 / (h.factorial : ℂ)) *
          (rawRules symbols A sign j.succ).coefficientJet (List.ofFn color)
            ((parentArray symbols A clean sign j (ofPrefix j.castSucc α)).coeff (unit j a)))
          ((rawRules symbols A sign j.succ).leadingCorrection j) c := by
  rw [seriesValue_child]
  exact ArrayRules.step_leading (ρ := rawRules symbols A sign j.succ) (openRules_first symbols A sign j.succ) (openRules_depth_equation symbols A sign j.succ)
    (rawRules_inverse_nonneg symbols A sign j.succ j) (parentArray_depth symbols A clean sign j _) a

end Parent

#print axioms closed_coefficient
#print axioms seriesValue_collisions

end Hilbert16.CleanRoom.Series
