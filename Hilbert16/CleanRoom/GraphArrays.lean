import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The finite coefficient recursion of a regular substitution

At each owning exponent the corrections of the solved graph are finite
polynomials in the coefficient arrays of the equations and in the inverse of
the zero-child Jacobian. The raw Taylor coefficients of an old packet in these
corrections give the array of its pullback on the graph, one owning depth
after another. Source: `04-calculus.tex:1018–1049,1068–1076,1090–1104`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

section Corrections

variable (symbols : OwningDerivativeSymbols S.context) (sign : Bool) (j : Fin m)

local notation "ZeroPrefix" => zeroBeforeArraySubring m (j.val+1) (ComplexOrdinaryGerm (Fin.append b u))

/-- The normalized owning slice has no exponent in any extracted earlier
coordinate, including the current owning coordinate. -/
theorem owningSliceArray_zeroBefore (T : PacketTree m (n+q) (Fin.append b u)) (a : ℝ) :
    owningSliceArray T sign j a ∈ ZeroPrefix := by
  rw [zeroBeforeArray_iff]
  intro g hg l hl
  by_contra bad
  apply hg
  change (owningSliceArray T sign j a).toHahnSeries.coeff g = 0
  rw [owningSliceArray_series,owningSlice_coeff,if_neg (fun h => bad (h l (Nat.lt_succ_iff.mp hl)))]

/-- An original formal tensor has a genuine normalized coefficient array
by finite algebra and ordinary derivatives of the original owning slice. -/
def formalOwningTensorArray (a : ℝ) (h : ℕ) (color : Fin h → Fin q) (i : Fin q) : ZeroPrefix := by
  by_cases zero : a = 0 ∧ h = 0
  · exact 0
  · refine ⟨Hilbert16.Retest.CoefficientArray.constantHom m _ (tailScalarGerm _ (1/(h.factorial : ℂ))) *
      unknownArrayJet symbols sign (List.ofFn color) (owningSliceArray (P.equation i).tree sign j a),?_⟩
    exact (ZeroPrefix).mul_mem (constantHom_mem_zeroBeforeArray _ _)
      (unknownArrayJet_zeroBefore symbols _ sign _ _ (owningSliceArray_zeroBefore sign j (P.equation i).tree a))

/-- The ambient formal Jacobian lies in the same zero-prefix array ring. -/
def formalOwningMatrixArray : Matrix (Fin q) (Fin q) ZeroPrefix :=
  fun i l => formalOwningTensorArray symbols sign j 0 1 (fun _ => l) i

/-- The normalized full formal matrix inverse in the array ring. -/
def formalOwningInverseArray : Matrix (Fin q) (Fin q) ZeroPrefix := Ring.inverse (formalOwningMatrixArray symbols sign j)

/-- Constant scalar coefficients sit in the same normalized array ring. -/
def formalOwningScalarArrayHom : ℂ →+* ZeroPrefix :=
  ((Hilbert16.Retest.CoefficientArray.constantHom m _).comp (tailScalarGermHom (Fin.append b u))).codRestrict ZeroPrefix
    (fun c => constantHom_mem_zeroBeforeArray _ _)

/-- The finite formal correction grammar has tensor and inverse atoms in
one normalized array ring, with no numerical reciprocal premise. -/
def formalOwningAtomArray : OwningTaylorAtom q → ZeroPrefix
  | .tensor a h color i => formalOwningTensorArray symbols sign j a h color i
  | .inverse i l => formalOwningInverseArray symbols sign j i l

/-- Full normalized formal ambient correction array, by finite Taylor
polynomial evaluation in the zero-prefix ring. -/
def formalOwningCorrectionArray (a : ℝ) (i : Fin q) : ZeroPrefix :=
  MvPolynomial.eval₂Hom (formalOwningScalarArrayHom (n := n) (q := q) (b := b) (u := u) j)
    (formalOwningAtomArray symbols sign j) (owningCoefficientPolynomial (fullOwningSeeds P sign j) (owningExponent a) i)

theorem formalOwningCorrectionArray_absent (a : ℝ) (i : Fin q)
    (absent : owningExponent a ∉ implicitPositiveClosure (fullOwningSeeds P sign j)) :
    (formalOwningCorrectionArray symbols sign j a i).val = 0 := by
  unfold formalOwningCorrectionArray
  rw [owningCoefficientPolynomial_zero _ _ absent,map_zero]
  rfl

end Corrections

section RawTaylor

variable (symbols : OwningDerivativeSymbols S.context)
  (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (sign : Bool)

local notation "Array" => Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))

/-- The finite weight of one owning Taylor collision, in the normalized
pure coefficient array ring. -/
def pureRawTaylorWeight (c : FlagExponent 1 × List (FlagExponent 1)) : Array :=
  ∑ color : Fin c.2.length → Fin q,
    Hilbert16.Retest.CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / (c.2.length.factorial : ℂ))) *
      unknownArrayJet symbols sign (List.ofFn color) (owningSliceArray T sign j (ofLex c.1).1) *
        ∏ t : Fin c.2.length, (formalOwningCorrectionArray symbols sign j (ofLex (c.2.get t)).1 (color t)).val

/-- The pure normalized raw Taylor coefficient of the selected owning
exponent, with the original finite collision set. -/
def pureRawTaylorArray (a : ℝ) : Array :=
  ∑ c ∈ rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a,
    pureRawTaylorWeight symbols T j sign c

/-- An absent raw child or increment outside the positive seed closure
makes the entire corresponding pure Taylor weight zero. -/
theorem pureRawTaylorWeight_absent (c : FlagExponent 1 × List (FlagExponent 1))
    (absent : (ofLex c.1).1 ∉ T.children sign j 0 ∨
      ∃ g ∈ c.2, g ∉ implicitPositiveClosure (fullOwningSeeds P sign j)) :
    pureRawTaylorWeight symbols T j sign c = 0 := by
  unfold pureRawTaylorWeight
  apply Finset.sum_eq_zero
  intro color _
  rcases absent with child | ⟨g,hg,zero⟩
  · rw [owningSliceArray_absent T sign j _ child,unknownArrayJet_zero,mul_zero,zero_mul]
  · obtain ⟨t,read⟩ := List.mem_iff_get.mp hg
    have factor : (formalOwningCorrectionArray symbols sign j (ofLex (c.2.get t)).1 (color t)).val = 0 := by
      rw [read]
      exact formalOwningCorrectionArray_absent symbols sign j _ _ zero
    rw [Finset.prod_eq_zero (Finset.mem_univ t) factor,mul_zero]

theorem pureRawTaylorArray_absent (a : ℝ)
    (absent : a ∉ rawOwningTaylorChildren T (fullOwningSeeds P sign j) sign j 0) :
    pureRawTaylorArray symbols T j sign a = 0 := by
  unfold pureRawTaylorArray
  apply Finset.sum_eq_zero
  intro c hc
  exact (absent (rawOwningTaylorFiber_child _ _ _ _ _ hc)).elim

/-- The pure coefficient operation preserves an identically zero
original signed array. -/
theorem pureRawTaylorArray_zero (a : ℝ) (zero : T.array sign = 0) :
    pureRawTaylorArray symbols T j sign a = 0 := by
  unfold pureRawTaylorArray
  apply Finset.sum_eq_zero
  intro c _
  unfold pureRawTaylorWeight
  apply Finset.sum_eq_zero
  intro color _
  rw [owningSliceArray_zero T sign j _ zero,unknownArrayJet_zero,mul_zero,zero_mul]

/-- The next pure original coefficient tree records its own nonzero
successive-prefix support; the whole paired array is preserved. -/
def pureRawTaylorTree (a : ℝ) : PacketTree m (n+q) (Fin.append b u) :=
  Hilbert16.OneRateLayers.pairedPacketTree (fun sign => pureRawTaylorArray symbols T j sign a)

end RawTaylor

variable (symbols : OwningDerivativeSymbols S.context) (limit : OrdinaryImplicitLimit P)

/-- The selected pure graph arrays retain the normalized earlier
prefix and preserve an identically zero original signed array. -/
structure PureGraphArrayResult (T : PacketTree m (n+q) (Fin.append b u)) (start : Fin (m+1)) where
  array : PairedArray m n b
  before : ∀ sign ν, (array sign).coeff ν ≠ 0 → ∀ l : Fin m, l.val < start.val → exponentCoordinates m ν l = 0
  zero : ∀ sign, T.array sign = 0 → array sign = 0

/-- Compute the entire formal graph array by finite owning-depth
recursion. Each coefficient of each retained old tail is computed with
the normalized pure finite correction polynomial, then the original
owning exponent is restored. At the final depth use the analytic
ordinary limiting graph. Source: 04-calculus.tex:1090–1104. -/
def pureGraphArray (T : PacketTree m (n+q) (Fin.append b u)) (start : Fin (m+1)) : PureGraphArrayResult T start := by
  by_cases last : start = Fin.last m
  · let array : PairedArray m n b := fun sign => Hilbert16.Retest.CoefficientArray.constantHom m _
      (limit.pullback ((T.array sign).coeff 0))
    refine ⟨array,?_,?_⟩
    · intro sign ν nonzero l hl
      have eq : ν = 0 := by
        by_contra hn
        apply nonzero
        change (Hilbert16.Retest.CoefficientArray.constantHom m _ (limit.pullback ((T.array sign).coeff 0))).coeff ν = 0
        rw [Hilbert16.Retest.CoefficientArray.coeff_constantHom,if_neg hn]
      subst ν
      have coords : exponentCoordinates m (0 : FlagExponent m) = 0 := by
        simpa only [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
      rw [coords]
      rfl
    · intro sign zero
      change Hilbert16.Retest.CoefficientArray.constantHom m _ (limit.pullback ((T.array sign).coeff 0)) = 0
      rw [zero]
      change Hilbert16.Retest.CoefficientArray.constantHom m _ (limit.pullback 0) = 0
      simp
  · have proper : start.val < m := by
      by_contra hn
      exact last (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ start.isLt) (Nat.le_of_not_gt hn)))
    let j : Fin m := ⟨start.val,proper⟩
    let child (a : ℝ) := pureGraphArray (pureRawTaylorTree symbols T j a) (owningTailStart j)
    let children (sign : Bool) := rawOwningTaylorChildren T (fullOwningSeeds P sign j) sign j 0
    have finite (sign : Bool) (M : ℝ) := rawOwningTaylorChildren_left_finite T (fullOwningSeeds P sign j) sign j 0 M
    have absent (sign : Bool) (a : ℝ) (missing : a ∉ children sign) : (child a).array sign = 0 := by
      apply (child a).zero sign
      exact pureRawTaylorArray_absent symbols T j sign a missing
    have prefixZero (sign : Bool) (a : ℝ) (ν : FlagExponent m) (nonzero : ((child a).array sign).coeff ν ≠ 0)
        (l : Fin m) (earlier : l.val ≤ j.val) : exponentCoordinates m ν l = 0 :=
      (child a).before sign ν nonzero l (Nat.lt_succ_of_le earlier)
    let array : PairedArray m n b := fun sign =>
      laterGraftArray j (children sign) (finite sign) (fun a => (child a).array sign) (absent sign) (prefixZero sign)
    refine ⟨array,?_,?_⟩
    · intro sign ν nonzero l earlier
      let γ := exponentCoordinates m ν
      have exp : exponentOfCoordinates m γ = ν := exponentOfCoordinates_coordinates m ν
      have h := laterGraftArray_support j (children sign) (finite sign) (fun a => (child a).array sign)
        (absent sign) (prefixZero sign) γ (exp.symm ▸ nonzero)
      exact h.1 l earlier
    · intro sign zero
      have childZero (a : ℝ) : (child a).array sign = 0 := by
        apply (child a).zero sign
        exact pureRawTaylorArray_zero symbols T j sign a zero
      apply Hilbert16.Retest.CoefficientArray.ext
      funext ν
      change (((child (exponentCoordinates m ν j)).array sign).shift
        (owningGraftExponent j (exponentCoordinates m ν j))).coeff ν = 0
      rw [childZero,Hilbert16.Retest.CoefficientArray.shift_zero_array]
      rfl
termination_by m - start.val
decreasing_by
  change m - (start.val+1) < m - start.val
  omega

/-- At the final ordinary depth the pure graph value is the exact
limiting ordinary pullback, followed by the constant exponent embedding. -/
theorem pureGraphArray_terminal (T : PacketTree m (n+q) (Fin.append b u)) (sign : Bool) :
    (pureGraphArray symbols limit T (Fin.last m)).array sign =
      Hilbert16.Retest.CoefficientArray.constantHom m _ (limit.pullback ((T.array sign).coeff 0)) := by
  rw [pureGraphArray]
  simp

/-- Each complete pure new array is grafted by restoring the exact
owning exponent in the recursively selected pure array. -/
theorem pureGraphArray_graft (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m)
    (sign : Bool) (ν : Space m) :
    ((pureGraphArray symbols limit T j.castSucc).array sign).coeff (exponentOfCoordinates m ν) =
      ((pureGraphArray symbols limit (pureRawTaylorTree symbols T j (ν j)) (owningTailStart j)).array sign).coeff
        (exponentOfCoordinates m (Function.update ν j 0)) := by
  have notLast : j.castSucc ≠ Fin.last m := fun eq => (Nat.ne_of_lt j.isLt) (congrArg Fin.val eq)
  conv_lhs => rw [pureGraphArray]
  simp only [dif_neg notLast]
  rw [laterGraftArray_coeff]
  rfl

#print axioms pureGraphArray
#print axioms pureGraphArray_terminal
#print axioms pureGraphArray_graft

end Hilbert16.Blueprint
