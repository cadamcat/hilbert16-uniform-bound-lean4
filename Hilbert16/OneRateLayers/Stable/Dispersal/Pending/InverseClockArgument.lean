import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.TruncationWeightSmooth
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The inverse-clock argument is the inverse leading clock

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private theorem stableFlagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem stableFlagScaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact stableFlagScaleStep_iterate_stable F B X m j (by omega)
  funext j
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j

private theorem stableFlagShiftFrom_zero (E : FlagChartExtension D)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  have h : (fun l : Fin m => (if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)) =
      fun l => (ν l : ℂ) * flagScales E x l := by
    funext l
    simp
  rw [h]

/- Proof sketch. `(stablePresentation …).argument 2 x = flagShiftFrom E 0 (F.coefficient i) x * (exp (-B_i) / A₀)` with `i := stableLeadNode A` (`stableExponent`, `stableFactor`: the index-2 branches, `B_i := E.background (complexOrdinaryPart x) i`). The lead node is dependent (`(stablePrimary A).primary_logs`, as in the sketch of `stableExponent_positive`), so the fixed-point identity of the triangular scale system (`flagScaleVector F B X = flagScaleStep F B X (flagScaleVector F B X)`: the `r`-th iterate is stable at nodes `≥ m - r`, see the sketch of `flagScaleVector_perturb`) gives `Z_i = exp (∑_l F_il Z_l + B_i)`; `flagShiftFrom E 0 ν x = exp (-∑ ν_l Z_l)`; combine with `Complex.exp_add`, `Complex.exp_neg`. -/
/-- The inverse-clock argument of the stable presentation is `1 / (A₀ Z_i)`. -/
theorem stableArgument_two_eq (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (x : ComplexSpace (n + k)) :
    (stablePresentation X C word Y 0 0).argument (2 : Fin (m + 3)) x =
      1 / ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A)) := by
  classical
  let i : Fin m := stableLeadNode A
  let Z : Fin m → ℂ := flagScales E x
  let T : ℂ := ∑ l : Fin m, (F.coefficient i l : ℂ) * Z l
  let Bx : ℂ := E.background (complexOrdinaryPart x) i
  have hdep : i ∉ Set.range F.freeNode := by
    have hdep' : stableLeadNode A ∉ Set.range F.freeNode :=
      (stablePrimary A).primary_logs (stableLeadNode A)
        (ne_of_gt (stableLeadCoeff_pos A))
    simpa [i] using hdep'
  have hfixed : flagScaleStep F (E.background (complexOrdinaryPart x))
      (complexFreePart x) Z = Z := by
    simpa [Z, flagScales] using
      stableFlagScaleVector_fixed F (E.background (complexOrdinaryPart x)) (complexFreePart x)
  have hi := congrFun hfixed i
  have hZi : Z i = Complex.exp (T + Bx) := by
    simpa [flagScaleStep, hdep, T, Bx] using hi.symm
  have hmod : 2 % (m + 3) = 2 :=
    Nat.mod_eq_of_lt (show 2 < m + 3 by omega)
  have h2exp : stableExponent A (2 : Fin (m + 3)) = F.coefficient i := by
    simp [stableExponent, hmod, i]
  have h2factor : stableFactor Y (2 : Fin (m + 3)) (complexOrdinaryPart x) =
      Complex.exp (-Bx) / (stableLeadCoeff A : ℂ) := by
    simp [stableFactor, hmod, i, Bx]
  change flagShiftFrom E 0 (stableExponent A (2 : Fin (m + 3))) x *
      stableFactor Y (2 : Fin (m + 3)) (complexOrdinaryPart x) = _
  rw [h2exp, h2factor, stableFlagShiftFrom_zero]
  have ha : (stableLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (stableLeadCoeff_pos A))
  change Complex.exp (-T) * (Complex.exp (-Bx) / (stableLeadCoeff A : ℂ)) =
    1 / ((stableLeadCoeff A : ℂ) * Z i)
  have hcancel : Complex.exp (-T) * Complex.exp (-Bx) * Complex.exp (T + Bx) = 1 := by
    calc
      Complex.exp (-T) * Complex.exp (-Bx) * Complex.exp (T + Bx) =
          Complex.exp ((-T) + (-Bx)) * Complex.exp (T + Bx) := by
            rw [← Complex.exp_add]
      _ = Complex.exp (-(T + Bx)) * Complex.exp (T + Bx) := by
            congr 1
            ring_nf
      _ = Complex.exp (-(T + Bx) + (T + Bx)) := by rw [← Complex.exp_add]
      _ = 1 := by simp
  calc
    Complex.exp (-T) * (Complex.exp (-Bx) / (stableLeadCoeff A : ℂ)) =
        Complex.exp (-T) * Complex.exp (-Bx) / (stableLeadCoeff A : ℂ) := by ring
    _ = 1 / ((stableLeadCoeff A : ℂ) * Complex.exp (T + Bx)) := by
      field_simp [ha, Complex.exp_ne_zero]
      simpa [mul_assoc] using hcancel
    _ = 1 / ((stableLeadCoeff A : ℂ) * Z i) := by rw [hZi]

end Hilbert16.OneRateLayers
