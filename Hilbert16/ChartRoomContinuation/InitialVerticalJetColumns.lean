import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.VertCalc
/-! # The real and chart data for the descending vertical jet induction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- At one forward column, the actual chart determination has its real
Taylor data and the background bounds on the admitted vertical slices.
The real mixed gap comparisons are recorded in the same normalization
as the two logarithms on that slice.
Source: `02-flags.tex:338–424,470–492`. -/
structure InitialVerticalJetColumn {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (D : BandDetermination P) (u J M : ℝ) (p : ℕ) (fraction : Fin m → ℝ) : Prop where
  past : P.start < u
  rules : FollowsFreeRules P
  rates : ∀ i, P.referenceLog i u / 2 ≤ P.rate i u
  ordered : ∀ i l, i ≤ l → P.rate l u ≤ P.rate i u
  second : ∀ i, |deriv (P.rate i) u| ≤ P.rate i u ^ 2 / 16
  realGap : ∀ i l, i < l → JetsAt 2 J p (fun v => P.referenceLog i v - P.referenceLog l v) u
  mixedGap : ∀ (i : Fin m) (h : i.val + 1 < m), let l : Fin m := ⟨i.val + 1, h⟩
    ((i ∈ Set.range F.freeNode ∧ l ∉ Set.range F.freeNode) ∨
      (i ∉ Set.range F.freeNode ∧ l ∈ Set.range F.freeNode)) →
    fraction i * P.referenceLog i u ≤ P.referenceLog i u - P.referenceLog l u
  inside : ∀ i w, w ∈ initialVerticalSegment P i u →
    (u : ℂ) + Complex.I * w ∈ D.domain ∩ P.domain
  atZero : ∀ i, initialVerticalLog D i u 0 = (P.referenceLog i u : ℂ) ∧
    deriv (initialVerticalLog D i u) 0 = Complex.I * (P.rate i u : ℂ)
  smooth : ∀ i l, VSm (initialVerticalLog D l u) (initialVerticalSegment P i u)
  backgroundValue : ∀ i, |P.referenceBackground u i| ≤ M
  backgroundRate : ∀ i, |deriv (fun v => P.referenceBackground v i) u| ≤ M
  backgroundSmooth : ∀ i l, VSm (fun w => D.background ((u : ℂ) + Complex.I * w) l)
    (initialVerticalSegment P i u)
  backgroundJets : ∀ i l, VJ 2 M (fun w => D.background ((u : ℂ) + Complex.I * w) l)
    (initialVerticalSegment P i u)

/-- Smoothness and the actual dependency equation on a selected slice.
Source: `02-flags.tex:338–364`. -/
theorem InitialVerticalJetColumn.dependency {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : BandDetermination P} {u J M : ℝ} {p : ℕ} {fraction : Fin m → ℝ}
    (column : InitialVerticalJetColumn P D u J M p fraction)
    (i j : Fin m) (dependent : j ∉ Set.range F.freeNode) :
    EqOn (initialVerticalLog D j u)
      (fun w => ∑ l, (F.coefficient j l : ℂ) * Complex.exp (initialVerticalLog D l u w) +
        D.background ((u : ℂ) + Complex.I * w) j) (initialVerticalSegment P i u) :=
  fun w hw => D.dependency_identity _ (column.inside i w hw).1 j dependent

/-- Above a positive reference floor, ordered real rates give ordered
vertical slices. Source: `02-flags.tex:366–407`. -/
theorem InitialVerticalJetColumn.nested {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : BandDetermination P} {u J M : ℝ} {p : ℕ} {fraction : Fin m → ℝ}
    (column : InitialVerticalJetColumn P D u J M p fraction) {i l : Fin m}
    (positive : 0 < P.referenceLog l u) (after : i ≤ l) :
    initialVerticalSegment P i u ⊆ initialVerticalSegment P l u :=
  initialVerticalSegment_subset_of_rate_le (by linarith only [positive, column.rates l])
    (column.ordered i l after)

#print axioms InitialVerticalJetColumn.dependency
#print axioms InitialVerticalJetColumn.nested

end Hilbert16.FramePolynomial.ChartRoomAssembly
