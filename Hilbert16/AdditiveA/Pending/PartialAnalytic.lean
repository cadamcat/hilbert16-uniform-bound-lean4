import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FiberCoeffAnalytic
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalSlopeAnalytic
import Hilbert16.AdditiveA.Pending.LateralFormalRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The slow partial sums are analytic in the amplitudes -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Put `ρ₀ = min S.profileRadius (1 / 2)`, `η₀ = S.parameterRadius`. For `a` in the
box, `lateral_formal_room` puts `lateralFormalArguments … (z, w, a)` in
`formalRoom S (ε * min S.profileRadius (1/4)) (ε * L.parameterRadius) ⊆ formalRoom S (ρ₀ / 4) η₀`
(`ε ≤ 1 / 8`, `L.parameterRadius_small`). The map `a ↦ lateralFormalArguments … (z, w, a)` is
analytic (each profile slot is `a i` times a constant exponential, `z`, `w` fixed; ordinary slots
are coordinates). The coefficients are analytic on `formalRoom S (ρ₀ / 4) η₀`:
`formal_graph_analytic` (graph), `formal_slope_analytic` (slope),
`formal_fiber_coeff_analytic` (fiber). The partial sum is a finite sum of constants
`exp (-log w) ^ j` times these compositions (`Finset.analyticOnNhd_sum`). -/
/-- On the `ε`-fraction of the lateral profile box, the slow partial sums of
the formal coefficients are analytic in the amplitudes. -/
theorem slowPartial_analytic {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 8) {upper : Bool} {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) {z w : ℂ}
    (hz : z ∈ L.geometry.innerRoom upper q R) (hw : w ∈ L.geometry.domain upper q R)
    (e : AdditiveASlowEntry) (J : ℕ) :
    AnalyticOnNhd ℂ (fun a => additiveASlowPartial L (formalCoeffs S) e J upper q R (z, w, a))
      (radialProfileBox S.slow (complexify S.parameterCenter) (ε * L.profileRadius)
        (ε * L.parameterRadius) R) := by
  let ρ₀ : ℝ := min S.profileRadius (1 / 2)
  let U : Set (FormalPoint S) := formalRoom S (ρ₀ / 4) S.parameterRadius
  let V : Set (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
    radialProfileBox S.slow (complexify S.parameterCenter) (ε * L.profileRadius)
      (ε * L.parameterRadius) R
  have hρ₀ : 0 < ρ₀ := by
    dsimp [ρ₀]
    exact lt_min S.profileRadius_positive (by norm_num)
  have hρS : ρ₀ / 4 ≤ S.profileRadius := by
    have hbase : ρ₀ ≤ S.profileRadius := min_le_left _ _
    nlinarith [hρ₀]
  have hρ1 : ρ₀ / 4 ≤ 1 / 2 := by
    have hbase : ρ₀ ≤ (1 / 2 : ℝ) := min_le_right _ _
    nlinarith [hρ₀]
  have hρ : 0 < ρ₀ / 4 := by positivity
  have hη₀ : 0 < S.parameterRadius := S.parameterRadius_positive
  have hηS : S.parameterRadius ≤ S.parameterRadius := le_rfl
  have hprofileRoom : ε * min S.profileRadius (1 / 4) < ρ₀ / 4 := by
    have hminPos : 0 < min S.profileRadius (1 / 4) :=
      lt_min S.profileRadius_positive (by norm_num)
    have hminMono : min S.profileRadius (1 / 4) ≤ ρ₀ := by
      dsimp [ρ₀]
      exact min_le_min le_rfl (by norm_num)
    have hle : ε * min S.profileRadius (1 / 4) ≤ (1 / 8 : ℝ) * ρ₀ := by
      calc
        ε * min S.profileRadius (1 / 4) ≤ (1 / 8 : ℝ) * min S.profileRadius (1 / 4) :=
          mul_le_mul_of_nonneg_right hε (le_of_lt hminPos)
        _ ≤ (1 / 8 : ℝ) * ρ₀ := mul_le_mul_of_nonneg_left hminMono (by norm_num)
    nlinarith [hρ₀]
  have hparameterRoom : ε * L.parameterRadius < S.parameterRadius := by
    have hε1 : ε ≤ 1 := by linarith
    calc
      ε * L.parameterRadius < ε * S.parameterRadius :=
        mul_lt_mul_of_pos_left L.parameterRadius_small hε0
      _ ≤ 1 * S.parameterRadius :=
        mul_le_mul_of_nonneg_right hε1 S.parameterRadius_positive.le
      _ = S.parameterRadius := by ring
  have hroomAt : ∀ a ∈ V,
      lateralFormalArguments L.geometry S upper q R (z, w, a) ∈ U := by
    intro a ha
    have hroom := (lateral_formal_room L hε0 (by linarith) hq hR
      (x := (z, w, a)) hz hw ha).2
    change
      ‖fun i : Fin (S.slow.count + 1) =>
        lateralFormalArguments L.geometry S upper q R (z, w, a)
          (Fin.castAdd S.ordinaryDimension i)‖ <
          ε * min S.profileRadius (1 / 4) ∧
      ‖(fun i : Fin S.ordinaryDimension =>
          lateralFormalArguments L.geometry S upper q R (z, w, a)
            (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
          ε * L.parameterRadius at hroom
    change _ ∧ _
    exact ⟨hroom.1.trans hprofileRoom, hroom.2.trans hparameterRoom⟩
  have hmap : AnalyticOnNhd ℂ
      (fun a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
        lateralFormalArguments L.geometry S upper q R (z, w, a)) V := by
    intro a ha
    apply AnalyticAt.pi
    intro i
    induction i using Fin.addCases with
    | left i =>
        simp only [lateralFormalArguments, Fin.append_left, lateralSlowProfiles]
        change AnalyticAt ℂ (fun a : FormalPoint S =>
          a (Fin.castAdd S.ordinaryDimension i) *
            Complex.exp ((additiveSlowWeight S.slow i : ℂ) *
              (if 0 < additiveSlowWeight S.slow i then
                L.geometry.logarithm upper q R w
              else L.geometry.logarithm upper q R w -
                L.geometry.logarithm upper q R z))) a
        exact (ContinuousLinearMap.proj (R := ℂ)
          (Fin.castAdd S.ordinaryDimension i)).analyticAt a |>.mul analyticAt_const
    | right i =>
        simp only [lateralFormalArguments, Fin.append_right]
        change AnalyticAt ℂ (fun a : FormalPoint S =>
          a (Fin.natAdd (S.slow.count + 1) i)) a
        exact (ContinuousLinearMap.proj (R := ℂ)
          (Fin.natAdd (S.slow.count + 1) i)).analyticAt a
  have hcoef : ∀ j, AnalyticOnNhd ℂ (formalCoeffs S e j) U := by
    intro j
    cases e with
    | graph =>
        simpa [formalCoeffs, U] using
          (formal_graph_analytic S (ρ₀ := ρ₀ / 4) (η₀ := S.parameterRadius)
            hρ hρS hρ1 hη₀ hηS).2 j
    | fiber m hm =>
        simpa [formalCoeffs, U] using
          formal_fiber_coeff_analytic S (ρ₀ := ρ₀ / 4) (η₀ := S.parameterRadius)
            hρ hρS hρ1 hη₀ hηS m j
    | slope =>
        simpa [formalCoeffs, U] using
          formal_slope_analytic S (ρ₀ := ρ₀ / 4) (η₀ := S.parameterRadius)
            hρ hρS hρ1 hη₀ hηS j
  have hterm : ∀ j, AnalyticOnNhd ℂ
      (fun a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
        Complex.exp (-L.geometry.logarithm upper q R w) ^ j *
          formalCoeffs S e j (lateralFormalArguments L.geometry S upper q R (z, w, a))) V := by
    intro j
    have hcomp : AnalyticOnNhd ℂ
        (fun a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
          formalCoeffs S e j (lateralFormalArguments L.geometry S upper q R (z, w, a))) V := by
      apply AnalyticOnNhd.comp (hcoef j) hmap
      exact hroomAt
    exact analyticOnNhd_const.mul hcomp
  unfold additiveASlowPartial
  simpa only [Prod.fst, Prod.snd, Finset.sum_fn] using
    (Finset.analyticOnNhd_sum (Finset.range J) (fun j hj => hterm j))

end Hilbert16.AdditiveA
