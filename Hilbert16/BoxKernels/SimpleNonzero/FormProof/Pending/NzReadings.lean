import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Readings
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.TubeOpen
/-!
# Additive action readings: `nz_readings`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.AdditivePrimitives Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ ρ₃ M₁ C₁ M₂ C₂ : ℝ}
variable {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace NonzeroLinearization

variable {L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁}
variable (Z : NonzeroLinearization N.factor.field.value N.profiles.clockPower N.clockPower
  (complexify ω₀) L.root L.lin ρ₁ ρ₃ M₂ C₂)

private theorem realComplexify_analyticAt (n : ℕ) (x : Space n) :
    AnalyticAt ℝ (@complexify n) x := by
  apply AnalyticAt.pi
  intro i
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt x)

private theorem realReComp_analyticAt {n : ℕ} (H : ComplexSpace n → ℂ)
    {U : Set (ComplexSpace n)} (hH : AnalyticOnNhd ℂ H U)
    {x : Space n} (hx : complexify x ∈ U) :
    AnalyticAt ℝ (fun y : Space n => (H (complexify y)).re) x := by
  have h1 : AnalyticAt ℝ (fun y : Space n => H (complexify y)) x :=
    ((hH _ hx).restrictScalars).comp (realComplexify_analyticAt n x)
  exact (Complex.reCLM.analyticAt _).comp h1

private def zeroProfCMap (k r : ℕ) : ComplexSpace (k + r + 1) →L[ℂ]
    ComplexSpace (k + r + 1) :=
  ContinuousLinearMap.pi fun i =>
    if (i : ℕ) < k then ContinuousLinearMap.proj i
    else if i = Fin.last (k + r) then ContinuousLinearMap.proj i else 0

private theorem zeroProfCMap_apply (k r : ℕ) (w : ComplexSpace (k + r + 1))
    (i : Fin (k + r + 1)) :
    zeroProfCMap k r w i = if (i : ℕ) < k then w i
      else if i = Fin.last (k + r) then w i else 0 := by
  by_cases hi : (i : ℕ) < k
  · simp [zeroProfCMap, hi]
  · by_cases hl : i = Fin.last (k + r)
    · simp [zeroProfCMap, hi, hl]
    · simp [zeroProfCMap, hi, hl]

private theorem zeroProfC_eq_map {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    zeroProfC w = zeroProfCMap k r w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.append (Fin.append (argOrdC w) (0 : ComplexSpace r))
      (fun _ : Fin 1 => w (Fin.last (k + r)))
      (Fin.natAdd (k + r) (0 : Fin 1)) =
        zeroProfCMap k r w (Fin.natAdd (k + r) (0 : Fin 1))
    rw [Fin.append_right]
    have hnot : ¬ ((Fin.natAdd (k + r) (0 : Fin 1) : Fin (k + r + 1)) : ℕ) < k := by
      simp only [Fin.val_natAdd, Fin.val_zero]
      omega
    have hlast : Fin.natAdd (k + r) (0 : Fin 1) = Fin.last (k + r) := by
      ext
      rfl
    simp [zeroProfCMap_apply, hlast]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · change Fin.append (Fin.append (argOrdC w) (0 : ComplexSpace r))
        (fun _ : Fin 1 => w (Fin.last (k + r)))
        (Fin.castAdd 1 (Fin.castAdd r j)) =
          zeroProfCMap k r w (Fin.castAdd 1 (Fin.castAdd r j))
      rw [Fin.append_left, Fin.append_left, zeroProfCMap_apply]
      have hi : ((Fin.castAdd 1 (Fin.castAdd r j) : Fin (k + r + 1)) : ℕ) < k := by
        simp
      simp [hi, argOrdC]
    · change Fin.append (Fin.append (argOrdC w) (0 : ComplexSpace r))
        (fun _ : Fin 1 => w (Fin.last (k + r)))
        (Fin.castAdd 1 (Fin.natAdd k j)) =
          zeroProfCMap k r w (Fin.castAdd 1 (Fin.natAdd k j))
      rw [Fin.append_left, Fin.append_right, zeroProfCMap_apply]
      have hnot : ¬ ((Fin.castAdd 1 (Fin.natAdd k j) : Fin (k + r + 1)) : ℕ) < k := by
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
      have hne : Fin.castAdd 1 (Fin.natAdd k j) ≠ Fin.last (k + r) :=
        Fin.castSucc_ne_last _
      simp [hnot, hne]

private theorem zeroProfC_analyticAt {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (zeroProfC : ComplexSpace (k + r + 1) → ComplexSpace (k + r + 1)) w := by
  have hmap : (zeroProfC : ComplexSpace (k + r + 1) → ComplexSpace (k + r + 1)) =
      fun z => zeroProfCMap k r z := by
    funext z
    exact zeroProfC_eq_map z
  rw [hmap]
  exact (zeroProfCMap k r).analyticAt w

/-
Proof sketch:
For `w ∈ L.tube (7ρ₁/8)`: `complexify w ∈ baseBoxC (complexify ω₀) ρ₁`
(`ZeroLinearization.complexify_mem_baseBoxC`, profile radius `profRad ≤ ρ₁/2`), and
`zeroProfC (complexify w) = complexify (mkArg (argOrd w) 0 (w (Fin.last _)))` lies there too
(`zeroProfC_mem`). Analyticity: `analyticAt_re_comp` (UniformCauchyBounds.lean) for
`Z.shift`, `Z.rest` and for `Z.pot ∘ zeroProfC` (`zeroProfC` is continuous affine, the
composition is analytic on the box). Positivity: `Z.shift_real` and `Z.shift_near` give a real
value within 1/2 of 1. `rBase ≠ 0`: `Z.pot_real` at the real point above and `Z.base_ne`.
Readings: `Z.pot_read`, `Z.shift_read`, `Z.rest_read` via `argOrdC_complexify`,
`argProfC_complexify` (BranchData.lean) and `argOrdC_mkArgC`, `argProfC_mkArgC` (Basic.lean).
-/
/-- The real readings of the shift, the base value and the resonant part are
analytic on the reading domain; the shift is positive, the base value is
nonzero; they read the ordinary block, respectively the ordinary and profile
blocks. -/
theorem nz_readings (hC₁ : 1 ≤ C₁) (hρ₁ : 0 < ρ₁) :
    AnalyticOnNhd ℝ Z.rShift (L.tube (7 * ρ₁ / 8)) ∧
    AnalyticOnNhd ℝ Z.rBase (L.tube (7 * ρ₁ / 8)) ∧
    AnalyticOnNhd ℝ Z.rRest (L.tube (7 * ρ₁ / 8)) ∧
    (∀ w ∈ L.tube (7 * ρ₁ / 8), 0 < Z.rShift w) ∧
    (∀ w ∈ L.tube (7 * ρ₁ / 8), Z.rBase w ≠ 0) ∧
    (∀ w w', argOrd w = argOrd w' → Z.rBase w = Z.rBase w') ∧
    (∀ w w', argOrd w = argOrd w' → argProf w = argProf w' → Z.rShift w = Z.rShift w') ∧
    (∀ w w', argOrd w = argOrd w' → argProf w = argProf w' → Z.rRest w = Z.rRest w') := by
  have h78 : 7 * ρ₁ / 8 ≤ ρ₁ := by linarith
  have hprof : ZeroLinearization.profRad ρ₁ ρ₂ C₁ ≤ ρ₁ := by
    unfold ZeroLinearization.profRad
    exact (min_le_left _ _).trans (by linarith)
  have hbox {w : Space (N.factor.ordinaryCount + N.profiles.count + 1)}
      (hw : w ∈ L.tube (7 * ρ₁ / 8)) :
      complexify w ∈ baseBoxC (complexify ω₀) ρ₁ :=
    ZeroLinearization.complexify_mem_baseBoxC
      (hw.1.trans_le h78) (hw.2.1.trans_le hprof)
  have hpotZero : AnalyticOnNhd ℂ
      (fun w : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) =>
        Z.pot (zeroProfC w)) (baseBoxC (complexify ω₀) ρ₁) := by
    intro w hw
    exact (Z.pot_analytic _ (zeroProfC_mem hρ₁ hw)).comp (zeroProfC_analyticAt w)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have h := realReComp_analyticAt Z.shift Z.shift_analytic (hbox hw)
    change AnalyticAt ℝ (fun y => (Z.shift (complexify y)).re) w
    exact h
  · intro w hw
    have h := realReComp_analyticAt (fun z => Z.pot (zeroProfC z)) hpotZero (hbox hw)
    change AnalyticAt ℝ (fun y => (Z.pot (zeroProfC (complexify y))).re) w
    exact h
  · intro w hw
    have h := realReComp_analyticAt Z.rest Z.rest_analytic (hbox hw)
    change AnalyticAt ℝ (fun y => (Z.rest (complexify y)).re) w
    exact h
  · intro w hw
    have hmem := hbox hw
    have hnear := Z.shift_near (complexify w) hmem
    let z := Z.shift (complexify w)
    have hreal : |z.re - 1| ≤ 1 / 2 := by
      calc
        |z.re - 1| = |(z - 1).re| := by simp [Complex.sub_re, Complex.one_re]
        _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := by simpa [z] using hnear
    have hlow := (abs_le.mp hreal).1
    have hpos : 0 < z.re := by linarith
    simpa [rShift, z] using hpos
  · intro w hw hzero
    have hmem := hbox hw
    have hzeroMem := zeroProfC_mem hρ₁ hmem
    let x : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
      mkArg (argOrd w) 0 (w (Fin.last _))
    have hxEq : complexify x = zeroProfC (complexify w) := by
      dsimp [x, zeroProfC]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [complexify, mkArg, mkArgC, argOrd, argOrdC, Fin.append]
      · simp [complexify, mkArg, mkArgC, argOrd, argOrdC, Fin.append]
    have hx : complexify x ∈ baseBoxC (complexify ω₀) ρ₁ := by
      rw [hxEq]
      exact hzeroMem
    have hpotIm := Z.pot_real x hx
    have hpotNe : Z.pot (complexify x) ≠ 0 := by
      rw [hxEq]
      exact Z.base_ne (complexify w) hmem
    unfold rBase at hzero
    rw [← hxEq] at hzero
    apply hpotNe
    apply Complex.ext
    · exact hzero
    · exact hpotIm
  · intro w w' ho
    have hord : argOrdC (zeroProfC (complexify w)) =
        argOrdC (zeroProfC (complexify w')) := by
      simp only [zeroProfC, argOrdC_mkArgC, argOrdC_complexify, ho]
    have hprof' : argProfC (zeroProfC (complexify w)) =
        argProfC (zeroProfC (complexify w')) := by
      simp [zeroProfC, argProfC_mkArgC]
    unfold rBase
    exact congrArg Complex.re (Z.pot_read _ _ hord hprof')
  · intro w w' ho hp
    have hord : argOrdC (complexify w) = argOrdC (complexify w') := by
      rw [argOrdC_complexify, argOrdC_complexify, ho]
    have hprof' : argProfC (complexify w) = argProfC (complexify w') := by
      rw [argProfC_complexify, argProfC_complexify, hp]
    unfold rShift
    exact congrArg Complex.re (Z.shift_read _ _ hord hprof')
  · intro w w' ho hp
    have hord : argOrdC (complexify w) = argOrdC (complexify w') := by
      rw [argOrdC_complexify, argOrdC_complexify, ho]
    have hprof' : argProfC (complexify w) = argProfC (complexify w') := by
      rw [argProfC_complexify, argProfC_complexify, hp]
    unfold rRest
    exact congrArg Complex.re (Z.rest_read _ _ hord hprof')

end NonzeroLinearization

end Hilbert16.BoxKernels
