import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixTerminal
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.SimpleZero.Readings
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Damped mixed letters along actual paths

At actual endpoints the letter's endpoint arguments are the realized factor
arguments, its clocks, profiles and linear states are the readings of the
linearized form, and along an actual path segment with admitted ends the
mismatch vanishes by the damped transfer of actual linear states.
Source: 10-terminal.tex:220–252.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

theorem zArgAt_actual (p : Space a) (y : Plane) (hτ : 0 < y.1) :
    zArgAt N (fun j => N.profiles.coefficient j p) (N.factor.ordinary p) y.1 y.2 =
      boxArg N p y := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp [zArgAt, mkArg, boxArg, ScalarFactor.arguments]
    · simp only [zArgAt, mkArg, boxArg, ScalarFactor.arguments, Fin.append_left,
        Fin.append_right, ScalarProfiles.value]
      simp only [Real.rpow_eq_pow]
      rw [Real.rpow_def_of_pos hτ, Real.one_rpow, mul_one, mul_comm (Real.log y.1)]
  · simp [zArgAt, mkArg, boxArg, ScalarFactor.arguments]

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

theorem argL_letter (V : PolynomialVectorField) (hV : V.DegreeLE d) (eL eR : Plane)
    (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base) :
    mixArgL N L0 i (Fin.append (letterParam L0 N V) (endpointPair eL eR)) =
      boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V) (planeCoordinates eL))) := by
  unfold mixArgL
  rw [rdC_letter, rdO_letter, rdClockL_letter L0 N V i eL eR hV hL hdL,
    rdStateL_letter L0 N V i eL eR hV hL hdL]
  exact zArgAt_actual _ _ (P.positive_clock _ hL)

theorem argR_letter (V : PolynomialVectorField) (hV : V.DegreeLE d) (eL eR : Plane)
    (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base) :
    mixArgR N L0 j (Fin.append (letterParam L0 N V) (endpointPair eL eR)) =
      boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V) (planeCoordinates eR))) := by
  unfold mixArgR
  rw [rdC_letter, rdO_letter, rdClockR_letter L0 N V j eL eR hV hR hdR,
    rdStateR_letter L0 N V j eL eR hV hR hdR]
  exact zArgAt_actual _ _ (P.positive_clock _ hR)

theorem thetaOf_actual (V : PolynomialVectorField) (γ : ℝ → Plane) (s : ℝ) :
    thetaOf Fm (chartAlong P V γ s).1 (boxArg N (A.parameter V) (chartAlong P V γ s)) =
      Fm.clockAt V γ s := rfl

theorem yOf_actual (V : PolynomialVectorField) (γ : ℝ → Plane) (s : ℝ) :
    yOf Fm (fun j => N.profiles.coefficient j (A.parameter V)) (chartAlong P V γ s).1
      (boxArg N (A.parameter V) (chartAlong P V γ s)) = Fm.profAt V γ s := by
  funext jj
  simp only [yOf, SimpleZeroForm.profAt, SimpleZeroForm.clockAt, mul_add, Real.exp_add]
  ring

/-- Along an actual path segment with admitted ends the mismatch vanishes. -/
theorem mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hαβ : α < β) (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)) ∈ G.base L0 i j) :
    G.mismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) = 0 := by
  set xl := Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)) with hxl
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hch := (chartSet_letter_iff L0 N V i j (γ α) (γ β)).mp hb.1.1.1
  have hAL := argL_letter (N := N) L0 i V hV (γ α) (γ β) (hreg α hα) hch.1
  have hAR := argR_letter (N := N) L0 j V hV (γ α) (γ β) (hreg β hβ) hch.2
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV (hreg α hα) hch.1
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV (hreg β hβ) hch.2
  have hballL : mixArgL N L0 i xl ∈ ball G.cL (2 * G.ρL) :=
    ball_subset_ball (by linarith [G.ρL_pos]) hb.1.2.1.1
  have hballR : mixArgR N L0 j xl ∈ ball G.cR (2 * G.ρR) :=
    ball_subset_ball (by linarith [G.ρR_pos]) hb.1.2.2
  have hsuppα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ Fm.supp := by
    apply Fm.supp_dom _ (hreg α hα)
    rw [append_castAdd_param, ← hAL]
    exact hb.1.2.1.2
  have hsup := Fm.supp_path V hV γ α β hγ hreg hsuppα
  have hkd : G.kargs L0 i j xl ∈ G.M.domain := hb.2
  have hyα : yOf Fm (fun j => N.profiles.coefficient j (A.parameter V))
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (γ α)))).1
      (boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (γ α))))) =
      Fm.profAt V γ α := yOf_actual V γ α
  have hyβ : yOf Fm (fun j => N.profiles.coefficient j (A.parameter V))
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (γ β)))).1
      (boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (γ β))))) =
      Fm.profAt V γ β := yOf_actual V γ β
  unfold mismatch
  rw [DampedRoom.kernel_transfer]
  unfold kargs output lenOf argIn argOut tauIn tauOut at *
  rw [rdB_letter, rdC_letter, rdO_letter] at *
  cases hf : G.fwd
  · simp only [hf, Bool.false_eq_true, ite_false] at hkd ⊢
    rw [hAL, hAR, hτL, hτR] at hkd ⊢
    rw [hAR] at hballR
    rw [mul_assoc (N.amplitude (A.parameter V)) G.s0, G.sign_R _ hballR] at hkd ⊢
    rw [hyα, hyβ] at hkd ⊢
    have h := simple_zero_mixed_transfer Fm G.κ G.κ_sq G.ω0 G.hω0 G.M V hV γ α β hγ hsup hβ hα
      hαβ.ne' (G.damp_R _ hballR) hkd
    rw [sub_eq_zero]
    exact h.symm
  · simp only [hf, ite_true] at hkd ⊢
    rw [hAL, hAR, hτL, hτR] at hkd ⊢
    rw [hAL] at hballL
    rw [mul_assoc (N.amplitude (A.parameter V)) G.s0, G.sign_L _ hballL] at hkd ⊢
    rw [hyα, hyβ] at hkd ⊢
    have h := simple_zero_mixed_transfer Fm G.κ G.κ_sq G.ω0 G.hω0 G.M V hV γ α β hγ hsup hα hβ
      hαβ.ne (G.damp_L _ hballL) hkd
    rw [sub_eq_zero]
    exact h.symm

end MixData

end Hilbert16.BoxKernels
