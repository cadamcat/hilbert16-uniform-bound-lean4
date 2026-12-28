import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWeight
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketAnalyticCoefficient
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Filter Set
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- A finite list of complex coordinate derivatives stays holomorphic at a
point where the original function is holomorphic. -/
private theorem analyticAt_coordinateJet {s : ℕ} (word : List (Fin s))
    {f : ComplexSpace s → ℂ} {z : ComplexSpace s} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (analyticCoordinateJet word f) z := by
  induction word with
  | nil => exact hf
  | cons i rest ih =>
      change AnalyticAt ℂ
        (fun x => fderiv ℂ (analyticCoordinateJet rest f) x (Pi.single i 1)) z
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp ih.fderiv

/-- The ordinary limiting tuple is holomorphic at the complex base point,
coordinate by coordinate. -/
private theorem analyticAt_packetLimitTuple :
    AnalyticAt ℂ (packetLimitTuple B) (fun j => (b j : ℂ)) := by
  refine AnalyticAt.pi fun i => ?_
  exact (B i).zero.analytic (fun j => (b j : ℂ)) (B i).zero.contains_germ

/-- Real ordinary coordinates, included into the complex ordinary space. -/
private def realToComplex (n : ℕ) : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)

private theorem realToComplex_apply {n : ℕ} (t : Space n) :
    realToComplex n t = fun j => (t j : ℂ) := by
  ext j
  simp [realToComplex, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply]

/-- The scaled coordinate jet of `H`, evaluated on the ordinary limiting
tuple, is real analytic at the ordinary base. -/
private theorem analyticAt_coefficientJetFactor (H : RegularPacketOperation A B)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s) :
    AnalyticAt ℝ
      (fun t : Space n =>
        (1 / (word.length.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) H.value
            (packetLimitTuple B (fun j => (t j : ℂ)))) b := by
  have hι : AnalyticAt ℝ (⇑(realToComplex n)) b := (realToComplex n).analyticAt b
  have hbase : realToComplex n b = fun j => (b j : ℂ) := realToComplex_apply b
  have hL : AnalyticAt ℝ (packetLimitTuple B) (realToComplex n b) := by
    rw [hbase]
    exact analyticAt_packetLimitTuple.restrictScalars
  have hJ : AnalyticAt ℝ (analyticCoordinateJet (List.ofFn color) H.value)
      (packetLimitTuple B (realToComplex n b)) := by
    rw [hbase]
    exact (analyticAt_coordinateJet (List.ofFn color)
      (H.analytic _ H.limiting_tuple)).restrictScalars
  have hcomp : AnalyticAt ℝ
      (analyticCoordinateJet (List.ofFn color) H.value ∘ packetLimitTuple B ∘
        ⇑(realToComplex n)) b :=
    (hJ.comp hL).comp hι
  have hscaled : AnalyticAt ℝ
      ((fun _ : Space n => (1 / (word.length.factorial : ℂ))) *
        (analyticCoordinateJet (List.ofFn color) H.value ∘ packetLimitTuple B ∘
          ⇑(realToComplex n))) b :=
    analyticAt_const.mul hcomp
  have hEq :
      (fun t : Space n =>
        (1 / (word.length.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) H.value
            (packetLimitTuple B (fun j => (t j : ℂ)))) =
      (fun _ : Space n => (1 / (word.length.factorial : ℂ))) *
        (analyticCoordinateJet (List.ofFn color) H.value ∘ packetLimitTuple B ∘
          ⇑(realToComplex n)) := by
    funext t
    simp [Pi.mul_apply, Function.comp_apply, realToComplex_apply]
  rw [hEq]
  exact hscaled

private theorem coefficientJetFactor_mem (H : RegularPacketOperation A B)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s) :
    ((fun t : Space n =>
        (1 / (word.length.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) H.value
            (packetLimitTuple B (fun j => (t j : ℂ)))) : Germ (𝓝 b) ℂ) ∈
      complexAnalyticGermSubring b :=
  ⟨fun t =>
      (1 / (word.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn color) H.value
          (packetLimitTuple B (fun j => (t j : ℂ))),
    rfl, analyticAt_coefficientJetFactor H word color⟩

private theorem analyticCoefficientWeight_mem (H : RegularPacketOperation A B)
    (sign : Bool) (word : List (Retest.FlagExponent m))
    (color : Fin word.length → Fin s) :
    analyticCoefficientWeight H sign word color ∈ complexAnalyticGermSubring b := by
  unfold analyticCoefficientWeight
  refine (complexAnalyticGermSubring b).mul_mem ?_ ?_
  · exact coefficientJetFactor_mem H word color
  · refine (complexAnalyticGermSubring b).prod_mem ?_
    intro q _hq
    exact SetLike.coe_mem _

/-- Each fixed colored Taylor word has an analytic ordinary germ. The
coordinate derivatives of `H` are analytic near its limiting tuple, and
`B` supplies analytic representatives of that tuple. Compose locally,
then use the analytic-germ subring's finite products and sums. No room is
chosen simultaneously for all words or all derivative orders.
Source: `04-calculus.tex:280–285,623–652`. -/
theorem packetAnalyticCoefficient_analytic (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    packetAnalyticCoefficient H sign ν ∈ complexAnalyticGermSubring b := by
  unfold packetAnalyticCoefficient
  refine (complexAnalyticGermSubring b).sum_mem ?_
  intro word _hword
  refine (complexAnalyticGermSubring b).sum_mem ?_
  intro color _hcolor
  exact analyticCoefficientWeight_mem H sign word color

end Hilbert16.AnalyticOperations
