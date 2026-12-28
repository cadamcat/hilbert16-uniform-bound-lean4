import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWeight
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketAnalyticCoefficient
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Holomorphic representatives of analytic substitution coefficients -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

private def realGermHom (n : ℕ) (b : Space n) :
    (ComplexSpace n → ℂ) →+* Germ (𝓝 b) ℂ :=
  (Germ.coeRingHom (𝓝 b)).comp
    { toFun := fun f t => f (fun j => (t j : ℂ))
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

private theorem analyticAt_jet (word : List (Fin s))
    {f : ComplexSpace s → ℂ} {z : ComplexSpace s} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (analyticCoordinateJet word f) z := by
  induction word with
  | nil => exact hf
  | cons i rest ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp ih.fderiv

private def coefficientJetValue (H : RegularPacketOperation A B)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s) :
    ComplexSpace n → ℂ := fun x =>
  (1 / (word.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn color) H.value (packetLimitTuple B x)

/-- The finite colored coefficient formula evaluated on the original
holomorphic ordinary coefficient representatives. -/
def analyticCoefficientValue (H : RegularPacketOperation A B) (sign : Bool)
    (ν : Retest.FlagExponent m) : ComplexSpace n → ℂ :=
  ∑ word ∈ analyticCoefficientWords A sign ν,
    ∑ color : Fin word.length → Fin s,
      coefficientJetValue H word color *
        ∏ q : Fin word.length,
          ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value

/-- Each finite coefficient formula is holomorphic at the complex ordinary
base point; only finitely many original coefficient domains are involved. -/
theorem analyticCoefficientValue_analyticAt (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    AnalyticAt ℂ (analyticCoefficientValue H sign ν) (fun j => (b j : ℂ)) := by
  have htuple : AnalyticAt ℂ (packetLimitTuple B) (fun j => (b j : ℂ)) :=
    AnalyticAt.pi fun i => (B i).zero.analytic _ (B i).zero.contains_germ
  unfold analyticCoefficientValue
  apply Finset.analyticAt_sum
  intro word _
  apply Finset.analyticAt_sum
  intro color _
  apply AnalyticAt.mul
  · exact analyticAt_const.mul
      ((analyticAt_jet (List.ofFn color) (H.analytic _ H.limiting_tuple)).comp htuple)
  · apply Finset.analyticAt_prod
    intro q _
    exact ((A.core (color q)).coefficient sign
      (exponentCoordinates m (word.get q))).analytic _
        ((A.core (color q)).coefficient sign
          (exponentCoordinates m (word.get q))).contains_germ

private theorem inputCoefficient_germ (sign : Bool) (i : Fin s)
    (ν : Retest.FlagExponent m) :
    realGermHom n b ((A.core i).coefficient sign (exponentCoordinates m ν)).value =
      (((A.core i).tree.array sign).coeff ν : Germ (𝓝 b) ℂ) := by
  change ((fun t : Space n => ((A.core i).coefficient sign
    (exponentCoordinates m ν)).value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
  simpa only [exponentOfCoordinates_coordinates] using
    ((A.core i).coefficient sign (exponentCoordinates m ν)).coefficient_germ

/-- Restricting the finite holomorphic formula to real ordinary inputs
gives exactly the prescribed analytic coefficient germ. -/
theorem analyticCoefficientValue_germ (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    ((fun t : Space n => analyticCoefficientValue H sign ν (fun j => (t j : ℂ))) :
      Germ (𝓝 b) ℂ) = packetAnalyticCoefficient H sign ν := by
  change realGermHom n b (analyticCoefficientValue H sign ν) = _
  unfold analyticCoefficientValue packetAnalyticCoefficient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro word _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro color _
  change realGermHom n b
      (coefficientJetValue H word color * ∏ q : Fin word.length,
        ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value) =
    realGermHom n b (coefficientJetValue H word color) *
      ∏ q : Fin word.length,
        (((A.core (color q)).tree.array sign).coeff (word.get q) : Germ (𝓝 b) ℂ)
  rw [map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  exact inputCoefficient_germ sign (color q) (word.get q)

/-- Select an open holomorphic ordinary representative of each exact
analytic coefficient. Domains are chosen coefficient by coefficient. -/
def analyticOrdinaryCoefficient (H : RegularPacketOperation A B) (sign : Bool)
    (ν : Retest.FlagExponent m) :
    OrdinaryCoefficient n b ((analyticFormalArray H sign).coeff ν) := by
  let hf := analyticCoefficientValue_analyticAt H sign ν
  let hU := mem_nhds_iff.mp hf.eventually_analyticAt
  exact
    { domain := hU.choose
      domain_open := hU.choose_spec.2.1
      contains_germ := hU.choose_spec.2.2
      value := analyticCoefficientValue H sign ν
      analytic := fun _ hx => hU.choose_spec.1 hx
      coefficient_germ := analyticCoefficientValue_germ H sign ν }

/-- The selected representative retains the actual finite formula. -/
theorem analyticOrdinaryCoefficient_value (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    (analyticOrdinaryCoefficient H sign ν).value = analyticCoefficientValue H sign ν := rfl

end Hilbert16.AnalyticOperations
