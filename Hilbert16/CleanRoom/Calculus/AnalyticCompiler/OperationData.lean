import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
/-! # The ordinary data of an analytic substitution

The compiler uses each operand's ordinary zero representative, with agreement of the two
signed zero germs. The family's bounds and its requested derivatives are supplied separately.
Source: `04-calculus.tex:569–586,623–652`. -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}

/-- One holomorphic representative of the paired zero germ of an operand. -/
structure ZeroCoefficientData (C : PacketCore Tag F n b) where
  zero : OrdinaryCoefficient n b ((C.tree.array true).coeff 0)
  zero_germs : (C.tree.array true).coeff 0 = (C.tree.array false).coeff 0

/-- The actual positive operand's coefficient at exponent zero represents its paired zero germ. -/
def ZeroCoefficientData.ofCoefficients
    (agree : (C.tree.array true).coeff 0 = (C.tree.array false).coeff 0) : ZeroCoefficientData C where
  zero :=
    { domain := (C.coefficient true 0).domain
      domain_open := (C.coefficient true 0).domain_open
      contains_germ := (C.coefficient true 0).contains_germ
      value := (C.coefficient true 0).value
      analytic := (C.coefficient true 0).analytic
      coefficient_germ := by
        simpa only [exponentOfCoordinates_zero] using (C.coefficient true 0).coefficient_germ }
  zero_germs := agree

/-- The tuple of ordinary zero representatives. -/
def ordinaryLimitTuple (B : ∀ i, ZeroCoefficientData (A.core i)) (x : ComplexSpace n) : ComplexSpace s :=
  fun i => (B i).zero.value x

/-- A fixed holomorphic map on a neighbourhood of the tuple of ordinary limits. -/
structure RegularOperation (A : PacketTuple C s) (B : ∀ i, ZeroCoefficientData (A.core i)) where
  domain : Set (ComplexSpace s)
  domain_open : IsOpen domain
  value : ComplexSpace s → ℂ
  analytic : AnalyticOnNhd ℂ value domain
  limiting_tuple : ordinaryLimitTuple B (fun j => (b j : ℂ)) ∈ domain

/-- One colored term of the finite Taylor formula. -/
def analyticCoefficientSummand {B : ∀ i, ZeroCoefficientData (A.core i)} (H : RegularOperation A B)
    (sign : Bool) (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s) : Germ (𝓝 b) ℂ :=
  ((fun t : Space n =>
    (1 / (word.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn color) H.value (ordinaryLimitTuple B (fun j => (t j : ℂ)))) :
        Germ (𝓝 b) ℂ) *
    ∏ q : Fin word.length,
      (((A.core (color q)).tree.array sign).coeff (word.get q) : Germ (𝓝 b) ℂ)

/-- The analytic coefficient before certification of its ordinary germ and support. -/
def analyticCoefficientSum {B : ∀ i, ZeroCoefficientData (A.core i)} (H : RegularOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) : Germ (𝓝 b) ℂ :=
  ∑ word ∈ analyticCoefficientWords A sign ν,
    ∑ color : Fin word.length → Fin s, analyticCoefficientSummand H sign word color

end Hilbert16.AnalyticOperations
