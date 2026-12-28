import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `MonomialPacket`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Symbols`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A raw monomial's tree is constructed by finite later-rate translations.
The leading formal monomial has coefficient one; its corrections are strict
positive increments. No background of a current shift is frozen.
Source: 04-calculus.tex:315–354. -/
structure MonomialPacket (C : PacketCore Tag F n b) (γ : Space m) where
  core : PacketCore Tag F n b
  data : PacketData core
  path_supply : PacketPathSupply core data
  evaluationMap : PreparedPacketEvaluationMap C core
  free_domain : core.freeDomain = C.freeDomain
  actual : PacketLateralCentralFormula C core
    (fun sign => PacketFormula.normalization sign C.firstBand (fun i => -γ i))
  real_identity : ∀ x hx, (core.realCentral x hx).value =
    Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp
      (C.realLogarithm x (actual.restriction.real_subset hx) i).value)
  formalUnit : PairedArray m n b
  unit_positive : formalUnit.IsPositive
  unit_constant : ∀ sign, (formalUnit sign).coeff 0 = 1
  formal : ∀ sign, (core.tree.array sign).toHahnSeries =
    HahnSeries.single (exponentOfCoordinates m γ) 1 * (formalUnit sign).toHahnSeries
