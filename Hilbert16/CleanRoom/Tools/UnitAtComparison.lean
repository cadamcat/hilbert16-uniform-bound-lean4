import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Unit
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A unit at the old chart is a unit at the compared chart

A comparison at its stage retests the coefficient arrays of the old slots: the
first nonzero paired exponent of a retained slot is the raised old one, and its
coefficient is the old coefficient read through the retained ordinary inputs.
The old coefficient at the first exponent is the constant coefficient of the
normalizing division, nonzero at the limiting hit when the old slot is a unit;
read at the new base it has the same value. So the retained slot is a unit at
the new chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:627–635,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A unit of the old chart is a unit of the compared chart in its retained
slot. -/
theorem Endpoint.UnitAt.of_sameStage (calculus : Packages.FormulaPacketClosure source)
    {V K : Endpoint source} {p : Retention V K} {s : ℕ → ℕ} (h : p.SameStage s) {i : Fin (V.d+1)}
    (unit : V.UnitAt i) : K.UnitAt (p.slot i) := by
  obtain ⟨hz, ok, _, lim⟩ := unit
  obtain ⟨_, _, _, _, coeff, _⟩ := Endpoint.leading_normalization calculus V i hz
  have arr := h.2.2.2.2 i
  have hz' := arr.nonzero hz
  apply K.unit_of_first (p.slot i) calculus hz'
  intro sign
  rw [arr.first hz hz']
  set μ := V.firstExponent i hz with hμ
  set f : Germ (𝓝 V.b) ℂ := (((V.slots i).core.tree.array sign).coeff μ : Germ (𝓝 V.b) ℂ) with hf
  have old : Germ.value f ≠ 0 := by
    have c := (lim sign).1
    have e := coeff sign
    rw [e] at c
    exact c
  have eq := arr.1 sign (exponentCoordinates V.m μ)
  simp only [exponentOfCoordinates_coordinates] at eq
  have key : (((K.slots (p.slot i)).core.tree.array sign).coeff (raiseExponent p.node μ) : Germ (𝓝 K.b) ℂ) =
      ((Quotient.out f ∘ coordinateSelector (𝕜 := ℝ) p.ordinary) : Germ (𝓝 K.b) ℂ) := eq
  rw [key]
  have sel : coordinateSelector (𝕜 := ℝ) p.ordinary K.b = V.b := funext p.base
  change (Quotient.out f) (coordinateSelector (𝕜 := ℝ) p.ordinary K.b) ≠ 0
  rw [sel]
  have hout : ((Quotient.out f : Space V.n → ℂ) : Germ (𝓝 V.b) ℂ) = f := Quotient.out_eq f
  intro zero
  apply old
  rw [← hout]
  exact zero

#print axioms Endpoint.UnitAt.of_sameStage

end Hilbert16.CleanRoom
