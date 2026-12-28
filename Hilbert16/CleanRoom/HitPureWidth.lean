import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FlagWidth
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The unpowered width monomial along earlier input maps

The limiting unit is read from the actual formula before the
transverse substitution. On every subsequent sequence the unit
has the same limit and the strict monomial tends to zero.
Source: `05-elimination.tex:120–131,156–173,233–245,283–302`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {γ ν : Space I.m} {v : StageWidth I} (h : I.Earlier E)

theorem strict_decay (strict : 0 < exponentOfCoordinates I.m ν) :
    Tendsto (monomialValue I.field ν ∘ I.inputAt E h ∘ E.anchors.point) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have dom : ∀ᶠ i in atTop, I.inputAt E h (E.anchors.point i) ∈ I.field.core.realDomain :=
    Eventually.of_forall (fun i => h.inside _ (E.anchors.admissible i))
  refine h.tracks_anchors.test dom (fun x => dist (monomialValue I.field ν x) 0 < ε) ?_
  intro B
  simpa only [Function.comp_apply, RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue] using
    Metric.tendsto_nhds.mp (strict_monomial_decay I.field B strict) ε hε

theorem unit_limit (calculus : Packages.FormulaPacketClosure source) (reg : v.Regular I) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (I.history.value v.unit ∘ I.inputAt E h ∘ E.anchors.point) atTop (𝓝 c) := by
  obtain ⟨ok, result, _⟩ := (calculus.1 I).1 v.unit reg.1
  obtain ⟨c, hc, lim⟩ := reg.2.2
  exact ⟨c, hc, I.history.tendsto_value_tracking v.unit ok (result.2.2.2 reg.2.1) result.1
    h.tracks_anchors (Eventually.of_forall fun i => h.inside _ (E.anchors.admissible i))
    (lim.comp h.tracks_anchors.1)⟩

theorem pure_width_moderate (calculus : Packages.FormulaPacketClosure source) (reg : v.Regular I)
    (power : ℕ) {w : ℕ → ℝ}
    (scale : ∀ i, v.current I (I.inputAt E h (E.anchors.point i)) ^ power = w i)
    (test : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point) w) :
    Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (monomialValue I.field v.exponent ∘ I.inputAt E h ∘ E.anchors.point) := by
  obtain ⟨c, hc, unit⟩ := h.unit_limit calculus reg
  refine Factors.moderate.remove_unit (ν := v.exponent) (p := power) hc unit
    (h.strict_decay v.strict) (fun i => ?_) test
  rw [← scale, Width.current_product, RealPacketField.monomial, exponentCoordinates_ofCoordinates]
  rfl

#print axioms strict_decay
#print axioms unit_limit
#print axioms pure_width_moderate

end Hilbert16.CleanRoom.Endpoint.Earlier
