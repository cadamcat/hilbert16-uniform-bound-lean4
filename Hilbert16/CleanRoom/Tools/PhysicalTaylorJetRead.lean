import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.FlagSequences.ExponentTransport
/-! # The independent directional derivatives of the prescribed quotient -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.EliminationCharts
open scoped Topology ContDiff

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- A prescribed monomial and its inverse are analytic throughout
the admitted independent chart. -/
theorem monomial_analyticAt (E : Endpoint source) (γ : Space E.m)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    AnalyticAt ℝ (monomialValue E.field γ) x := by
  have analytic := analyticAt_rexp.comp (log_monomial_analytic E.field γ x hx)
  have read : (fun y => Real.exp ((Real.log ∘ monomialValue E.field γ) y)) =
      monomialValue E.field γ := by
    funext y
    simp only [Function.comp_apply,monomialValue,Real.log_exp]
  change AnalyticAt ℝ (fun y => Real.exp ((Real.log ∘ monomialValue E.field γ) y)) x at analytic
  rwa [read] at analytic

/-- A pure width is an actual analytic monomial on the entire
admitted chart, even when its normalizing scale is vanishing. -/
theorem pure_width_analyticAt (E : Endpoint source) (w : StageWidth E)
    (pure : w.unit = .const 1) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    AnalyticAt ℝ (w.current E) x := by
  have eq : w.current E = monomialValue E.field w.exponent := funext (Width.current_of_pure pure)
  rw [eq]
  exact E.monomial_analyticAt _ _ hx

/-- The actual scalar divided by a prescribed monomial is an
analytic real function on the chart; its positivity as a packet
is a separate boundedness test. -/
theorem chosen_division_analyticAt (E : Endpoint source) (i : Fin (E.d+1))
    (γ : Space E.m) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    AnalyticAt ℝ (E.history.value (.mul (.base i) (.monomial (-γ)))) x := by
  have domain : (E.slots i).core.realDomain = E.field.core.realDomain := E.history.ready.2.2.2 _
  have an := (E.slots i).analytic x (domain.symm ▸ hx)
  have monomial := E.monomial_analyticAt γ x hx
  have eq : E.history.value (.mul (.base i) (.monomial (-γ))) =
      fun y => (E.slots i).value y / monomialValue E.field γ y :=
    funext (E.chosen_division_value i γ)
  rw [eq]
  exact an.div monomial (Real.exp_ne_zero _)

end Endpoint

namespace InductionCases
variable {X Y W U E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- Derivatives of the prescribed quotient in the fresh independent
ordinary variable are exactly the scalar curve derivatives through
the retained physical regular inverse and its actual width. -/
theorem physical_taylor_jet_read {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}
    (axisH : axis X i p Y z) (prior : Y.Earlier W)
    (C : Segment X X W) (plain : C.Plain) (Ch : C.Hits)
    (V : Segment W U E) (Vh : V.Hits)
    (width : StageWidth U) (pure : width.unit = .const 1) (j : Fin E.n) :
    ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (γ : Space E.m),
      γ = extendScaleCoefficient V.oldNodeEmbedding
          (extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz))) +
            p • (width.exponent ∘ Fin.cast V.sameFlag.symm) ∧
      ∀ a q, ambientJet (List.replicate q (Fin.castAdd E.k j))
          (E.history.value (.mul (.base (V.outputSlot (C.outputSlot i Ch.slots) Vh.slots)) (.monomial (-γ))))
          (E.anchors.point a) =
        iteratedDeriv q (fun t : ℝ =>
          let x := E.anchors.point a + t • Pi.single (Fin.castAdd E.k j) 1
          (Y.slots (Fin.last Y.d)).value (Y.inputAt W prior (V.input x)) /
            width.current U (V.atStart x) ^ p) 0 := by
  obtain ⟨nz,γ,read,value⟩ := physical_taylor_normalization axisH prior C plain Ch V Vh width pure
  refine ⟨nz,γ,read,fun a q => ?_⟩
  let f := E.history.value (.mul (.base (V.outputSlot (C.outputSlot i Ch.slots) Vh.slots)) (.monomial (-γ)))
  let dir : Space (E.n+E.k) := Pi.single (Fin.castAdd E.k j) 1
  let line (t : ℝ) := E.anchors.point a + t • dir
  have an : AnalyticAt ℝ f (E.anchors.point a) :=
    E.chosen_division_analyticAt _ γ _ (E.anchors.admissible a)
  have lineAn : AnalyticAt ℝ line 0 := by
    change AnalyticAt ℝ (fun t : ℝ => E.anchors.point a + ((ContinuousLinearMap.id ℝ ℝ).smulRight dir) t) 0
    exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  have equal : f ∘ line =ᶠ[𝓝 0] fun t =>
      (Y.slots (Fin.last Y.d)).value (Y.inputAt W prior (V.input (line t))) /
        width.current U (V.atStart (line t)) ^ p := by
    have inside : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ E.field.core.realDomain := by
      apply lineAn.continuousAt.tendsto.eventually
      apply E.field.core.realDomain_open.mem_nhds
      rw [show line 0 = E.anchors.point a by simp [line]]
      exact E.anchors.admissible a
    filter_upwards [inside] with t ht
    exact value (line t) ht
  change ambientJet (List.replicate q (Fin.castAdd E.k j)) f (E.anchors.point a) = _
  rw [ambientJet_replicate an,← iteratedDeriv_directional f (E.anchors.point a) dir q an.contDiffAt]
  exact equal.iteratedDeriv_eq q

#print axioms Endpoint.monomial_analyticAt
#print axioms Endpoint.pure_width_analyticAt
#print axioms Endpoint.chosen_division_analyticAt
#print axioms physical_taylor_jet_read

end InductionCases
end Hilbert16.CleanRoom
