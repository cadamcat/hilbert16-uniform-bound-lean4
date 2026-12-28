import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticReplay
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionGerm
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparedGerm
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # An earlier unit retains its full leading coefficient, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `04-calculus.tex:561–586`, -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {p : CommonInputs U E R.mode.fresh} {time : ℕ → ℕ}
  {f : U.Expression} {g : E.Expression}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem OrdinaryComparison.correction_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h hk p pw) (one : 1 ≤ accuracy)
    (equation : R.openingEquation h time)
    (old : Correction U (some f)) (valid : Stage.wellFormed E.slots E.anchors g)
    (near : R.OrdinaryComparison p accuracy (U.history.value f) (E.history.value g)) :
    Correction E (some g) := by
  obtain ⟨u, eq, adm, ok, pos, coeff⟩ := old
  obtain rfl := eq_of_heq eq
  obtain ⟨_, tr⟩ := test.2.2.2.2.2.2
  obtain ⟨ok', pos', _⟩ := near.storable calculus equation one tr test.admitted adm ok pos valid
  obtain ⟨L⟩ := U.history.formula_limit u ok pos
  obtain ⟨M⟩ := E.history.formula_limit g ok' pos'
  have compare := near.germ_sel calculus test one ok pos ok' L M
  refine ⟨g, HEq.rfl, valid, ok', pos', fun sign => ?_⟩
  have oldOne := coeff sign
  rw [L.zero_coefficient] at oldOne
  have eqOld : ((fun t : Space U.n => (L.value t : ℂ)) : Germ (𝓝 U.b) ℂ) =
      ((fun _ : Space U.n => (1 : ℂ)) : Germ (𝓝 U.b) ℂ) := congrArg Subtype.val oldOne
  rw [M.zero_coefficient]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have continuous : Continuous (fun t : Space E.n => t ∘ p.ordinary) :=
    continuous_pi fun i => continuous_apply (p.ordinary i)
  have oldHits := continuous.tendsto E.b
  rw [show E.b ∘ p.ordinary = U.b from funext p.base] at oldHits
  filter_upwards [compare, oldHits.eventually (Germ.coe_eq.mp eqOld)] with t ht hu
  exact (congrArg Complex.ofReal ht).trans hu

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.OrdinaryComparison.correction_sel
