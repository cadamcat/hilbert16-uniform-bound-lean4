import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontArguments
import Hilbert16.CleanRoom.FrontComparison
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.FrontSpecial
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.FrontComparison
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common analytic argument profiles, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:408–418,474–493,970–978`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw accuracy s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {p : CommonInputs U E R.mode.fresh} {time : ℕ → ℕ}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → U.Expression} {gs : Fin s → E.Expression}

private theorem argument_packets (calculus : Packages.FormulaPacketClosure source)
    (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs)) :
    ∃ ok : ∀ i, (U.history.packet (fs i)).isSome,
      ∀ i, ((U.history.packet (fs i)).get (ok i)).Positive := by
  obtain ⟨_, _, _, ready, bound, _⟩ := adm
  have each (i : Fin s) : ∃ ok : (U.history.packet (fs i)).isSome,
      ((U.history.packet (fs i)).get ok).Positive := by
    obtain ⟨ok, result, _⟩ := (calculus.1 U).1 (fs i) (ready i)
    exact ⟨ok, result.2.2.2 (bound i)⟩
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec⟩

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem OrdinaryComparison.arguments_front_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h hk p pw) (one : 1 ≤ accuracy)
    (eq : R.openingEquation h time) (thick : R.mode.fresh = 1) (clock : Tendsto time atTop atTop)
    (old : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    (new : Stage.wellFormed E.slots E.anchors (.analytic s G O gs))
    (near : ∀ i, R.OrdinaryComparison p accuracy (U.history.value (fs i)) (E.history.value (gs i))) :
    (AnalyticSite.mk E ⟨s, G, O, gs⟩).profile =
      (AnalyticSite.mk U ⟨s, G, O, fs⟩).profile.map (AnalyticProfile.front R.mode.baseValue) := by
  obtain ⟨ok, pos⟩ := argument_packets (fs := fs) calculus old
  obtain ⟨ok', pos'⟩ := argument_packets (fs := gs) calculus new
  rw [AnalyticSite.profile_values G O ok', AnalyticSite.profile_values G O ok, Option.map_some]
  congr 1
  have size := p.count.trans (congrArg (U.n + ·) thick)
  have keep (i : Fin U.n) := (test.2.1 i).trans (congrArg (· + i.val) thick)
  exact (front_tuples R.mode.baseValue p.ordinary p.base size keep (eq.first thick clock)
    (f := fun i side => (((U.history.packet (fs i)).get (ok i)).core.tree.array side).coeff 0)
    (g := fun i side => (((E.history.packet (gs i)).get (ok' i)).core.tree.array side).coeff 0)
    (fun i => (near i).coefficients calculus test.toTestInputs one (ok i) (pos i) (ok' i) (pos' i))).2

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.OrdinaryComparison.arguments_front_sel
