import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedStore
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LimitsAdmissible
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryAdmission
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Admission of the corrected analytic arguments

The comparison with the old argument gives its real bound
before forming the outer operation. The same proof gives the
old limit tuple, with no change of the analytic determination.
Source: `05-elimination.tex:319–328,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k e r s accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {clock time : ℕ → ℕ} {h : I.Earlier E} {p : CommonInputs U E R.mode.fresh}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → PacketFormula (U.d + 1) U.n U.m U.k}
  {gs : Fin s → PacketFormula (E.d + 1) E.n E.m E.k}

theorem OrdinaryComparison.analytic (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (one : 1 ≤ accuracy)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) clock)
    (inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain)
    (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    (valid : ∀ j, Stage.wellFormed E.slots E.anchors (gs j))
    (near : ∀ j, R.OrdinaryComparison p accuracy (U.history.value (fs j)) (E.history.value (gs j))) :
    Stage.wellFormed E.slots E.anchors (.analytic s G O gs) := by
  obtain ⟨op, hol, real, old, bound, z, hz, lim⟩ := adm
  obtain ⟨re, limit⟩ := real_limit lim
  have each (j : Fin s) :=
    (near j).transfer calculus equation one track inside (fs j) (old j) (bound j)
      (tendsto_pi_nhds.mp limit j)
  refine ⟨op, hol, real, valid, fun j => (each j).1, z, hz, ?_⟩
  rw [← re]
  exact tendsto_pi_nhds.mpr fun j => (Complex.continuous_ofReal.tendsto _).comp (each j).2

theorem OrdinaryComparison.storable (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (one : 1 ≤ accuracy)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) clock)
    (inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain)
    {f : PacketFormula (U.d + 1) U.n U.m U.k} {g : PacketFormula (E.d + 1) E.n E.m E.k}
    (adm : Stage.wellFormed U.slots U.anchors f)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive)
    (valid : Stage.wellFormed E.slots E.anchors g)
    (near : R.OrdinaryComparison p accuracy (U.history.value f) (E.history.value g)) :
    ∃ (ok' : (E.history.packet g).isSome) (_ : ((E.history.packet g).get ok').Positive),
      Stage.canStore E.slots E.anchors g ok' := by
  obtain ⟨L⟩ := U.history.formula_limit f ok pos
  have result := U.history.packet_result f (Option.some_get ok).symm
  have conv := limit_at_anchors (P := U.field) (A := U.anchors) result.1 L true
  let z := (Germ.value ((((U.history.packet f).get ok).core.tree.array true).coeff 0 :
    Germ (𝓝 U.b) ℂ)).re
  have lim : Tendsto (U.history.value f ∘ U.anchors.point) atTop (𝓝 z) := by
    refine ((Complex.continuous_re.tendsto _).comp conv).congr' ?_
    filter_upwards [packetRestriction_eventually_mem_regime result.1 U.anchors
      (PacketRequest.nonempty U.m U.n U.k U.b).some] with i hi
    exact result.2.2.1 hi
  have bounded := U.history.jet_bounded f ok pos []
  have bound := (near.transfer calculus equation one track inside f adm bounded lim).1
  exact E.history.formed_of_bounded (calculus.1 E).1 g valid bound

#print axioms OrdinaryComparison.analytic
#print axioms OrdinaryComparison.storable

end Hilbert16.CleanRoom.LiftRequest
