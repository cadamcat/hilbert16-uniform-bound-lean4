import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStorageBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoragePair
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The complete storage step of the chronological replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- Given a request at the end of one store, fix the required
budget at its beginning. On any matched product with these input
bounds, the old formula can be stored, including when its inputs
have already undergone several lifts.
Source: `05-elimination.tex:264–281,307–332,439–489`. -/
theorem store (formation : ScheduledPreparedFormationOn source) (B : ℕ → ℕ)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) (valid : Stage.wellFormed D.slots D.anchors f)
    (read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots f))
    (pos : (read.next.fields read.slot).Positive) (requested : ℕ) :
    ∃ budget : ℕ, ∀ {E : ScheduledPreparedEndpoint source} (R : ScheduledReplayPair D E)
      (names : Set (Space D.m)) (next : ℕ → ℕ) (grows : StrictMono next)
      (clock : R.clock = read.storedMap.subsequence ∘ next),
      R.Operands B budget (f.Monomials ∪ names) →
      ∃ (legal : Stage.wellFormed E.slots E.anchors (R.lift f))
        (out : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (R.lift f)))
        (stored : (out.next.fields out.slot).Positive),
        let pair : ScheduledStoragePair R f := ⟨valid, read, pos, legal, out, stored, next, grows, clock⟩
        pair.after.Operands B requested names ∧
        ∀ side, ((out.next.fields out.slot).core.tree.array side).coeff 0 =
          ComplexOrdinaryGerm.pullback (coordinateSelector (𝕜 := ℝ) R.ordinary)
            ((coordinateSelector (𝕜 := ℝ) R.ordinary).analyticAt E.b) (funext R.base)
            (((read.next.fields read.slot).core.tree.array side).coeff 0) := by
  obtain ⟨L⟩ := read.ordinary_limit pos
  obtain ⟨a, applyRead⟩ := reading (D := D) formation B f valid read pos L requested
  refine ⟨max requested a, ?_⟩
  intro E R names next grows clock ops
  obtain ⟨legal, out, positive, coeff, close⟩ :=
    applyRead R (ops.mono (le_max_right _ _) subset_union_left)
  let pair : ScheduledStoragePair R f := ⟨valid, read, pos, legal, out, positive, next, grows, clock⟩
  refine ⟨legal, out, positive, pair.operands (ops.mono (le_max_left _ _) subset_union_right) close, ?_⟩
  intro side
  rw [coeff, L.zero_coefficient]
  exact (ComplexOrdinaryGerm.pullback_ofFun (coordinateSelector (𝕜 := ℝ) R.ordinary)
    ((coordinateSelector (𝕜 := ℝ) R.ordinary).analyticAt E.b) (funext R.base)
    (fun x => (L.value x : ℂ)) ((Complex.ofRealCLM.analyticAt _).comp L.analytic_at)).symm

#print axioms store

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
