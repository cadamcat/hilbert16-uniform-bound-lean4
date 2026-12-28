import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledArguments
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSubstitutionCost
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Admissibility of every substituted analytic call -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- Arbitrary nesting uses the same finite budget for all receiving
charts. Each analytic argument has its own real bound on an ordinary
neighborhood and the same limiting value as the old argument.
Source: `04-calculus.tex:197–241,561–605`, `05-elimination.tex:264–281,307–332,439–489`. -/
theorem admissible (formation : ScheduledPreparedFormationOn source) (B : ℕ → ℕ)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) (valid : Stage.wellFormed D.slots D.anchors f) :
    ∃ budget : ℕ, ∀ {E : ScheduledPreparedEndpoint source} (R : ScheduledReplayPair D E),
      R.Operands B budget f.Monomials → Stage.wellFormed E.slots E.anchors (R.lift f) := by
  induction f with
  | base i => exact ⟨0, fun _ h => h.1 i⟩
  | ordinary _ | const _ => exact ⟨0, fun _ _ => trivial⟩
  | monomial γ => exact ⟨0, fun _ h => h.2.1 γ (mem_singleton _)⟩
  | add f g hf hg | mul f g hf hg =>
    obtain ⟨a, h⟩ := hf valid.1
    obtain ⟨b, k⟩ := hg valid.2
    exact ⟨max a b, fun R ops => ⟨h R (ops.mono (le_max_left _ _) (fun _ hx => Or.inl hx)),
      k R (ops.mono (le_max_right _ _) (fun _ hx => Or.inr hx))⟩⟩
  | deriv i f ih | freeDeriv i f ih =>
    obtain ⟨a, h⟩ := ih valid
    exact ⟨a, fun R ops => h R ops⟩
  | analytic q G U args ih =>
    have limits := fun (uncut : D.NoCut) => formation.argument_limits uncut valid
    obtain ⟨openU, analytic, real, legal, _⟩ := valid
    choose need ok using fun j => ih j (legal j)
    choose cost loss close using fun j => comparison (D := D) formation B (args j) (legal j) 0 1
    let budget := Finset.univ.sup fun j => max (need j) (cost j)
    have cap (j : Fin q) : max (need j) (cost j) ≤ budget := Finset.le_sup (f := fun j =>
      max (need j) (cost j)) (Finset.mem_univ _)
    refine ⟨budget, ?_⟩
    intro E R ops
    obtain ⟨c, inside, limit⟩ := limits R.center
    have sub (j : Fin q) : (args j).Monomials ⊆ (PacketFormula.analytic q G U args).Monomials :=
      subset_iUnion (fun j => (args j).Monomials) j
    have pay (j : Fin q) : Tendsto (value E.slots (R.lift (args j))) E.sourceFilter (𝓝 (c j)) := by
      have cmp := (close j R (ops.mono ((le_max_right _ _).trans (cap j)) (sub j))).1
      exact cmp.tendsto R.uncut R.positive ((limit j).comp (R.maps.tendsto_source R.strict))
    refine ⟨openU, analytic, real, fun j => ok j R (ops.mono ((le_max_left _ _).trans (cap j)) (sub j)),
      fun j => ScheduledPreparedEndpoint.bounded_of_tendsto (D := E) (pay j), _, inside,
      tendsto_pi_nhds.mpr ?_⟩
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((pay j).comp ((ScheduledPreparedEndpoint.near_self E).tendsto_source strictMono_id))

#print axioms admissible

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
