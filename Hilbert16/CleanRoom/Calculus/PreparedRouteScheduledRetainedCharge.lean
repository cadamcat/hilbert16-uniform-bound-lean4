import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledModerateSource
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Negative occurrences on the retested chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open ScheduledReplayTail Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula

variable (p : ScheduledPreparedRetention D E) {s : ℕ → ℕ} {compare : Fin (D.d+1) → Prop}

theorem raised_occurrences (f : PacketFormula (D.d+1) D.n D.m D.k) :
    (p.raise f).Monomials ⊆ extendScaleCoefficient p.node '' f.Monomials := by
  induction f with
  | base | ordinary | const => exact empty_subset _
  | monomial γ => exact fun δ h => ⟨γ, rfl, (show δ = extendScaleCoefficient p.node γ from h).symm⟩
  | add f g hf hg | mul f g hf hg =>
    intro δ h
    rcases h with left | right
    · obtain ⟨γ, mem, eq⟩ := hf left
      exact ⟨γ, Or.inl mem, eq⟩
    · obtain ⟨γ, mem, eq⟩ := hg right
      exact ⟨γ, Or.inr mem, eq⟩
  | deriv i f hf | freeDeriv i f hf => exact hf
  | analytic l G U args ih =>
    intro δ h
    simp only [ScheduledPreparedRetention.raise, PacketFormula.map, Monomials, mem_iUnion] at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨γ, mem, eq⟩ := ih i hi
    exact ⟨γ, mem_iUnion.mpr ⟨i, mem⟩, eq⟩

theorem retained_moderate (same : p.SameStage s compare) (old : D.NoCut) (good : E.NoCut)
    {γ β : Space D.m} (bound : D.SourceModerate γ β) :
    E.SourceModerate (extendScaleCoefficient p.node γ) (extendScaleCoefficient p.node β) := by
  obtain ⟨N, both⟩ := bound
  refine ⟨N, ?_⟩
  filter_upwards [p.source_readings same old good, (p.project_source same).eventually both] with x read pay
  have eq (b : Space D.m) : monomialValue E.field (extendScaleCoefficient p.node b) x =
      monomialValue D.field b (p.project x) := by
    simp only [monomialValue, extendScaleCoefficient_sum]
    exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
      congrArg (b j * ·) (read.self_of_nhds.scale j))
  rw [eq, eq]
  exact pay

/-- At each matched storage instruction only the raised old
exponents occur. Two-sided estimates are read on the entire
retested product.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:436–461,495–526`. -/
theorem ChargedAt.retained {i j : Instruction} (same : p.SameStage s compare)
    (action : p.step i j) (old : D.NoCut) (good : E.NoCut) {β : Space D.m}
    (paid : ChargedAt D i β) : ChargedAt E j (extendScaleCoefficient p.node β) := by
  rcases action with ⟨f, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals try exact .unchanged rfl
  refine ChargedAt.store fun γ h neg => ?_
  obtain ⟨δ, mem, rfl⟩ := raised_occurrences p f h
  obtain ⟨b, eq, allowed⟩ := paid δ ⟨δ, mem, rfl⟩ (scheduled_order_of_extension p.node δ neg)
  obtain rfl := eq_of_heq eq
  exact retained_moderate p same old good allowed

#print axioms raised_occurrences
#print axioms retained_moderate
#print axioms ChargedAt.retained

end Hilbert16.CleanRoom.Route
