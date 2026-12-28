import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DirectedGerm
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real limiting germ and the samples after an affine change -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Move.ScheduledPreparedMove

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b c : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The two signed zero coefficients of the actual moved field
are pulled back along the selected real affine change.
Source: `04-calculus.tex:95–109,197–205,233–241`, `05-elimination.tex:691–724`. -/
theorem affine_germ (L : Space n ≃L[ℝ] Space n)
    (step : Move.ScheduledPreparedMove (.affine b c L) Y B) (i : Fin (d + 1))
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an) :
    ∃ hg : AnalyticAt ℝ (g ∘ affineOrdinaryMap b c L) c, ∀ sign,
      ((step.slots i).core.tree.array sign).coeff 0 = realCoefficientGerm (g ∘ affineOrdinaryMap b c L) hg := by
  let ψ := affineOrdinaryMap b c L
  have analytic : AnalyticAt ℝ ψ c := affineOrdinaryMap_analytic b c L c
  have base : ψ c = b := affineOrdinaryMap_base b c L
  have hg : AnalyticAt ℝ (g ∘ ψ) c := (base.symm ▸ an : AnalyticAt ℝ g (ψ c)).comp analytic
  have tends : Tendsto ψ (𝓝 c) (𝓝 b) := base ▸ analytic.continuousAt.tendsto
  have germs : Stage.ordinaryGerms ψ (Y i).core.tree.array (step.slots i).core.tree.array :=
    (step.pulled i).2.2.2.2.2.2.2.2.2.1
  exact ⟨hg, germs.real an coeff tends hg⟩

/-- All the moved slots use the same physical input, so an actual
factorization through another slot persists on the moved room.
Source: `04-calculus.tex:95–109,223–241`, `05-elimination.tex:687–724`. -/
theorem factorization {l : ℕ} {c' : Space l}
    {M : Move b c'} (step : Move.ScheduledPreparedMove M Y B) (i : Fin (d + 1))
    (factor : Space (n + k) → ℝ)
    (reads : ∀ x ∈ (Y 0).core.realDomain, (Y 0).value x = factor x * (Y i).value x) :
    ∀ x ∈ (step.slots 0).core.realDomain,
      (step.slots 0).value x = factor (M.input k x) * (step.slots i).value x := by
  intro x hx
  have hxi : x ∈ (step.slots i).core.realDomain := (step.domains i).symm.subset hx
  have eq := reads ((step.scalarMap 0).map x) ((step.scalarMap 0).admissible x hx)
  rw [(step.scalarMap 0).actual_pullback x hx, eq, (step.scalarMap i).actual_pullback x hxi]
  rfl

#print axioms affine_germ
#print axioms factorization

end Hilbert16.CleanRoom.Move.ScheduledPreparedMove

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

variable (H : ScheduledPreparedChain source free Y B)

/-- An exact ordinary substitution keeps the original scalar and clock
on the selected hits. Source: `05-elimination.tex:35–58,256–262,723–748`. -/
theorem through_move {l : ℕ} {c : Space l} {M : Move b c}
    (step : Move.ScheduledPreparedMove M Y B) (through : H.Through)
    (recovery : ∀ a, M.input k (M.sample k (B.point ∘ step.clock) a) = B.point (step.clock a)) :
    (H.move M step).Through := by
  intro a
  change H.rootMap.map (M.input k (step.regime.point a)) = A.point (H.index (step.clock a))
  have points : step.regime.point = M.sample k (B.point ∘ step.clock) := step.along.choose_spec
  rw [points, recovery a]
  exact through _

theorem through_affine (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (step : Move.ScheduledPreparedMove (.affine b c L) Y B) (through : H.Through) :
    (H.move (.affine b c L) step).Through :=
  H.through_move step through (Move.input_sample_affine b c L (B.point ∘ step.clock))

theorem graphRecipe_affine (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (step : Move.ScheduledPreparedMove (.affine b c L) Y B) (graph : H.endpoint.GraphRecipe) :
    (H.move (.affine b c L) step).endpoint.GraphRecipe := by
  simp only [ScheduledPreparedEndpoint.GraphRecipe, ScheduledPreparedEndpoint.path, endpoint, path,
    ScheduledPreparedPosition.allSteps_append]
  exact ⟨graph, True.intro⟩

#print axioms through_affine
#print axioms graphRecipe_affine

end Hilbert16.CleanRoom.ScheduledPreparedChain
