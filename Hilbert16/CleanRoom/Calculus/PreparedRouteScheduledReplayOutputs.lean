import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoreAdmissible
/-! # The complete ordinary and record outputs of the replay -/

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

variable {U W : ScheduledPreparedEndpoint source} {extra budget requested : ℕ} {B : ℕ → ℕ}

theorem ScheduledReplayPair.ordinary_outputs (R : ScheduledReplayPair D E) (i : Fin D.n) :
    R.Outputs B budget (fun x => x (Fin.castAdd D.k i))
      (fun x => x (Fin.castAdd E.k (R.ordinary i))) := by
  intro j a _
  have eq : (fun x => x (Fin.castAdd D.k i)) ∘ R.input =
      (fun x => x (Fin.castAdd E.k (R.ordinary i))) := funext fun _ => select_ordinary _ _ _ _
  rw [eq]
  constructor
  · intro s z p near hs power
    exact NearIn.refl (fun _ x => contDiffAt_apply ℝ ℝ (Fin.castAdd _ (R.ordinary i)) x)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  · intro s z p near hs power
    have small := (R.uncut.monomial_zero R.positive).comp (near.tendsto_source hs)
    have unit : ∀ᶠ l in atTop, 0 < (monomialValue E.field R.width ∘ z) l ∧
        (monomialValue E.field R.width ∘ z) l ≤ 1 :=
      (small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨Real.exp_pos _, h⟩
    have conv := tendsto_pi_nhds.mp (E.source_ordinary.comp (near.tendsto_source hs)) (R.ordinary i)
    exact GrowIn.of_le (GrowIn.coordinate (Fin.castAdd E.k (R.ordinary i)) conv
      (unit.mono fun _ h => ⟨h.1.le, h.2⟩)) le_rfl (Nat.zero_le _) unit

namespace ScheduledReplaySpan

variable {R : ScheduledReplayPair D E} {S : ScheduledReplayPair U W}
  {old : Space (U.n+U.k) → Space (D.n+D.k)} {tick : ℕ → ℕ}
  (P : ScheduledReplaySpan R S extra B budget requested old tick)

theorem ordinary (i : Fin D.n) :
    S.Outputs B requested (fun x => old x (Fin.castAdd D.k i))
      (fun x => P.pull.map x (Fin.castAdd E.k (R.ordinary i))) :=
  P.transfer _ _ (R.ordinary_outputs i)

/-- The physical coordinates and every earlier ordinary record
are compared after all the solved substitutions. The derivative
bound is on a common independent neighborhood of the final samples.
Source: `05-elimination.tex:319–337,383–400`. -/
theorem ordinary_jets {order target : ℕ} (le : order + (target + 1) ≤ requested) :
    ∀ᶠ x in W.sourceFilter, ∀ i : Fin D.n, ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (fun y =>
          P.pull.map y (Fin.castAdd E.k (R.ordinary i)) -
          old (S.input y) (Fin.castAdd D.k i)) x‖ ≤ monomialValue W.field S.width x ^ target := by
  refine eventually_all.mpr fun i => ?_
  have h := ((P.ordinary i order (target + 1) le).1).source_bound S.uncut S.positive
  exact h.mono fun x hx => hx.2.2

#print axioms ordinary
#print axioms ordinary_jets

end ScheduledReplaySpan

#print axioms ScheduledReplayPair.ordinary_outputs

end Hilbert16.CleanRoom.Route
