import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.CleanRoom.Calculus.PreparedChartMarkedRecut
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
/-! # The finite plan classes on an ordinary product restriction

Cut the demanded room before choosing the earlier class. The room
cut preserves the numerical backstep and angles. The marked supply
can take the same prepared demand, since readiness persists when
its ordinary room is cut once more.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,623–652`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply
open private productMarkedSupply from Hilbert16.CleanRoom.Calculus.PreparedChartMarkedRecut

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ctx : PacketData C}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} (D : ProductRoom C)
  (regime : PacketRegimeWitness D.core)

theorem cut_same_before {R Q : PacketRequest m n k b} (same : R.SameBeforeCeiling Q) :
    (D.cut R).SameBeforeCeiling (D.cut Q) := by
  have eq : ballRoom Q.ordinary D.radius D.radius_pos = ballRoom R.ordinary D.radius D.radius_pos := by
    rw [same.ordinary]
  exact ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives, same.transitions,
    same.normalizations, same.jetOrder, same.taylorOrder, same.angularBufferPowers, same.safeIntervalLength,
    same.collarWindowConstant, eq, same.ordinaryDomainRequirements⟩

theorem ScheduledPlanClasses.on_product (plans : ScheduledPlanClasses ctx) :
    ScheduledPlanClasses (D.restrictedData ctx regime) := by
  intro R
  obtain ⟨reserve, cap, pos, read⟩ := plans (D.cut R)
  exact ⟨reserve, cap, pos, fun Q same => read (D.cut Q) (cut_same_before D same)⟩

theorem ScheduledHalfInputs.on_product {V : RoomComplexPathSupply C ctx}
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (inputs : ScheduledHalfInputs V) :
    ScheduledHalfInputs (productMarkedSupply D ctx regime V marked) := by
  intro R
  obtain ⟨model, cap, pos, read⟩ := inputs (D.cut R)
  refine ⟨model, cap, pos, fun Q same below => ?_⟩
  obtain ⟨next, ready, fixed, advance, half⟩ := read (D.cut Q) (cut_same_before D same) below
  exact ⟨next, V.ready_enlarge _ _ _ ready (D.refines_cut next) rfl (fun _ hp => hp) le_rfl le_rfl,
    fixed, (D.refines_cut Q).trans advance, half⟩

theorem product_plan_inputs (inputs : ∃ V : RoomComplexPathSupply C ctx,
    MarkedSamples mark V.rooms V.evaluations V.ready ∧ ScheduledHalfInputs V) :
    ∃ V : RoomComplexPathSupply D.core (D.restrictedData ctx regime),
      MarkedSamples mark V.rooms V.evaluations V.ready ∧ ScheduledHalfInputs V := by
  obtain ⟨V, marked, half⟩ := inputs
  exact ⟨productMarkedSupply D ctx regime V marked, marked.on_product D ctx regime,
    half.on_product D regime marked⟩

theorem DatumReceipts.on_product (data : DatumReceipts ctx) :
    DatumReceipts (D.restrictedData ctx regime) := by
  obtain ⟨⟨supply⟩, cuts, rebase, growth, full⟩ := data
  obtain ⟨stored, domains⟩ := D.restrictedData_sourceRetention ctx regime cuts rebase
  refine ⟨restriction_complexSupply D ctx regime supply, stored, domains, ?_,
    fullForwardData_restrictedData D ctx regime full⟩
  intro history label refined
  exact D.toLabelGrowth (growth history label refined)

end Hilbert16.CleanRoom.JointGrowth
