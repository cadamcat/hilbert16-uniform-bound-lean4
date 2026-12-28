import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadFree
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointReads
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.ScheduledPointGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledPointLimits
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The free derivative estimate on the same paid sequence

The dummy positive shift is attached to the earliest differentiated
free input. The comparison at the preceding fringe only needs the
estimate for the mixed products on that fringe.
Source: `04-calculus.tex:494–537,585–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
  {c : CoreConfiguration D S room words} {Dc : DerivativeChain C hm} {far : RateThreshold m}
  {G Lf Lc : ℝ} {sign : Bool} {j : Fin m} {i : ℕ → c.ι} {z : ℕ → ℂ}
  {word : List (ComplexDerivativeSlot (n + k))}

theorem PointComparison.free (comp : PointComparison c Dc far G Lf)
    (seq : PaidSequence c far Lf sign j i z)
    {a : ℝ} (ha : 0 < a)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {a + ((wordBound c.request' : ℝ) + 1) * G} ∪ FreeLeaves Dc (wordBound c.request') a) Lf Lc)
    (hmem : word ∈ c.request'.derivatives) {l : Fin k}
    (earliest : EarliestFreeDerivative (F := F) word l) (node : j ≤ F.freeNode l) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (weight η : ℝ), 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (c.O.family.test (i (ψ q))).path.referenceLog (F.freeNode l) (z (ψ q)).re) *
        ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η := by
  have hw := length_le_wordBound hmem
  obtain ⟨err, targets⟩ := c.eventually_err_and_targets i z seq.inside seq.ready
  have target : ∀ q, ForwardTarget c.A far (i q) (z q) := fun q => (seq.inside q).2.2.1
  obtain ⟨ψ, hψ, cases⟩ := c.jointFreeSourceAt_preparedBounded Dc cert word hmem l earliest sign j i z
    (fun q => ⟨node, seq.inside q⟩) seq.ready seq.lead
  have ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (ψ q))).path (z (ψ q)).re :=
    fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ.id_le q) (seq.ready (ψ q))
  refine ⟨ψ, hψ, fun weight η hη => ?_⟩
  rcases cases with ⟨leaf, leaves⟩ | ⟨p, next, fr, leaf, leaves⟩
  · have reps := comp.reps sign j i z (fun q => ⟨(seq.inside q).1, target q⟩) seq.ready
    have grow := comp.growth sign j i z (fun q => ⟨(seq.inside q).1, target q⟩) seq.ready seq.paid
    have bound := c.freeBound_along_of_placed Dc comp.branches comp.cover hw node i z reps
      comp.nonnegative grow hψ (fun q => (seq.inside (ψ q)).1) (fun q => target (ψ q))
      (hψ.tendsto_atTop.eventually err) leaf leaves
    exact c.weightedDecay_of_two node ha (i ∘ ψ) (z ∘ ψ) (fun q => (seq.inside (ψ q)).1.1) ready
      _ bound weight hη
  · have usable : ∀ q, z (ψ q) ∈ usablePacketBand (c.O.family.test (i (ψ q))) sign p :=
      fun q => ⟨(fr q).1, (fr q).2.2⟩
    have before : p ≤ F.freeNode l := (Fin.le_def.mpr (by omega : p.val ≤ j.val)).trans node
    have reps := comp.reps sign p (i ∘ ψ) (z ∘ ψ) (fun q => ⟨usable q, target (ψ q)⟩) ready
    have grow := comp.growth sign p (i ∘ ψ) (z ∘ ψ) (fun q => ⟨usable q, target (ψ q)⟩) ready
      (fun q => paidSymbolPoint_of_fringe (fr q))
    have bound := c.freeBound_along_of_placed Dc comp.branches comp.cover hw before (i ∘ ψ) (z ∘ ψ) reps
      comp.nonnegative grow (ψ := id) strictMono_id usable (fun q => target (ψ q))
      (hψ.tendsto_atTop.eventually err) leaf leaves
    exact freeDecay_next_of_gapOn comp.gaps hmem next node weight (i ∘ ψ) (z ∘ ψ) fr
      (fun q => seq.lead (ψ q)) (fun H common => hψ.tendsto_atTop.eventually (targets H common)) ready
      (fun δ hδ => c.weightedDecay_of_two before ha (i ∘ ψ) (z ∘ ψ) (fun q => (fr q).1) ready
        _ bound weight hδ) η hη

#print axioms PointComparison.free

end Hilbert16.CleanRoom.Route
