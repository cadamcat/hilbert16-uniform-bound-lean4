import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.CleanRoom.Tools.PrimitiveFlagRebase
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RawBalancedFloor
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.CleanRoom.Tools.JointLawLaterDomainSlack
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.BoundedDomain
import Mathlib.Data.Fin.Tuple.Embedding
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.SchurBlockInverse
import Hilbert16.CleanRoom.Tools.RetestedLogUnit
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.PassiveResidualPermutation
import Hilbert16.CleanRoom.Tools.RetestChartBackgrounds
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.BackgroundNeighborhood
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.CleanRoom.Tools.CompletedLayoutAssembly
import Mathlib.Algebra.Polynomial.FieldDivision
import Hilbert16.CleanRoom.AffineListed
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.CleanRoom.Tools.RetestImplicitGrafts
import Mathlib.RingTheory.HahnSeries.Summable
import Hilbert16.Retest.BackgroundImplicitWeights
import Hilbert16.CleanRoom.Tools.RetestPureGraphArray
/-! # The layout of a member replayed on a realization with one added input

The realization of the start of a block adds one ordinary input, and the replay
of the block carries it to the end unchanged. The inputs of the end of the
replay are the inputs of the end of the block, placed by the comparison of the
two ends, and the one added input, which the comparison misses. This file builds
the bijection of the inputs: the independent inputs of the original chart, with
the added input as the one exogenous input between its ordinary and its free
block, onto the inputs of the end of the replay.
Source: `05-elimination.tex:84–98,233–245,334–352,818–834`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- An embedding which misses one point is a bijection once that point is added. -/
def extendMissing {α : Type} [Fintype α] {n : ℕ} (f : α ↪ Fin (n+1)) (c : Fin (n+1))
    (hc : c ∉ Set.range f) (card : Fintype.card α = n) : Option α ≃ Fin (n+1) :=
  Equiv.ofBijective (fun o => o.elim c f) <| by
    have inj : Function.Injective (fun o : Option α => o.elim c f) := by
      intro a b h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b => exact (hc ⟨b, h.symm⟩).elim
      | some a =>
        cases b with
        | none => exact (hc ⟨a, h⟩).elim
        | some b => exact congrArg some (f.injective h)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
    simp [card]

@[simp] theorem extendMissing_none {α : Type} [Fintype α] {n : ℕ} (f : α ↪ Fin (n+1)) (c : Fin (n+1))
    (hc : c ∉ Set.range f) (card : Fintype.card α = n) : extendMissing f c hc card none = c := rfl

@[simp] theorem extendMissing_some {α : Type} [Fintype α] {n : ℕ} (f : α ↪ Fin (n+1)) (c : Fin (n+1))
    (hc : c ∉ Set.range f) (card : Fintype.card α = n) (a : α) :
    extendMissing f c hc card (some a) = f a := rfl

section liftedPerm

variable {a k N M : ℕ} (perm : Fin ((a+0)+k) ≃ Fin N) (pos : Fin N ↪ Fin M) (size : M = N + 1)
  (c : Fin M) (hc : c ∉ Set.range pos)

end liftedPerm

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

end Hilbert16.CleanRoom
