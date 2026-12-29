import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RetestChartBackgrounds
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.CleanRoom.Tools.PrimitiveFlagRebase
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.Tools.RawBalancedFloor
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.CleanRoom.Tools.JointLawLaterDomainSlack
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.BoundedDomain
import Mathlib.Data.Fin.Tuple.Embedding
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.AffineListed
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.SchurBlockInverse
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.CleanRoom.Tools.RetestImplicitGrafts
import Mathlib.RingTheory.HahnSeries.Summable
import Hilbert16.Retest.BackgroundImplicitWeights
import Hilbert16.CleanRoom.Tools.RetestPureGraphArray
import Hilbert16.CleanRoom.Tools.CompletedLayoutAssembly
import Mathlib.Algebra.Polynomial.FieldDivision
/-! # The literal factors of a retested block

A retest pairs every old operation with a new one under comparisons
which embed the scalar names by the same ordered map. Hence after the
front of the retest the literal factors of the new operations are the
zero extensions of the old ones, operation by operation and for every
continuation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:264–281`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Zero extensions compose along composed embeddings. -/
theorem extendScaleCoefficient_comp {a b c : ℕ} (e₁ : Fin a ↪o Fin b) (e₂ : Fin b ↪o Fin c)
    (e : Fin a ↪o Fin c) (he : ∀ v, e v = e₂ (e₁ v)) (γ : Space a) :
    extendScaleCoefficient e γ = extendScaleCoefficient e₂ (extendScaleCoefficient e₁ γ) := by
  funext j
  by_cases h₂ : j ∈ Set.range e₂
  · obtain ⟨k,rfl⟩ := h₂
    rw [extendScaleCoefficient_old e₂]
    by_cases h₁ : k ∈ Set.range e₁
    · obtain ⟨i,rfl⟩ := h₁
      rw [extendScaleCoefficient_old e₁,← he,extendScaleCoefficient_old e]
    · rw [extendScaleCoefficient_new e₁ γ k h₁,extendScaleCoefficient_new e γ (e₂ k)]
      rintro ⟨i,hi⟩
      rw [he] at hi
      exact h₁ ⟨i,e₂.injective hi⟩
  · rw [extendScaleCoefficient_new e₂ _ j h₂,extendScaleCoefficient_new e γ j]
    rintro ⟨i,hi⟩
    rw [he] at hi
    exact h₂ ⟨e₁ i,hi⟩

end Hilbert16.CleanRoom
