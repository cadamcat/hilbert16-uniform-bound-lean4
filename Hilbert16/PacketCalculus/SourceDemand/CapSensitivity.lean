import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-!
# Cap dependence of a prepared map's side demand

The side demand of a prepared map need not be determined by the request
with its join caps erased. Even the identity evaluation admits a side
demand that reads a join cap. The numerical transport remains the identity
transport on the same evaluations and source bounds.
Source: 04-calculus.tex:34–54,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Replace only the join caps by one positive constant. -/
def withUniformCaps (R : PacketRequest m n k b) (ε : ℝ) (hε : 0 < ε) :
    PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun _ => ε
    maximumJoinEpsilon_positive := fun _ => hε }

/-- An identity map whose sufficient side demand reads a join cap.
All preparations, evaluations, growth bounds and room transports are the
ones of the identity map. -/
def capSensitiveIdentity (C : PacketCore Tag F n b) : PreparedPacketEvaluationMap C C :=
  { PreparedPacketEvaluationMap.identity C with
    sideNeed := fun R _ => R.maximumJoinEpsilon C.firstBand
    sideNeed_raiseSideWeight := fun _ _ _ => rfl
    boundsOfBase := fun ι R O hPO A E K B hGrowth _ =>
      (PreparedPacketEvaluationMap.identity C).boundsOfBase
        ι R O hPO A E K B hGrowth R.minimumSideWeight_positive.le }

/-- Equal full requests after cap erasure do not force equality of the
side demand, even for a prepared identity map. -/
theorem exists_cap_sensitive_prepared_identity (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    ∃ M : PreparedPacketEvaluationMap C C,
      M.prepare = id ∧
      ∃ L L' : PacketRequest m n k b,
        withUniformCaps L 1 zero_lt_one = withUniformCaps L' 1 zero_lt_one ∧
        L.SameGrowthShape L' ∧
        M.sideNeed L 0 ≠ M.sideNeed L' 0 := by
  refine ⟨capSensitiveIdentity C, rfl,
    withUniformCaps R 1 zero_lt_one, withUniformCaps R 2 (by norm_num),
    rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change (1 : ℝ) ≠ 2
  norm_num

end Hilbert16.PacketCalculus.SourceDemand
