import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RetainedJoinRoom
import Hilbert16.FramePolynomial.Pending.NumericalReserveEvent
/-!
# Enlarging join reserves of retained frame members

Source: 03-separation.tex:187–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}

/-- A larger reserve keeps all evaluations, sources and factor bounds. -/
def boundsRaiseJoinReserve (B : DifferentiatedPacketBounds T E) (reserve : ℝ)
    (hle : B.joinReserve ≤ reserve) (hres1 : reserve < 1) :
    DifferentiatedPacketBounds T E :=
  { B with
    fixedSourceLossData := { B.fixedSourceLossData with
      joinReserve := reserve
      joinReserve_positive := B.joinReserve_positive.trans_le hle
      joinReserve_lt_one := hres1
      join_precision_room := fun src j hj =>
        (B.join_precision_room src j hj).trans
          (mul_le_mul_of_nonneg_right hle
            (mul_pos src.term.precision_positive src.term.costLower_positive).le) }
    sourceLossEvent := frameFixedSourceLossEvent_changeReserve B.toUniformPacketBounds
      B.fixedSourceLossData _ rfl rfl B.sourceLossEvent }

/-- Enlarging a reserve leaves all uniform data, numerical loss events and normalizations identical. -/
theorem boundsRaiseJoinReserve_data (B : DifferentiatedPacketBounds T E) (reserve : ℝ)
    (hle : B.joinReserve ≤ reserve) (hres1 : reserve < 1) :
    (boundsRaiseJoinReserve B reserve hle hres1).toUniformPacketBounds = B.toUniformPacketBounds ∧
    (boundsRaiseJoinReserve B reserve hle hres1).normalization = B.normalization ∧
    (boundsRaiseJoinReserve B reserve hle hres1).joinWeight = B.joinWeight ∧
    (boundsRaiseJoinReserve B reserve hle hres1).joinReserve = reserve :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A reserve times a retained fraction is bounded by the reserve. -/
theorem joinReserve_le_of_retained (B : DifferentiatedPacketBounds T E)
    (reserve lam : ℝ) (hres : 0 ≤ reserve) (hlam1 : lam ≤ 1)
    (hle : B.joinReserve ≤ reserve * lam) : B.joinReserve ≤ reserve := by
  exact hle.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlam1 hres)

/-- Payment at retained precision pays the same common weight at the unchanged sources
of a member whose reserve has been enlarged. -/
theorem boundsRaiseJoinReserve_common_room (B : DifferentiatedPacketBounds T E)
    (reserve lam w : ℝ) (hle : B.joinReserve ≤ reserve) (hres1 : reserve < 1)
    (hres : 0 ≤ reserve) (hlam1 : lam ≤ 1)
    (hroom : ∀ (src : PacketSourceIndex B.toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
      w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
        reserve * ((lam * src.term.precision) * src.term.costLower)) :
    ∀ (src : PacketSourceIndex (boundsRaiseJoinReserve B reserve hle hres1).toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
      w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
        (boundsRaiseJoinReserve B reserve hle hres1).joinReserve *
          (src.term.precision * src.term.costLower) := by
  intro src j hj
  have hscale : reserve * lam ≤ reserve := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlam1 hres
  calc
    _ ≤ reserve * ((lam * src.term.precision) * src.term.costLower) := hroom src j hj
    _ = (reserve * lam) * (src.term.precision * src.term.costLower) := by ring
    _ ≤ reserve * (src.term.precision * src.term.costLower) :=
      mul_le_mul_of_nonneg_right hscale
        (mul_pos src.term.precision_positive src.term.costLower_positive).le

end Hilbert16.FramePolynomial
