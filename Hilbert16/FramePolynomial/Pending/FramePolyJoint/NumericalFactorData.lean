import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CopiedBackground
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointNormalization
/-!
# Numerical pointwise factors of a polynomial frame

Source: 03-separation.tex:174–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The output loss for the actual main and background occurrences,
with the frame normalizations at the same point.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–127,407–429. -/
def FramePolyNumericalLossFactorsAt (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    (E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i))
    (eta c : ℝ) (i : ι) (sign : Bool) (j : Fin m)
    (z : ℂ) (U : ℝ) : Prop :=
  (∀ sign' α, (T.test i).MainLossDemandAt R sign' α z → ∀ word ∈ R.derivatives,
    z ∈ (E i).lossDomain sign' α →
      logPlusNorm (((E i).raw sign' α).jet word z) ≤ eta * U + c) ∧
  (∀ sign' (j' : Fin m) (α : Space j'.val) l,
    RequestedBackgroundLabel R sign' j' α l → ∀ word ∈ R.derivatives,
    (T.test i).BackgroundDemandAt R l sign' ⟨j'.castSucc, α⟩ z →
    z ∈ (E i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ →
      logPlusNorm (((E i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word z) ≤
        eta * U + c) ∧
  (∀ l word, word ∈ R.derivatives →
    logPlusNorm (((E i).background sign j l).jet word z) ≤ eta * U + c) ∧
  (∀ r, r ∈ R.normalizations → r.band = j → ∀ word, word ∈ R.derivatives →
    logPlusNorm ((framePolyNormalization A p (E i) sign r).jet word z) ≤
      eta * U + c)

/-- The output join clauses with the same current normalization weight. -/
def FramePolyNumericalJoinFactorsAt (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i))
    (eta c w : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  (∀ r, r ∈ R.normalizations → r.band = j → ∀ word ∈ R.derivatives,
    z ∈ ((T.test i).geometry.room sign j).collar →
    logPlusNorm ((framePolyNormalization A p (E i) sign r).jet word z) ≤
      w * (((T.test i).geometry.determination sign j).scale j z).re +
        eta * (T.test i).path.joinCost j z.re + c) ∧
  (∀ r, r ∈ R.normalizations → j < r.band → ∀ word ∈ R.derivatives,
    z ∈ ((T.test i).geometry.room sign r.band).domain →
    logPlusNorm ((framePolyNormalization A p (E i) sign r).jet word z) ≤
      eta * (T.test i).path.joinCost j z.re + c) ∧
  JoinFactorsBoundedAt T E i j z (eta * (T.test i).path.joinCost j z.re + c)

end Hilbert16.FramePolynomial
