import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Restriction
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RetainedMembers
/-! # Numerical cross events for retained frame sources

Source: 03-separation.tex:187–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

private theorem scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem numericalJoinLossFactorsAt_mono_weight {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U) (epsilon c : ℝ)
    {w0 w : ℝ} (hw : w0 ≤ w) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (h : NumericalJoinLossFactorsAt U D epsilon c w0 i sign j z) :
    NumericalJoinLossFactorsAt U D epsilon c w i sign j z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  intro r hr hrj word hword hz
  have hscale_pos := scale_re_positive (A.test i).geometry le_rfl hz.1
  have hscale_nonneg : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
    le_of_lt hscale_pos
  have hmono : w0 * (((A.test i).geometry.determination sign j).scale j z).re ≤
      w * (((A.test i).geometry.determination sign j).scale j z).re :=
    mul_le_mul_of_nonneg_right hw hscale_nonneg
  linarith [h1 r hr hrj word hword hz]

/-- Restrict a numerical pair loss at one cut, enlarging the current join
weight within the common reserve. The retained source and cutoff factors
have their original costs and thresholds.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–429. -/
theorem frameRetainedCrossLossAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {O Q S : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O}
    (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder} (htS : S.taylorOrder = O.taylorOrder)
    {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    {E' : ∀ i, PacketEvaluation C' ((A.weaken hQO htQ).test i)}
    (Bf : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (Bs : DifferentiatedPacketBounds (A.weaken hQO htQ) E')
    (reserve w0 w : ℝ) (hlef : Bf.joinReserve ≤ reserve)
    (hles : Bs.joinReserve ≤ reserve) (hres1 : reserve < 1) (hweight : w0 ≤ w)
    (H : RateThreshold m) (epsilon K : ℝ)
    (losses : ∀ src : PacketSourceIndex Bs.toUniformPacketBounds,
      CrossLossAt Bf src H epsilon K w0)
    (src : PacketSourceIndex
      (FrameRestriction.retainedBounds A hSO hSQ hcw hsil hback htS Bs reserve hles hres1).toUniformPacketBounds) :
    CrossLossAt (FrameRestriction.retainedBounds A hSO hSQ hcw hsil hback htS Bf reserve hlef hres1)
      src H epsilon K w := by
  obtain ⟨h1, h2⟩ := FrameRestriction.crossLossAt_refines A hSO hSQ hcw hsil hback htS Bf Bs src H epsilon K w0
    (losses (FrameRestriction.retainedIndex A hSO hSQ hcw hsil hback htS Bs reserve hles hres1 src))
  refine ⟨h1, ?_⟩
  intro j hj z hz hready
  exact numericalJoinLossFactorsAt_mono_weight
    (FrameRestriction.retainedBounds A hSO hSQ hcw hsil hback htS Bf reserve hlef hres1).toUniformPacketBounds
    (FrameRestriction.retainedBounds A hSO hSQ hcw hsil hback htS Bf reserve hlef hres1).fixedSourceLossData
    epsilon K hweight src.member src.sign j z (h2 j hj z hz hready)

/- Proof sketch. At each positive eta, retain the input event's floor, comparison
list, allowed expressions and baseline guards. Map every retained source to its
actual original source. Apply retainedBounds_lossFactors at cutoffs and
retainedBounds_joinFactors at joins. Increase only the current join coefficient
from w0 to w, using scale_re_positive on the normalization collar. The same
source costs, normalization jets and all other numerical bounds are retained. -/
theorem frameRetainedCrossLossEvent {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {O Q S : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O}
    (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder} (htS : S.taylorOrder = O.taylorOrder)
    {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    {E' : ∀ i, PacketEvaluation C' ((A.weaken hQO htQ).test i)}
    (Bf : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (Bs : DifferentiatedPacketBounds (A.weaken hQO htQ) E')
    (reserve w0 w : ℝ) (hlef : Bf.joinReserve ≤ reserve)
    (hles : Bs.joinReserve ≤ reserve) (hres1 : reserve < 1) (hweight : w0 ≤ w)
    (h : FixedCrossLossEvent Bf.toUniformPacketBounds Bf.fixedSourceLossData
      Bs.toUniformPacketBounds w0) :
    FixedCrossLossEvent
      (FrameRestriction.retainedBounds A hSO hSQ hcw hsil hback htS Bf reserve hlef hres1).toUniformPacketBounds
      (FrameRestriction.retainedBounds A hSO hSQ hcw hsil hback htS Bf reserve hlef hres1).fixedSourceLossData
      (FrameRestriction.retainedBounds A hSO hSQ hcw hsil hback htS Bs reserve hles hres1).toUniformPacketBounds w := by
  intro epsilon heps
  obtain ⟨K₀, H₀, hH₀, htail⟩ := h epsilon heps
  refine ⟨K₀, H₀, ?_, ?_⟩
  · intro e he
    obtain ⟨t, ht, heq⟩ := hH₀ e he
    exact ⟨t, ht, heq⟩
  · intro K H hK hcomp
    obtain ⟨hKnonneg, hcross⟩ := htail K H hK hcomp
    refine ⟨hKnonneg, ?_⟩
    intro hBfcomp hBscomp src
    exact frameRetainedCrossLossAt A hSO hSQ hcw hsil hback htS Bf Bs reserve w0 w
      hlef hles hres1 hweight H epsilon K (hcross hBfcomp hBscomp) src

#print axioms frameRetainedCrossLossAt
#print axioms frameRetainedCrossLossEvent

end Hilbert16.FramePolynomial
