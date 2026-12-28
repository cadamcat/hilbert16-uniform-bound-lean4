import Hilbert16.AdditiveA.Pending.RetestClockKind
import Hilbert16.AdditiveA.Pending.RetestOrdinaryClock
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalDescent
import Hilbert16.AdditiveA.TerminalRetest
import Hilbert16.AdditiveB.Pending.ResidualLibraryAperture
import Hilbert16.AdditiveB.Pending.TerminalLibrary
import Hilbert16.AdditiveB.Pending.TerminalOuterPrimary
import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.Pending.RetestBoundedArguments
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.RawPackets.AdditiveBCanonicalConcretePlanSources
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Additive libraries with retained concrete chart plans

The concrete chart capability follows the original terminal arrays through
the same packet selector and retest diagrams, with all original early bounds.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.LocalElimination
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA Hilbert16.AdditiveB

open Filter Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b}
  {D' : RealFlagCoordinates F' n' b'} {a : ℕ} {K : ScalarKernel a}
  {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
  {G : PrimitiveFlagMap (.additiveB S C) D} {G' : PrimitiveFlagMap (.additiveB S C) D'}

private theorem additiveB_terminal_retest (X : AdditiveATerminalData a)
    (R : PrimitiveRetest G G') (word : List (Fin a))
    (hG : AdditiveATerminalRegular X G word) (hG' : AdditiveATerminalRegular X G' word)
    (sign : Bool) :
    retestTransport R.toRetestCoordinates sign (additiveATerminalArray X G word sign) =
      additiveATerminalArray X G' word sign := by
  obtain ⟨r1, h1⟩ := additiveB_outer_primary G
  obtain ⟨r1', h1'⟩ := additiveB_outer_primary G'
  rcases h0 : G.clockExpression 0 with r | v
  · obtain ⟨r', h0'⟩ := (retest_clock_kind R 0).1 ⟨r, h0⟩
    have e : additiveATerminalArray X G word sign =
        germSum (X.largeGerm G word sign) (X.largeMonomial G) := by
      simp only [additiveATerminalArray, h0]
    have e' : additiveATerminalArray X G' word sign =
        germSum (X.largeGerm G' word sign) (X.largeMonomial G') := by
      simp only [additiveATerminalArray, h0']
    rw [e, e', retestTransport_germSum_weighted R.toRetestCoordinates sign
      (X.largeGerm G word sign) (X.largeGerm G' word sign) _
      (hG.large_summable r h0 sign) (fun p => retestTransport_flagConstant R.toRetestCoordinates sign
        (hG.large_analytic r h0 sign p) (hG'.large_analytic r' h0' sign p)
        (fun x hx => by simp only [retest_boundedArguments R x hx]))]
    congr 1
    funext p
    exact retestTransport_largeMonomial X R sign h0 h0' h1 h1'
      (hG.unit_summable 0 r h0) (hG.unit_summable 1 r1 h1) p
  · rcases h0' : G'.clockExpression 0 with r' | v'
    · obtain ⟨r, hr⟩ := (retest_clock_kind R 0).2 ⟨r', h0'⟩
      rw [h0] at hr
      cases hr
    · have e : additiveATerminalArray X G word sign =
          germSum (X.boundedGerm G v word sign) (X.boundedMonomial G) := by
        simp only [additiveATerminalArray, h0]
      have e' : additiveATerminalArray X G' word sign =
          germSum (X.boundedGerm G' v' word sign) (X.boundedMonomial G') := by
        simp only [additiveATerminalArray, h0']
      rw [e, e', retestTransport_germSum_weighted R.toRetestCoordinates sign
        (X.boundedGerm G v word sign) (X.boundedGerm G' v' word sign) _
        (hG.bounded_summable v h0 sign) (fun p => retestTransport_flagConstant R.toRetestCoordinates sign
          (hG.bounded_analytic v h0 sign p) (hG'.bounded_analytic v' h0' sign p)
          (fun x hx => by
            simp only [retest_boundedArguments R x hx, retest_ordinary_clock R 0 h0 h0' x hx]))]
      congr 1
      funext p
      exact retestTransport_boundedMonomial X R sign h0 h0' h1 h1'
        (hG.unit_summable 1 r1 h1) p

private theorem additiveB_terminal_descent (X : AdditiveATerminalData a)
    (R : PrimitiveRetest G G') (word : List (Fin a))
    (P : PrimitivePacketConstruction G word) (P' : PrimitivePacketConstruction G' word)
    (hP : P.core.tree.array = additiveATerminalArray X G word)
    (hP' : P'.core.tree.array = additiveATerminalArray X G' word)
    (hG : AdditiveATerminalRegular X G word) (hG' : AdditiveATerminalRegular X G' word) :
    Nonempty (PrimitiveRetestDiagram R P P') :=
  ⟨{ Context := Unit
     sourceContext := ()
     targetContext := ()
     extraction := retestTaylor R.toRetestCoordinates P.core.tree.array
     insertion_identity := rfl
     ordinary_identity := rfl
     increments_identity := fun _ _ _ => rfl
     coefficient_identity := fun sign ν => by
       rw [retestTaylor_apply_germ, hP, hP', additiveB_terminal_retest X R word hG hG' sign] }⟩


/-- Canonical terminal packets retain concrete chart plan sources on the arrays
of the same library selector and its original retest diagrams.
Source: `06-additive.tex:1436–1748`; `08-mixed.tex:1426–1469`. -/
theorem additiveB_library_of_canonical_concretePlanSources
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (X : AdditiveATerminalData a)
    (h : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (G : PrimitiveFlagMap (.additiveB S C) D) (word : List (Fin a)),
      AdditiveATerminalRegular X G word ∧ ChartFramed G word (additiveATerminalArray X G word) ∧
        ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
        ChartFramedWithConcretePlanSource G word (additiveATerminalArray X G word) ∧
        ∃ P : PrimitivePacketConstruction G word, P.core.tree.array = additiveATerminalArray X G word) :
    ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryConcretePlanSources L := by
  choose hreg hF hraw hsource P hP using h
  let L : RetestablePrimitiveLibrary (.additiveB S C) := {
           packet := P
           descent := fun m n k m' n' k' F F' b b' D D' G G' R word =>
             additiveB_terminal_descent X R word _ _ (hP m n k F b D G word)
               (hP m' n' k' F' b' D' G' word) (hreg m n k F b D G word)
               (hreg m' n' k' F' b' D' G' word)
           chart_frame := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact hF m n k F b D G word
           controlled_family_estimates := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan
               (hsource m n k F b D G word) }
  refine ⟨L, ?_⟩
  intro m n k F b D G word
  change ChartFramedWithConcretePlanSource G word (P m n k F b D G word).core.tree.array
  rw [hP m n k F b D G word]
  exact hsource m n k F b D G word

/-- The canonical terminal arrays supply forward plans on the selected
packets of the retestable library.
Source: `06-additive.tex:1436–1748`; `08-mixed.tex:1426–1469`. -/
theorem additiveB_library_of_canonical_forwardPlanSources
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (X : AdditiveATerminalData a)
    (h : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (G : PrimitiveFlagMap (.additiveB S C) D) (word : List (Fin a)),
      AdditiveATerminalRegular X G word ∧ ChartFramed G word (additiveATerminalArray X G word) ∧
        ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
        ChartFramedWithForwardPlanSource G word (additiveATerminalArray X G word) ∧
        ∃ P : PrimitivePacketConstruction G word, P.core.tree.array = additiveATerminalArray X G word) :
    ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryForwardPlanSources L := by
  choose hreg hF hraw hsource P hP using h
  let L : RetestablePrimitiveLibrary (.additiveB S C) := {
           packet := P
           descent := fun m n k m' n' k' F F' b b' D D' G G' R word =>
             additiveB_terminal_descent X R word _ _ (hP m n k F b D G word)
               (hP m' n' k' F' b' D' G' word) (hreg m n k F b D G word)
               (hreg m' n' k' F' b' D' G' word)
           chart_frame := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact hF m n k F b D G word
           controlled_family_estimates := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan
               ((hsource m n k F b D G word).concretePlan) }
  refine ⟨L, ?_⟩
  intro m n k F b D G word
  change ChartFramedWithForwardPlanSource G word (P m n k F b D G word).core.tree.array
  rw [hP m n k F b D G word]
  exact hsource m n k F b D G word

/-- The original early packet fraction and threshold retain forward chart plan
sources on the resulting library's selected arrays.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`. -/
theorem additive_b_packets_of_small_inputs_with_forwardPlanSources : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A),
      ∃ θ : ℝ, max 1 T.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          C.parameterSlack ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryForwardPlanSources L := by
  obtain ⟨c, hc, hpackets⟩ := exists_additiveB_canonical_packets_with_forwardPlanSource
  refine ⟨c, hc, fun {S} {T} {A} P => ?_⟩
  obtain ⟨θ, hθ, hX⟩ := hpackets P
  exact ⟨θ, hθ, fun a K C hθC ha hi hp =>
    let ⟨X, hXC⟩ := hX a K C hθC ha hi hp
    additiveB_library_of_canonical_forwardPlanSources X hXC⟩

/-- The original early packet fraction and threshold retain concrete chart plan
sources on the resulting library's selected arrays.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`. -/
theorem additive_b_packets_of_small_inputs_with_concretePlanSources : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A),
      ∃ θ : ℝ, max 1 T.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          C.parameterSlack ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryConcretePlanSources L := by
  obtain ⟨c, hc, hpackets⟩ := additive_b_packets_of_small_inputs_with_forwardPlanSources
  refine ⟨c, hc, fun {S} {T} {A} P => ?_⟩
  obtain ⟨θ, hθ, hlib⟩ := hpackets P
  exact ⟨θ, hθ, fun a K C hθC ha hi hp =>
    (hlib a K C hθC ha hi hp).imp fun _ hs => hs.concretePlans⟩

/-- The original fixed-fraction library bounds precede all certificates,
with forward chart plan sources retained on the same selected library.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`;
`10-terminal.tex:76–80`. -/
theorem additive_b_retestable_library_with_forwardPlanSources :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
      (P : AdditiveBCommonPrimitives A), ∃ B : AdditiveBLibrarySize P,
        κ (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ B.amplitude ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.inputRadius ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), B.Compatible C →
          ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryForwardPlanSources L := by
  obtain ⟨c, hc, hpackets⟩ := additive_b_packets_of_small_inputs_with_forwardPlanSources
  let κ : AdditiveBRoomData → ℝ := fun D => min (c D) (1 / 32)
  have hκ : ∀ D, 0 < κ D := fun D => lt_min (hc D) (by norm_num)
  refine ⟨κ, hκ, fun {S} {T} {A} P => ?_⟩
  obtain ⟨θ, hθ, hlib⟩ := hpackets P
  obtain ⟨B, hBθ, hBa, hBi, hBp⟩ := exists_residual_library_size_aperture P
    (κ (additiveBRoomData S)) θ (hκ _) (min_le_right _ _) hθ
  have hm : 0 ≤ min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) :=
    le_min (le_min (le_min P.profileRadius_positive.le A.formal.fastRadius_positive.le)
      T.geometry.tilt_positive.le)
      (mul_nonneg (div_nonneg P.ordinaryRadius_positive.le T.stateRadius_positive.le)
        A.formal.fastRadius_positive.le)
  have ho : 0 ≤ P.ordinaryRadius := P.ordinaryRadius_positive.le
  refine ⟨B, le_of_eq hBa.symm, le_of_eq hBi.symm, le_of_eq hBp.symm, fun a K C hC => ?_⟩
  obtain ⟨hthreshold, hamplitude, hinput, hparameter⟩ := hC
  refine hlib a K C (hBθ ▸ hthreshold) ?_ ?_ ?_
  · exact hamplitude.trans (hBa ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) hm)
  · exact hinput.trans (hBi ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) ho)
  · exact hparameter.trans (hBp ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) ho)

/-- The original fixed-fraction library bounds precede all certificates,
with concrete chart plan sources retained on the same selected library.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`;
`10-terminal.tex:76–80`. -/
theorem additive_b_retestable_library_with_concretePlanSources :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
      (P : AdditiveBCommonPrimitives A), ∃ B : AdditiveBLibrarySize P,
        κ (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ B.amplitude ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.inputRadius ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), B.Compatible C →
          ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryConcretePlanSources L := by
  obtain ⟨κ, hκ, libs⟩ := additive_b_retestable_library_with_forwardPlanSources
  refine ⟨κ, hκ, fun {S} {T} {A} P => ?_⟩
  obtain ⟨B, hBa, hBi, hBp, hlib⟩ := libs P
  exact ⟨B, hBa, hBi, hBp, fun a K C hC =>
    (hlib a K C hC).imp fun _ hs => hs.concretePlans⟩

#print axioms additiveB_library_of_canonical_forwardPlanSources
#print axioms additive_b_retestable_library_with_forwardPlanSources

end Hilbert16.RawPackets
