import Hilbert16.AdditiveA.DispersalPieces
import Hilbert16.AdditiveB.ChargeDataExists
import Hilbert16.AdditiveB.Pending.PassageExistence
import Hilbert16.AdditiveB.Pending.TerminalRegular
import Hilbert16.AdditiveA.Pending.PrefixPlanFits
import Hilbert16.AdditiveA.Pending.PrefixPlanItems
import Hilbert16.AdditiveA.Pending.PrefixPlanKeeps
import Hilbert16.AdditiveB.Pending.ChargeTerminalAdmissible
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
/-! # Residual additive packets with concrete plan sources

The concrete charge prefix, its exact member core, retagging certificate and response recipe
are retained before the chart-frame existential is erased. The passage room
fraction and threshold have the same order of choice as for the canonical
terminal packets.
Source: `06-additive.tex:1065–1089,1173–1434,1436–1748`;
`08-mixed.tex:1426–1469`.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.LocalElimination
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA Hilbert16.AdditiveB

/-- Retain raw sources and forward plans on every chart frame produced from the continued
passage. Source: `06-additive.tex:1065–1089,1173–1748`. -/
theorem exists_additiveB_packets_of_passage_with_forwardPlanSource : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ},
      0 < c' → c' ≤ c (additiveBRoomData S) → AdditiveBComplexPassage P c' θ →
      ∃ θ' : ℝ, θ ≤ θ' ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ' ≤ C.threshold →
          C.amplitude ≤ c' *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c' * P.ordinaryRadius →
          C.parameterSlack ≤ c' * P.ordinaryRadius →
          ∃ X : AdditiveATerminalData a, AdditiveBTerminalAdmissible X C ∧
            ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
              (D : RealFlagCoordinates F n b) (G : PrimitiveFlagMap (.additiveB S C) D)
              (word : List (Fin a)),
              ChartFramed G word (additiveATerminalArray X G word) ∧
              ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
              ChartFramedWithForwardPlanSource G word (additiveATerminalArray X G word) ∧
              ∃ Q : PrimitivePacketConstruction G word,
                Q.core.tree.array = additiveATerminalArray X G word := by
  obtain ⟨c, hc, h⟩ := exists_additiveB_chargeData
  refine ⟨c, hc, fun {S} {T} {A} P {c' θ} hc' hcc Φ => ?_⟩
  obtain ⟨θ', hθθ', hX⟩ := h P hc' hcc Φ
  refine ⟨θ', hθθ', fun a K C hθC ha hi hp => ?_⟩
  obtain ⟨X, hXθ, hXroom⟩ := hX a K C hθC ha hi hp
  refine ⟨X.terminal, additiveB_chargeTerminal_admissible C X hXθ hXroom,
    fun m n k F b D G word => ?_⟩
  let Y := canonicalAdditiveChartDispersal (by exact trivial) X G word
  have hsource := canonicalAdditive_forwardPlanSource (by exact trivial) X G word
  have hraw := hsource.concretePlan.cohortSource.rawSource
  obtain ⟨Q, _, _, _, harray, _, _, _⟩ := Y.exists_chartFramePacket_with_core
  refine ⟨?_, hraw, hsource, Q.toConstruction, harray⟩
  obtain ⟨E₀, V₀, hV₀, hVref₀, hframe⟩ := hraw
  refine ⟨E₀, V₀, hV₀, hVref₀, fun E hE V hV hsub hVref => ?_⟩
  obtain ⟨P, hP, htrans, hlabels, huses, _⟩ := hframe E hE V hV hsub hVref
  exact ⟨P, hP, htrans, hlabels, huses⟩

/-- Retain raw sources and forward plans after choosing the passage threshold.
Source: `06-additive.tex:1065–1089,1173–1748`. -/
theorem exists_additiveB_admissible_packets_with_forwardPlanSource : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A),
      ∃ θ : ℝ, max 1 T.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          C.parameterSlack ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          ∃ X : AdditiveATerminalData a, AdditiveBTerminalAdmissible X C ∧
            ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
              (D : RealFlagCoordinates F n b) (G : PrimitiveFlagMap (.additiveB S C) D)
              (word : List (Fin a)),
              ChartFramed G word (additiveATerminalArray X G word) ∧
              ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
              ChartFramedWithForwardPlanSource G word (additiveATerminalArray X G word) ∧
              ∃ Q : PrimitivePacketConstruction G word,
                Q.core.tree.array = additiveATerminalArray X G word := by
  obtain ⟨c₁, hc₁, hpass⟩ := exists_additiveB_complexPassage
  obtain ⟨c₂, hc₂, hdisp⟩ := exists_additiveB_packets_of_passage_with_forwardPlanSource
  refine ⟨fun D => min (c₁ D) (c₂ D), fun D => lt_min (hc₁ D) (hc₂ D), fun {S} {T} {A} P => ?_⟩
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := hpass P _ (lt_min (hc₁ _) (hc₂ _)) (min_le_left _ _)
  obtain ⟨θ', hθθ', h⟩ := hdisp P (lt_min (hc₁ _) (hc₂ _)) (min_le_right _ _) Φ
  exact ⟨θ', lt_of_lt_of_le hθ hθθ', h⟩

/-- Canonical regular terminal packets with their actual chart-frame raw
and forward plans. Source: `06-additive.tex:1436–1748`; `08-mixed.tex:1426–1469`. -/
theorem exists_additiveB_canonical_packets_with_forwardPlanSource : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A),
      ∃ θ : ℝ, max 1 T.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          C.parameterSlack ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          ∃ X : AdditiveATerminalData a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
            (D : RealFlagCoordinates F n b) (G : PrimitiveFlagMap (.additiveB S C) D)
            (word : List (Fin a)),
            AdditiveATerminalRegular X G word ∧
              ChartFramed G word (additiveATerminalArray X G word) ∧
              ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
              ChartFramedWithForwardPlanSource G word (additiveATerminalArray X G word) ∧
              ∃ Q : PrimitivePacketConstruction G word,
                Q.core.tree.array = additiveATerminalArray X G word := by
  obtain ⟨c, hc, h⟩ := exists_additiveB_admissible_packets_with_forwardPlanSource
  refine ⟨c, hc, fun {S} {T} {A} P => ?_⟩
  obtain ⟨θ, hθ, hX⟩ := h P
  refine ⟨θ, hθ, fun a K C hθC ha hi hp => ?_⟩
  obtain ⟨X, hadm, hpk⟩ := hX a K C hθC ha hi hp
  exact ⟨X, fun m n k F b D G word =>
    ⟨additiveB_terminal_regular hadm G word, hpk m n k F b D G word⟩⟩

end Hilbert16.RawPackets
