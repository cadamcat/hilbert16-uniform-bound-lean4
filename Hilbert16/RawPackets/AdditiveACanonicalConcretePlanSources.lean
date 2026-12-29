import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeDataExists
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.AdditiveA.TerminalRegular
import Hilbert16.AdditiveA.Pending.ChargeTerminalAdmissible
/-! # Damped additive packets with concrete plan sources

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
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/-- Retain raw sources and forward plans on every chart frame produced from the continued
passage. Source: `06-additive.tex:1065–1089,1173–1748`. -/
theorem exists_additiveA_packets_of_passage_with_forwardPlanSource : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c' θ : ℝ},
      0 < c' → c' ≤ c (additiveARoomData S) → AdditiveAComplexPassage P c' θ →
      ∃ θ' : ℝ, θ ≤ θ' ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ' ≤ C.threshold →
          C.amplitude ≤ c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
          C.parameterSlack ≤ c' * P.parameterRadius →
          ∃ X : AdditiveATerminalData a, X.Admissible C ∧
            ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
              (D : RealFlagCoordinates F n b) (G : PrimitiveFlagMap (.additiveA S C) D)
              (word : List (Fin a)),
              ChartFramed G word (additiveATerminalArray X G word) ∧
              ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
              ChartFramedWithForwardPlanSource G word (additiveATerminalArray X G word) ∧
              ∃ Q : PrimitivePacketConstruction G word,
                Q.core.tree.array = additiveATerminalArray X G word := by
  obtain ⟨c, hc, h⟩ := exists_additiveA_chargeData
  refine ⟨c, hc, fun {S} {L} {A} P {c' θ} hc' hcc Φ => ?_⟩
  obtain ⟨θ', hθθ', hX⟩ := h P hc' hcc Φ
  refine ⟨θ', hθθ', fun a K C hθC ha hp => ?_⟩
  obtain ⟨X, hXθ, hXroom⟩ := hX a K C hθC ha hp
  refine ⟨X.terminal, additiveA_chargeTerminal_admissible C X hXθ hXroom,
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
theorem exists_additiveA_admissible_packets_with_forwardPlanSource : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A),
      ∃ θ : ℝ, max 1 L.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveARoomData S) *
            min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
          C.parameterSlack ≤ c (additiveARoomData S) * P.parameterRadius →
          ∃ X : AdditiveATerminalData a, X.Admissible C ∧
            ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
              (D : RealFlagCoordinates F n b) (G : PrimitiveFlagMap (.additiveA S C) D)
              (word : List (Fin a)),
              ChartFramed G word (additiveATerminalArray X G word) ∧
              ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
              ChartFramedWithForwardPlanSource G word (additiveATerminalArray X G word) ∧
              ∃ Q : PrimitivePacketConstruction G word,
                Q.core.tree.array = additiveATerminalArray X G word := by
  obtain ⟨c₁, hc₁, hpass⟩ := exists_additiveA_complexPassage
  obtain ⟨c₂, hc₂, hpk⟩ := exists_additiveA_packets_of_passage_with_forwardPlanSource
  refine ⟨fun D => min (c₁ D) (c₂ D), fun D => lt_min (hc₁ D) (hc₂ D), fun {S} {L} {A} P => ?_⟩
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := hpass P _ (lt_min (hc₁ _) (hc₂ _)) (min_le_left _ _)
  obtain ⟨θ', hθθ', h⟩ := hpk P (lt_min (hc₁ _) (hc₂ _)) (min_le_right _ _) Φ
  exact ⟨θ', lt_of_lt_of_le hθ hθθ', h⟩

/-- Canonical regular terminal packets with their actual chart-frame raw
and forward plans. Source: `06-additive.tex:1436–1748`; `08-mixed.tex:1426–1469`. -/
theorem exists_additiveA_canonical_packets_with_forwardPlanSource : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A),
      ∃ θ : ℝ, max 1 L.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveARoomData S) *
            min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
          C.parameterSlack ≤ c (additiveARoomData S) * P.parameterRadius →
          ∃ X : AdditiveATerminalData a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
            (D : RealFlagCoordinates F n b) (G : PrimitiveFlagMap (.additiveA S C) D)
            (word : List (Fin a)),
            AdditiveATerminalRegular X G word ∧
              ChartFramed G word (additiveATerminalArray X G word) ∧
              ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
              ChartFramedWithForwardPlanSource G word (additiveATerminalArray X G word) ∧
              ∃ Q : PrimitivePacketConstruction G word,
                Q.core.tree.array = additiveATerminalArray X G word := by
  obtain ⟨c, hc, h⟩ := exists_additiveA_admissible_packets_with_forwardPlanSource
  refine ⟨c, hc, fun {S} {L} {A} P => ?_⟩
  obtain ⟨θ, hθ, hX⟩ := h P
  refine ⟨θ, hθ, fun a K C hθC ha hp => ?_⟩
  obtain ⟨X, hadm, hpk⟩ := hX a K C hθC ha hp
  exact ⟨X, fun m n k F b D G word =>
    ⟨additiveA_terminal_regular hadm G word, hpk m n k F b D G word⟩⟩

end Hilbert16.RawPackets
