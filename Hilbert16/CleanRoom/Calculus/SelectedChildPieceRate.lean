import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalPieceSourcesClock
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.UniformFamilies
/-! # Coupled piece sources with inherited clock values

The numerical losses of the selected reply are paid by rate and gap
comparisons. Adding those comparisons to the bounds preserves their clock
allowance while supplying both coupled multipliers and the actual piece sources.
Source: `03-separation.tex:174–205,379–411,1065–1116`; `04-calculus.tex:59–72,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The coupled piece sources, with a threshold that reads at most the original clock values. -/
theorem exists_uniform_piece_sources_clockWithin_withRate {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (p : Fin m) (ell : Space m)
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hzeroth : [] ∈ R.derivatives)
    (paid : NumericalSourceLossesOn E B) {v : ℝ} (clock : ClockValuesAtMost B.threshold v)
    (hnorm : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧ ClockValuesAtMost H₀ v ∧ ∃ (N : ℕ) (c K : ℝ), 0 < c ∧ 0 < K ∧ c = B.sourcePrecision / 2 ∧
      ∀ H : RateThreshold m, ThresholdAbove A H H₀ → ThresholdAbove A H B.threshold →
        ∀ i sign (j : Fin m) (_hj : j ≤ p)
          (V : FormulaEvaluation (E i) (coupledFormula sign j p ell)
            (((A.test i).geometry.room sign j).domain ∩
              (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)),
          ∃ P : PieceSourcesAt (E i) H sign j (V.jet []), P.count ≤ N ∧
            ∀ q, sourceWithin (P.source q) c K := by
  obtain ⟨H₀, hgate, clock₀, _, K, hK, data⟩ :=
    exists_uniform_piece_source_data_clockWithin B p ell hraw hzeroth paid clock
  refine ⟨H₀, hgate, clock₀, B.sourceCount + m * m * B.sourceCount, B.sourcePrecision / 2, K,
    half_pos B.sourcePrecision_positive, hK, rfl, ?_⟩
  intro H hH hB i sign j hj V
  obtain ⟨count, source, hcount, support, hexact, hbounds⟩ := data H hH i sign j hj V
  refine ⟨⟨count, source, support, ?_⟩, hcount, hbounds⟩
  intro z hz
  have hw : (A.test i).InWindow B.threshold z.re := ⟨hz.2.1, hB i z.re hz.2.2⟩
  exact hexact z hz ((B.coverage i z hw).1 sign _
    (Or.inl ⟨j, _, rfl, hraw sign j hj, hz.1⟩))

#print axioms exists_uniform_piece_sources_clockWithin_withRate

end Hilbert16.CleanRoom
