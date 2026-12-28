import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.PackageProofs.TerminalIsolation.UniformPieceSourceData
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.UniformFamilies
/-!
# Sources of the coupled pieces of a family with common constants

Every coupled piece of every member has the sources of its derivative defect on its admitted band,
with one bound on their number, one precision and one prefactor, at every window point ready for any
threshold above the family bounds' threshold and one gated threshold.
Source: 03-separation.tex:174–205,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Proof outline: the Leibniz identity splits the coupled defect into a raw defect and a sum of
logarithm defects. The raw decomposition supplies the first family of terms; the triangular
logarithm expansion expresses the others through background defects. Multiplication transfers each
term to a packet source, while a common gated loss bound preserves half of the source precision and
absorbs the uniform prefactor. A finite sum index records the raw sources and all background terms. -/
/-- Sources of all coupled pieces of a family with common constants.
Source: 03-separation.tex:174–205,1065–1116; 04-calculus.tex:101–127. -/
theorem exists_uniform_piece_sources {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (p : Fin m) (ell : Space m)
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hzeroth : [] ∈ R.derivatives)
    (hnorm : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧ ∃ (N : ℕ) (c K : ℝ), 0 < c ∧ 0 < K ∧
      ∀ H : RateThreshold m, ThresholdAbove A H H₀ → ThresholdAbove A H B.threshold →
        ∀ i sign (j : Fin m) (_hj : j ≤ p)
          (V : FormulaEvaluation (E i) (coupledFormula sign j p ell)
            (((A.test i).geometry.room sign j).domain ∩
              (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)),
          ∃ P : PieceSourcesAt (E i) H sign j (V.jet []), P.count ≤ N ∧
            ∀ q, sourceWithin (P.source q) c K := by
  obtain ⟨H₀, hgate, _, K, hK, data⟩ :=
    Hilbert16.PackageProofs.TerminalIsolation.exists_uniform_piece_source_data B p ell hraw hzeroth
  refine ⟨H₀, hgate, B.sourceCount + m * m * B.sourceCount, B.sourcePrecision / 2, K,
    half_pos B.sourcePrecision_positive, hK, ?_⟩
  intro H hH hB i sign j hj V
  obtain ⟨count, source, hcount, support, hexact, hbounds⟩ := data H hH i sign j hj V
  refine ⟨⟨count, source, support, ?_⟩, hcount, hbounds⟩
  intro z hz
  have hw : (A.test i).InWindow B.threshold z.re := ⟨hz.2.1, hB i z.re hz.2.2⟩
  exact hexact z hz ((B.coverage i z hw).1 sign _
    (Or.inl ⟨j, _, rfl, hraw sign j hj, hz.1⟩))

end Hilbert16.Separation
