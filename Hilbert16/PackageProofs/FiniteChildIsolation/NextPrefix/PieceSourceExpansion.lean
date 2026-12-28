import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogDefectWeights
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceValues
/-!
# The coupled piece defect as a sum of its original sources

The exact product rule and triangular background expansion express the
defect as a finite sum of the raw and background source functions from the
same differentiated packet bounds. Multipliers are retained explicitly.
Source: 03-separation.tex:174–205,270–294,379–411; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

def coupledBackgroundMultiplier (T : PacketTest F n b R) (sign : Bool) (j p : Fin m)
    (ell : Space m) (l r : Fin m) (raw : ℂ → ℂ) : ℂ → ℂ := fun z =>
  raw z * coupledFactor T sign j p ell z *
    ((((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
      ((T.geometry.determination sign j).scale l z *
        logDefectWeight T.geometry sign j l r z))

def pieceRawSources (B : DifferentiatedPacketBounds A E) (hzeroth : [] ∈ R.derivatives)
    (i : ι) (sign : Bool) (j : Fin m) (ell : Space m)
    (hraw : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels) :=
  B.sources i sign j (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (Or.inl ⟨prefixCoefficients ell j, rfl, Or.inl hraw⟩) [] hzeroth .path

def pieceBackgroundSources (B : DifferentiatedPacketBounds A E)
    (hzeroth : [] ∈ R.derivatives) (i : ι) (sign : Bool) (j r : Fin m) :=
  B.sources i sign j (.background sign j r) (Or.inr (Or.inl ⟨r, rfl⟩)) [] hzeroth .path

/-- The logarithm defects expand into the band background sources on the admitted band.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
theorem logarithm_defect_source_expansion (B : DifferentiatedPacketBounds A E)
    {hzeroth : [] ∈ R.derivatives} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (A.test i).admittedRegion B.threshold sign j .band) (l : Fin m) :
    pathDefect (((A.test i).geometry.determination sign j).logarithm l) z =
      ∑ r : Fin m, ∑ q,
        logDefectWeight (A.test i).geometry sign j l r z *
          ((pieceBackgroundSources B hzeroth i sign j r).source q).value z := by
  rw [logDefectWeight_background_expansion sign j hz.1.1 l]
  apply Finset.sum_congr rfl
  intro r _
  rw [band_background_defect_eq_sources_from_bounds B hz.1 hz.2, Finset.mul_sum]
  rfl

/-- The coupled piece defect expands into the raw and band background sources on the
admitted band, where the evaluation represents the raw label.
Source: 03-separation.tex:174–205,270–294,379–411; 04-calculus.tex:101–127. -/
theorem coupled_piece_defect_source_expansion (B : DifferentiatedPacketBounds A E)
    (hzeroth : [] ∈ R.derivatives) (i : ι) (sign : Bool) (j p : Fin m) (ell : Space m)
    (V : FormulaEvaluation (E i) (coupledFormula sign j p ell)
      (((A.test i).geometry.room sign j).domain ∩
        (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hraw : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    {z : ℂ} (hz : z ∈ (A.test i).admittedRegion B.threshold sign j .band)
    (hzD : z ∈ (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :
    pathDefect (V.jet []) z =
      (∑ q, coupledFactor (A.test i) sign j p ell z *
        ((pieceRawSources B hzeroth i sign j ell hraw).source q).value z) +
      ∑ l : Fin m, ∑ r : Fin m, ∑ q,
        coupledBackgroundMultiplier (A.test i) sign j p ell l r
          (((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []) z *
            ((pieceBackgroundSources B hzeroth i sign j r).source q).value z := by
  have hrawExact :
      pathDefect (((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []) z =
        ∑ q, ((pieceRawSources B hzeroth i sign j ell hraw).source q).value z := by
    exact (pieceRawSources B hzeroth i sign j ell hraw).exact_sum z
      ⟨hz, Or.inl ⟨j, prefixCoefficients ell j, rfl, hraw, hz.1⟩⟩
  rw [coupled_piece_pathDefect (E i) sign j p ell V hraw ⟨hz.1.1, hzD⟩, hrawExact,
    Finset.mul_sum]
  congr 1
  simp_rw [logarithm_defect_source_expansion B (hzeroth := hzeroth) hz]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  dsimp [coupledBackgroundMultiplier]
  ring

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
