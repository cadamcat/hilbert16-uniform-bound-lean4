import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-!
# Common constants for the fixed source multipliers

Finite coefficient sums and the triangular depth give constants depending
only on the fixed normalization and the flag.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def ellAbsSum {m : ℕ} (ell : Space m) : ℝ := ∑ l : Fin m, |ell l|

def ellLogSum {m : ℕ} (ell : Space m) : ℝ :=
  ∑ l : Fin m, logPlusNorm ((ell l : ℝ) : ℂ)

theorem fin_single_le_sum_real {m : ℕ} (f : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i) (j : Fin m) : f j ≤ ∑ i : Fin m, f i :=
  Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ j)

def flagCoefficientLogBound {m k : ℕ} (F : FlagSignature m k) : ℝ :=
  ∑ r : Fin m, ∑ a : Fin m, logPlusNorm ((F.coefficient r a : ℝ) : ℂ)

theorem flagCoefficient_logPlusNorm_le {m k : ℕ} (F : FlagSignature m k)
    (r a : Fin m) :
    logPlusNorm ((F.coefficient r a : ℝ) : ℂ) ≤ flagCoefficientLogBound F := by
  have hinner : logPlusNorm ((F.coefficient r a : ℝ) : ℂ) ≤
      ∑ b : Fin m, logPlusNorm ((F.coefficient r b : ℝ) : ℂ) :=
    Finset.single_le_sum
      (f := fun b : Fin m => logPlusNorm ((F.coefficient r b : ℝ) : ℂ))
      (fun b _ => logPlusNorm_nonneg _) (Finset.mem_univ a)
  have houter : (∑ b : Fin m, logPlusNorm ((F.coefficient r b : ℝ) : ℂ)) ≤
      flagCoefficientLogBound F :=
    Finset.single_le_sum
      (f := fun q : Fin m => ∑ b : Fin m, logPlusNorm ((F.coefficient q b : ℝ) : ℂ))
      (fun q _ => Finset.sum_nonneg fun b _ => logPlusNorm_nonneg _)
      (Finset.mem_univ r)
  exact hinner.trans houter

theorem flagCoefficientLogBound_nonneg {m k : ℕ} (F : FlagSignature m k) :
    0 ≤ flagCoefficientLogBound F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => logPlusNorm_nonneg _

def sourceLossSlope {m : ℕ} (ell : Space m) : ℝ :=
  2 + ellAbsSum ell + (m + 1 : ℝ) ^ (m + 6)

def sourceLossOffset {m k : ℕ} (F : FlagSignature m k) (ell : Space m)
    (lossConstant : ℝ) : ℝ :=
  (2 + ellAbsSum ell) * lossConstant + ellLogSum ell +
    (m + 1 : ℝ) ^ (m + 6) * (lossConstant + flagCoefficientLogBound F + 1)

theorem coupled_factor_growth_compare {m k : ℕ} {F : FlagSignature m k}
    (ell : Space m) {u lossConstant : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ lossConstant) :
    ellAbsSum ell * (u + lossConstant) ≤
      sourceLossSlope ell * u + sourceLossOffset F ell lossConstant := by
  have hA : 0 ≤ ellAbsSum ell := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hE : 0 ≤ ellLogSum ell := Finset.sum_nonneg fun l _ => logPlusNorm_nonneg _
  have hF : 0 ≤ flagCoefficientLogBound F := flagCoefficientLogBound_nonneg F
  have hQ : 0 ≤ (m + 1 : ℝ) ^ (m + 6) := by positivity
  dsimp [sourceLossSlope, sourceLossOffset]
  nlinarith [hA, hE, hF, hQ, hu, hC]

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
