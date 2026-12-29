import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
/-!
# Uniform decay of fixed losses at selected joins

The real speed bound gives a common polynomial denominator for the join
cost. Its exponential numerator absorbs every fixed exponential loss in
the reference logarithm, uniformly on the original controlled family.
Source: 03-separation.tex:187–204,291–294,1300–1326,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The common real speed bounds give an explicit common lower envelope
for the actual join cost, throughout all original band domains. -/
theorem probe_join_cost_lower (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (p : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).domain) :
    Real.exp ((A.test i).path.referenceLog p z.re) /
      (A.commonBound * (1 + (A.test i).path.referenceLog p z.re) ^ (A.polylogBound + 1)) ≤
      (A.test i).path.joinCost p z.re := by
  let f := (A.test i).path.referenceLog p z.re
  have hf : 1 < f := (A.test i).geometry.reference_positive sign p p z.re hz.1
  have hlog : 0 ≤ Real.log f := Real.log_nonneg hf.le
  have hlogf : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : (1 + Real.log f) ^ (A.test i).geometry.polylogPower ≤
      (1 + f) ^ A.polylogBound :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (A.polylog_bound i))
  have hrate := ((A.test i).geometry.real_rate_bounds sign p p z.re hz.1).2
  have hconstant : (A.test i).geometry.constant * f ≤ A.commonBound * (1 + f) := by
    calc
      _ ≤ A.commonBound * f := mul_le_mul_of_nonneg_right (A.geometry_bound i) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) A.commonBound_positive.le
  have hupper : (A.test i).path.rate p z.re ≤ A.commonBound * (1 + f) ^ (A.polylogBound + 1) := by
    calc
      _ ≤ (A.test i).geometry.constant * f *
          (1 + Real.log f) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ (A.commonBound * (1 + f)) * (1 + f) ^ A.polylogBound :=
        mul_le_mul hconstant hpow (pow_nonneg (by linarith) _)
          (mul_nonneg A.commonBound_positive.le (by linarith))
      _ = _ := by rw [pow_succ]; ring
  exact div_le_div_of_nonneg_left (Real.exp_pos f).le
    ((A.test i).geometry.rates_positive sign p z.re hz.1) hupper

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
