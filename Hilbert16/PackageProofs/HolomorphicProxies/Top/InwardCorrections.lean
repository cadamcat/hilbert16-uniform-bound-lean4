import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BiasModulus
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
/-!
# A common inward perturbation for first-band coupled families

The common angular error determines one holomorphic bias and one absolute
vanishing approximation modulus. Every original packet is compared on its
own domain and with its own prescribed logarithm.
Source: 03-separation.tex:117–120,413–433,1376–1379.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The family itself supplies one inward bias before all its members,
indices and points. On its actual room union beyond the stated logarithmic
floor the resulting scales and logarithms are analytic, compatibly lifted
and absolutely close to the original data. The side-error domination and
barrier decrease hold throughout the unit strip with the same choices. -/
theorem exists_firstBand_inward_corrections (G : CoupledFamily A E p ell)
    (hp : p.val = 0) :
    ∃ (bias : ℂ → ℂ) (error : VanishingModulus) (U : ℝ), 0 ≤ U ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1) ∧
      ∀ i z, (∃ sign, z ∈ ((A.test i).geometry.room sign p).domain) → U ≤ z.re →
        17 ≤ (firstBandLog (A.test i) p p z).re →
        (∀ l,
          AnalyticAt ℂ (firstBandBiasedScale (A.test i) p bias l) z ∧
          AnalyticAt ℂ (firstBandBiasedLog (A.test i) p bias l) z ∧
          Complex.exp (firstBandBiasedLog (A.test i) p bias l z) =
            firstBandBiasedScale (A.test i) p bias l z ∧
          ‖firstBandBiasedScale (A.test i) p bias l z - firstBandScale (A.test i) p l z‖ ≤
            error.value z.re ∧
          ‖firstBandBiasedLog (A.test i) p bias l z - firstBandLog (A.test i) p l z‖ ≤
            error.value z.re) ∧
        (∀ sign l, p ≤ l → z ∈ coupledDomain (A.test i).geometry sign p →
          ‖firstBandBiasedScale (A.test i) p bias l z - (G.packet i sign).rate l z‖ ≤
            error.value z.re) ∧
        (|z.im| ≤ 1 →
          (sideBiasTarget A.geometry_error).value z.re ≤ (bias z).re ∧
          (∀ sign, z ∈ ((A.test i).geometry.room sign p).domain →
            ((A.test i).geometry.sideDefining sign p z).re = 0 →
            (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z).re < 0) ∧
          ∀ W K : ℝ, 2 ≤ K → K ≤ 4 →
            ‖firstBandBiasedBarrier (A.test i) p bias W K z -
                firstBandBarrier (A.test i) p W K z + bias z‖ ≤ ‖bias z‖ / 8 ∧
            (firstBandBiasedBarrier (A.test i) p bias W K z).re ≤
              (firstBandBarrier (A.test i) p W K z).re - (3 / 4 : ℝ) * (bias z).re) := by
  obtain ⟨bias, δ, U, hU, hanalytic, hlimit, hbound⟩ :=
    exists_common_inward_bias A.geometry_error
  let error : VanishingModulus :=
    { value := fun u => 2 * δ.value u
      nonnegative := fun u => mul_nonneg (by norm_num) (δ.nonnegative u)
      tends_zero := by simpa only [mul_zero] using δ.tends_zero.const_mul 2 }
  have hδ (u : ℝ) : δ.value u ≤ error.value u := by
    change δ.value u ≤ 2 * δ.value u
    linarith [δ.nonnegative u]
  refine ⟨bias, error, U, hU, hanalytic, hlimit, fun z hz => (hbound z hz).1, ?_⟩
  intro i z hz hUz hfloor
  obtain ⟨hbias, hδbias, hstrip⟩ := hbound z hUz
  have hbiasAt : AnalyticAt ℂ bias z :=
    hanalytic z (by change -1 < z.re; linarith [hU.trans hUz])
  have hsmall : ‖bias z‖ / Real.exp (firstBandLog (A.test i) p p z).re ≤ 1 / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (firstBandLog (A.test i) p p z).re]
  refine ⟨?_, ?_, ?_⟩
  · intro l
    obtain ⟨hscale, hlog⟩ := firstBandBiased_approximation (A.test i) p bias z hfloor hbias l
    exact ⟨firstBandBiasedScale_analyticAt (E i) hp hz hbiasAt l,
      firstBandBiasedLog_analyticAt (E i) hp hz hbiasAt hsmall l,
      firstBandBiased_exp_identity (A.test i) p bias z hsmall l,
      hscale.trans (hδbias.trans (hδ z.re)),
      hlog.trans (mul_le_mul_of_nonneg_left hδbias (by norm_num))⟩
  · intro sign l hl hcoupled
    rw [← firstBandScale_eq_rate G hp i sign l hl hcoupled]
    exact (firstBandBiased_approximation (A.test i) p bias z hfloor hbias l).1.trans
      (hδbias.trans (hδ z.re))
  · intro him
    obtain ⟨hmajorant, hsector⟩ := hstrip him
    exact ⟨hmajorant,
      fun sign hzroom hside => firstBandBiasedBarrier_re_neg_on_side A E hp i sign bias
        hzroom hside hfloor hbias hsector hmajorant,
      fun W K hK hKupper => firstBandBiasedBarrier_decrease
      (A.test i) p bias W K z hfloor hK hKupper hbias hsector⟩

end Hilbert16.PackageProofs.HolomorphicProxies
