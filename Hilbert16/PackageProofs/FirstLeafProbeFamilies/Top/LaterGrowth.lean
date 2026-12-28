import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AdjacentRates
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
import Hilbert16.Retest.PrefixSupport
/-!
# Entering losses in the actual child growth estimates

Beyond the working anchor, the entering exceptional constant is at most
a common multiple of the preceding reference logarithm. The original
next-band raw growth estimate therefore has only its next current scale
and a fixed reference-logarithm loss on the whole preceding owning fringe.
Source: 02-flags.tex:793–805; 03-separation.tex:1380–1392,1300–1326.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- A common exponential upper bound for every real speed on every
original angular band. The exponent depends only on the common controls. -/
theorem probe_real_speed_exponential_bound (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (p l : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).domain) :
    (A.test i).path.rate l z.re ≤ A.commonBound * Real.exp
      (((A.polylogBound : ℝ) + 1) * (A.test i).path.referenceLog l z.re) := by
  let f := (A.test i).path.referenceLog l z.re
  have hf : 1 < f := (A.test i).geometry.reference_positive sign p l z.re hz.1
  have hlog : 0 ≤ Real.log f := Real.log_nonneg hf.le
  have he : f ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
  have hbase : 1 + Real.log f ≤ Real.exp f :=
    (by linarith [Real.log_le_sub_one_of_pos (show 0 < f by linarith)] :
      1 + Real.log f ≤ f).trans he
  have hpow : (1 + Real.log f) ^ (A.test i).geometry.polylogPower ≤
      (Real.exp f) ^ A.polylogBound :=
    (pow_le_pow_left₀ (by linarith) hbase _).trans
      (pow_le_pow_right₀ (by linarith [Real.add_one_le_exp f]) (A.polylog_bound i))
  have hfirst : (A.test i).geometry.constant * f ≤ A.commonBound * Real.exp f :=
    mul_le_mul (A.geometry_bound i) he (by linarith) A.commonBound_positive.le
  calc
    _ ≤ (A.test i).geometry.constant * f *
        (1 + Real.log f) ^ (A.test i).geometry.polylogPower :=
      ((A.test i).geometry.real_rate_bounds sign p l z.re hz.1).2
    _ ≤ (A.commonBound * Real.exp f) * (Real.exp f) ^ A.polylogBound :=
      mul_le_mul hfirst hpow (pow_nonneg (by linarith) _)
        (mul_nonneg A.commonBound_positive.le (Real.exp_pos f).le)
    _ = _ := by rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2 <;> ring

/-- The exceptional loss entering the next band is paid by one common
multiple of the current reference logarithm. No bound on the individual
uncapped anchor or on a return to a smaller ordinary room is required. -/
theorem probe_entering_exceptional_bound (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).fringe)
    (hanchor : (A.test i).workingAnchor ≤ z.re) :
    (A.test i).path.enteringExceptional ⟨p.val + 1, hp⟩ ≤
      (A.commonBound ^ 2 + A.commonBound + (A.polylogBound : ℝ) + 2) *
        (A.test i).path.referenceLog p z.re := by
  let T := A.test i
  let f := T.path.referenceLog p z.re
  let next : Fin m := ⟨p.val + 1, hp⟩
  let d := T.path.enteringExceptional next
  have hf : 1 < f := T.geometry.reference_positive sign p p z.re hz.1.1
  have hnext := probe_fringe_next_usable sign p hp z hz
  have hidx : (⟨next.val - 1, by dsimp [next]; omega⟩ : Fin m) = p := by
    apply Fin.ext
    dsimp [next]
  have hcommon : 0 < A.commonBound := A.commonBound_positive
  by_cases hd : d ≤ T.geometry.constant
  · have hconst : d ≤ A.commonBound := hd.trans (A.geometry_bound i)
    change d ≤ _ * f
    nlinarith [sq_nonneg A.commonBound, (show (0 : ℝ) ≤ A.polylogBound by positivity)]
  · have hlarge := T.geometry.exceptional_large_speed sign next
      (by dsimp [next]; omega) z.re hnext.1.1 (lt_of_not_ge hd)
    rw [hidx] at hlarge
    have htime : 0 ≤ z.re - T.path.anchor := by
      linarith [T.working_anchor_after_tuning]
    have hexp : 1 ≤ Real.exp (z.re - T.path.anchor) := Real.one_le_exp htime
    have hproduct : Real.exp d ≤ T.geometry.constant * T.path.rate p z.re := by
      have hmul := (div_le_iff₀ T.geometry.constant_positive).mp hlarge
      calc
        _ ≤ Real.exp d * Real.exp (z.re - T.path.anchor) :=
          le_mul_of_one_le_right (Real.exp_pos d).le hexp
        _ ≤ _ := hmul.trans_eq (mul_comm _ _)
    have hspeed := probe_real_speed_exponential_bound A i sign p p z hz.1
    have hscale : T.geometry.constant * T.path.rate p z.re ≤
        A.commonBound ^ 2 * Real.exp (((A.polylogBound : ℝ) + 1) * f) := by
      calc
        _ ≤ A.commonBound * (A.commonBound *
            Real.exp (((A.polylogBound : ℝ) + 1) * f)) :=
          mul_le_mul (A.geometry_bound i) hspeed
            (T.geometry.rates_positive sign p z.re hz.1.1).le
            A.commonBound_positive.le
        _ = _ := by ring
    have hdlog : d ≤ A.commonBound ^ 2 + ((A.polylogBound : ℝ) + 1) * f := by
      apply Real.exp_le_exp.mp
      calc
        _ ≤ A.commonBound ^ 2 * Real.exp (((A.polylogBound : ℝ) + 1) * f) :=
          hproduct.trans hscale
        _ ≤ Real.exp (A.commonBound ^ 2) *
            Real.exp (((A.polylogBound : ℝ) + 1) * f) :=
          mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (A.commonBound ^ 2)] :
              A.commonBound ^ 2 ≤ Real.exp (A.commonBound ^ 2)) (Real.exp_pos _).le
        _ = _ := (Real.exp_add _ _).symm
    change d ≤ _ * f
    nlinarith [sq_nonneg A.commonBound]

/-- The literal raw child of the original response has a common growth
bound without an entering exceptional constant, on its entire owning fringe. -/
theorem probe_child_fringe_growth_without_exception (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m)
    (hp : p.val + 1 < m) (a : ℝ)
    (requested : (sign, PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a) ∈ R.labels)
    (hzero : [] ∈ R.derivatives) (i : ι) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).fringe)
    (hanchor : (A.test i).workingAnchor ≤ z.re)
    (hready : B.threshold.Ready (A.test i).path z.re) :
    logPlusNorm (((E i).raw sign (PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z) ≤
        B.constant * (((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale
          ⟨p.val + 1, hp⟩ z).re +
        (B.constant * (A.commonBound ^ 2 + A.commonBound + (A.polylogBound : ℝ) + 2)) *
          (A.test i).path.referenceLog p z.re := by
  have hraw := probe_child_fringe_growth B ν sign p hp a requested hzero i z hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, hready⟩
  have hexception := mul_le_mul_of_nonneg_left
    (probe_entering_exceptional_bound A i sign p hp z hz hanchor) B.constant_positive.le
  nlinarith

/-- All actual child growth estimates can be read at the current inner
background. One family threshold pays both the original bound and the
adjacent change of its next current scale, including the exceptional loss. -/
theorem probe_child_current_background_growth (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (hzero : [] ∈ R.derivatives) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p (hp : p.val + 1 < m) a,
        (sign, PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a) ∈
          R.labels → ∀ z, z ∈ ((A.test i).geometry.room sign p).fringe →
        (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        logPlusNorm (((E i).raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z) ≤
          B.constant * (((A.test i).geometry.determination sign p).scale
            ⟨p.val + 1, hp⟩ z).re +
          (B.constant * (A.commonBound ^ 2 + A.commonBound + (A.polylogBound : ℝ) + 2)) *
            (A.test i).path.referenceLog p z.re + B.constant := by
  obtain ⟨H₀, hH₀, hrates⟩ := probe_adjacent_rates_convergence B 1 zero_lt_one
  let H : RateThreshold m := ⟨H₀.comparisons ++ B.threshold.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact B.threshold_expressions e he
  · intro i sign p hp a requested z hz hanchor hready
    have hraw := probe_child_fringe_growth_without_exception B ν sign p hp a
      requested hzero i z hz hanchor
      (fun e he => hready e (List.mem_append_right _ he))
    have hnext : p < (⟨p.val + 1, hp⟩ : Fin m) := by change p.val < p.val + 1; omega
    have hdiff := (hrates i sign p hp ⟨p.val + 1, hp⟩ z hnext hz
      (fun e he => hready e (List.mem_append_left _ he))).2
    have hre := (Complex.re_le_norm
      (((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale
        ⟨p.val + 1, hp⟩ z -
      ((A.test i).geometry.determination sign p).scale ⟨p.val + 1, hp⟩ z))
    rw [norm_sub_rev] at hdiff
    have hscale : (((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale
        ⟨p.val + 1, hp⟩ z).re ≤
        (((A.test i).geometry.determination sign p).scale ⟨p.val + 1, hp⟩ z).re + 1 := by
      simp only [Complex.sub_re] at hre
      linarith
    have hmul := mul_le_mul_of_nonneg_left hscale B.constant_positive.le
    linarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
