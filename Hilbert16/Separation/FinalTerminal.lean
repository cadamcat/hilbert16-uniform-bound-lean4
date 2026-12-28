import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.FinalZeroMargins
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.FreeCorrections
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.SmallestLog
import Hilbert16.Separation.TerminalBarrier
/-!
At the final retained index, the explicit exponential barrier represents
the actual corrected barrier on the whole clipped domain, including all
inner joins. On the entire original final band it also represents the
terminal barrier, whose raw-barrier error is uniformly vanishing.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- A common vertical decay modulus can start at any existing floor on
which the function is already bounded by one. The finite left interval
is filled without moving that floor. -/
theorem exists_vertical_decay_modulus_from_floor {f : ℂ → ℂ} {floor : ℝ}
    (hlimit : Tendsto f (comap Complex.re atTop) (𝓝 0))
    (hbounded : ∀ z : ℂ, floor ≤ z.re → ‖f z‖ ≤ 1) :
    ∃ error : VanishingModulus, ∀ z : ℂ, floor ≤ z.re → ‖f z‖ ≤ error.value z.re := by
  obtain ⟨error, U, herror⟩ := exists_vertical_decay_modulus hlimit
  let value (u : ℝ) := if U ≤ u then error.value u else 1
  have hnonnegative (u : ℝ) : 0 ≤ value u := by
    dsimp only [value]
    split_ifs
    · exact error.nonnegative u
    · norm_num
  have hvalue : Tendsto value atTop (𝓝 0) := by
    apply error.tends_zero.congr'
    filter_upwards [eventually_ge_atTop U] with u hu
    simp only [value, ite_eq_left hu]
  refine ⟨⟨value, hnonnegative, hvalue⟩, ?_⟩
  intro z hz
  change ‖f z‖ ≤ value z.re
  dsimp only [value]
  split_ifs with hU
  · exact (herror z hU).1
  · exact hbounded z hz

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem later_indices_empty {i : ι} (hp : p = (A.test i).path.smallestNode) :
    Finset.univ.filter (p < ·) = (∅ : Finset (Fin m)) := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have hlt := (Finset.mem_filter.mp hr).2
  have hlast := (A.test i).path.smallest_last
  rw [← hp] at hlast
  have := r.isLt
  change p.val < r.val at hlt
  omega

/-- The actual final corrected barrier is the same explicit exponential
model on the whole clipped union, even inside earlier bands and collars.
There is no cut, readiness or pure-outer-piece restriction. -/
theorem inwardBiasedCoupledBarrier_smallest_eq_exp_model (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) (ub W K : ℝ) (bias : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) :
    inwardBiasedCoupledBarrier G i ub bias W K z =
      scalePowerBarrier (Complex.exp (Complex.exp z) - bias z)
        (subtractiveLogLift (Complex.exp z) (bias z)) K := by
  obtain ⟨r, hr⟩ := (A.test i).path.smallest_free
  have hrp : F.freeNode r = p := hr.trans hp.symm
  have horiginal : z ∈ fullCoupledDomain (A.test i).geometry p := by
    obtain ⟨sign, hsign⟩ := hz
    exact ⟨sign, (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign⟩
  have heq : (A.test i).path.freeLog z r = Complex.exp z := by
    obtain ⟨sign, j, _, hband, _⟩ := horiginal
    exact smallest_freeLog_eq_exp_on_band (A.test i).geometry hr sign j hband
  have hscale := correctedFullCoupledRate_free_eqOn Q i ub r (by rw [hrp]) horiginal
  have hlog := correctedCoupledLogarithm_free_eqOn Q i ub r hz
  rw [hrp] at hscale hlog
  dsimp only at hscale hlog
  rw [heq] at hscale hlog
  simp only [inwardBiasedCoupledBarrier, later_indices_empty hp, Finset.sum_empty,
    mul_zero, sub_zero, inwardBiasedCoupledRate, inwardBiasedCoupledLogarithm, ite_true,
    hscale, hlog, scalePowerBarrier]

/-- On any original final-band point admitted to the full clipped union,
the actual terminal and corrected barriers agree. This includes every
inner collar and either sign, without an outer-piece hypothesis. -/
theorem terminalInwardBarrier_smallest_eq_corrected (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    (ub W K : ℝ) (bias : ℂ → ℂ) {z : ℂ}
    (hband : z ∈ ((A.test i).geometry.room sign p).domain)
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) :
    terminalInwardBarrier G i sign ub W K bias z =
      inwardBiasedCoupledBarrier G i ub bias W K z :=
  (terminalInwardBarrier_smallest_eqOn Q hp sign ub W K bias hband).trans
    (inwardBiasedCoupledBarrier_smallest_eq_exp_model Q hp ub W K bias hz).symm

/-- The final terminal barrier is the literal raw final-band scale with
the bias subtracted and its logarithm compatibly lifted. The identity is
pointwise everywhere, including outside that band's original domain. -/
theorem terminalInwardBarrier_smallest_eq_subtractive_raw (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) (sign : Bool)
    (ub W K : ℝ) (bias : ℂ → ℂ) (z : ℂ) :
    terminalInwardBarrier G i sign ub W K bias z =
      scalePowerBarrier (((A.test i).geometry.determination sign p).scale p z - bias z)
        (subtractiveLogLift (((A.test i).geometry.determination sign p).logarithm p z)
          (bias z)) K := by
  obtain ⟨r, hr⟩ := (A.test i).path.smallest_free
  have hrp : F.freeNode r = p := hr.trans hp.symm
  have hzero := fullCoupledRateCorrection_free_eq_zero Q i ub r (by rw [hrp])
  rw [hrp] at hzero
  simp only [terminalInwardBarrier, later_indices_empty hp, Finset.sum_empty, mul_zero,
    sub_zero, terminalCoupledRate, terminalCoupledLogarithm, hzero, Pi.zero_apply,
    subtractiveLogLift, zero_div, sub_zero, Complex.log_one, add_zero]

/-- On the entire original final band, the actual terminal/raw barrier
error is at most twice the absolute bias, with no sector assumption. -/
theorem norm_terminalInwardBarrier_smallest_sub_raw_le (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    {ub W K : ℝ} {bias : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign p).domain)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hreference : 18 ≤ (A.test i).path.referenceLog p z.re)
    (hK : 2 ≤ K) (hKupper : K ≤ 4) (hsmall : ‖bias z‖ ≤ 1) :
    ‖terminalInwardBarrier G i sign ub W K bias z -
        ((A.test i).geometry.determination sign p).barrier p W K z‖ ≤ 2 * ‖bias z‖ := by
  have hreal := (abs_le.mp ((A.test i).geometry.angular_real sign p p z le_rfl hz)).1
  have hfloor : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p z).re := by
    linarith
  rw [terminalInwardBarrier_smallest_eq_subtractive_raw Q hp sign ub W K bias z]
  simpa only [BandDetermination.barrier, later_indices_empty hp, Finset.sum_empty,
    mul_zero, sub_zero, BandDetermination.scale, scalePowerBarrier] using
    norm_scalePowerBarrier_subtractive_sub_le hfloor hK hKupper hsmall

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_vertical_decay_modulus_from_floor
#print axioms Hilbert16.Separation.inwardBiasedCoupledBarrier_smallest_eq_exp_model
#print axioms Hilbert16.Separation.terminalInwardBarrier_smallest_eq_corrected
#print axioms Hilbert16.Separation.terminalInwardBarrier_smallest_eq_subtractive_raw
#print axioms Hilbert16.Separation.norm_terminalInwardBarrier_smallest_sub_raw_le
