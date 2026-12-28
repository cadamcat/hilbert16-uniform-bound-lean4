import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyComparisons
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
/-! # Comparison after absorbing the side weight in the reference gaps

The comparison factor is numerical. The side weight increases the ready
reference gaps, which can be required without raising an anchor clock.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators
open private norm_interpolation_le from Hilbert16.Separation.ProxyComparisons

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The interpolation preserves the exponential bound at each individual
reference scale. -/
theorem fullCoupledRate_norm_le_own_reference (Q : CoupledQuantitativeControl G)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r)
    (hz : z ∈ fullCoupledDomain (A.test i).geometry p)
    (herr : (A.test i).geometry.error.value z.re ≤ 1) :
    ‖fullCoupledRate G i r z‖ ≤ Real.exp ((A.test i).path.referenceLog r z.re + 1) := by
  obtain ⟨sign, hsign⟩ := hz
  let geo := (A.test i).geometry
  have band {j : Fin m} (hjr : j ≤ r) (room : z ∈ (geo.room sign j).domain) :
      ‖(geo.determination sign j).scale r z‖ ≤
        Real.exp ((A.test i).path.referenceLog r z.re + 1) := by
    rw [BandDetermination.scale, Complex.norm_exp]
    have hreal := (abs_le.mp (geo.angular_real sign j r z hjr room)).2
    exact Real.exp_le_exp.mpr (by linarith)
  rw [fullCoupledRate_eqOn Q i sign r hpr hsign]
  rcases (G.packet i sign).cover z hsign with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((G.packet i sign).closed_rate_local j hjp r z hpr hpiece hsign).eq_of_nhds]
    exact band (hjp.trans hpr) hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next geo hjnext hcollar).1
    have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [(G.packet i sign).rate_interpolation j hj r z hpr hcollar hsign, ← heq]
    exact norm_interpolation_le hθ (band (hj.le.trans hpr) hcollar.1)
      (band (hnextp.trans hpr) hnext)

private theorem norm_barrier_le_of_small_tail (p : Fin m) (scale : Fin m → ℂ) (L : ℂ)
    {W K M : ℝ} (hW : 0 ≤ W) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L.re)
    (own : ‖scale p‖ ≤ M)
    (tailSmall : ∀ r, p < r → ‖scale r‖ ≤ M / (1 + W * (m : ℝ))) :
    ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
      scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ 3 * M := by
  have hn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hx : 0 ≤ W * (m : ℝ) := mul_nonneg hW hn
  have hd : 0 < 1 + W * (m : ℝ) := by positivity
  have hsum : ‖∑ r ∈ Finset.univ.filter (p < ·), scale r‖ ≤
      (m : ℝ) * (M / (1 + W * (m : ℝ))) := by
    calc
      _ ≤ ∑ r ∈ Finset.univ.filter (p < ·), ‖scale r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), M / (1 + W * (m : ℝ)) :=
        Finset.sum_le_sum fun r hr => tailSmall r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ _r : Fin m, M / (1 + W * (m : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => div_nonneg hM hd.le)
      _ = _ := by simp
  have weighted : ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r‖ ≤ M := by
    rw [norm_mul, Complex.norm_of_nonneg hW]
    refine (mul_le_mul_of_nonneg_left hsum hW).trans ?_
    rw [← mul_assoc, ← mul_div_assoc]
    exact (div_le_iff₀ hd).mpr (by nlinarith only [hM])
  have quotient : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ M := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (one_le_norm_exp_real_mul_log hL hK)).trans own
  calc
    _ ≤ ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r‖ +
        ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ := norm_sub_le _ _
    _ ≤ (M + M) + M := add_le_add ((norm_sub_le _ _).trans (add_le_add own weighted)) quotient
    _ = _ := by ring

/-- After a logarithmic gap depending on the side weight is ready,
the outer barrier is bounded by an absolute multiple of the reference. -/
theorem fullCoupled_proxy_comparisons_of_weight_gap (Q : CoupledQuantitativeControl G)
    {i : ι} {W K : ℝ} {z : ℂ} (scale : Fin m → ℂ) (L : ℂ)
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (href : 3 ≤ (A.test i).path.referenceLog p z.re)
    (hW : 0 ≤ W) (hK : 0 ≤ K)
    (gap : ∀ r, p < r → Real.log (1 + W * (m : ℝ)) ≤
      (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog r z.re)
    (hscale : ∀ r, p ≤ r → ‖scale r - fullCoupledRate G i r z‖ ≤ 1)
    (hlog : ‖L - fullRawLog G i p z‖ ≤ 1) :
    1 ≤ L.re ∧
      (∀ r, p ≤ r → ‖scale r‖ ≤
        (Real.exp 1 + 1) * (A.test i).path.scale p z.re) ∧
      ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
        scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤
        (3 * (Real.exp 1 + 1)) * (A.test i).path.scale p z.re := by
  have hraw := fullRawLog_re_lower G le_rfl hz
  have hlogRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlog)).1
  simp only [Complex.sub_re] at hlogRe
  have positive : 1 ≤ L.re := by linarith
  obtain ⟨sign, hsign⟩ := hz
  have original := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
  have allOriginal : z ∈ fullCoupledDomain (A.test i).geometry p := ⟨sign, original⟩
  let geo := (A.test i).geometry
  have roomStart : (geo.room sign p).start < z.re := by
    rw [geo.common_start]
    exact geo.commonStart_lt_of_mem_coupledDomain original
  let P := (A.test i).path
  let M := (Real.exp 1 + 1) * P.scale p z.re
  have hM : 0 ≤ M := by dsimp [M, FreePath.scale]; positivity
  have ownScale (r : Fin m) (hpr : p ≤ r) : ‖scale r‖ ≤
      (Real.exp 1 + 1) * P.scale r z.re := by
    have scaleGe : 1 ≤ P.scale r z.re := by
      exact Real.one_le_exp (zero_le_one.trans (geo.reference_positive sign p r z.re roomStart).le)
    calc
      _ ≤ ‖scale r - fullCoupledRate G i r z‖ + ‖fullCoupledRate G i r z‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (scale r - fullCoupledRate G i r z) (fullCoupledRate G i r z)
      _ ≤ 1 + Real.exp (P.referenceLog r z.re + 1) :=
        add_le_add (hscale r hpr) (fullCoupledRate_norm_le_own_reference Q hpr allOriginal herr)
      _ ≤ _ := by
        rw [Real.exp_add]
        change 1 + P.scale r z.re * Real.exp 1 ≤ _
        nlinarith only [scaleGe]
  have denominator : 1 ≤ 1 + W * (m : ℝ) := le_add_of_nonneg_right (by positivity)
  have denominatorPos : 0 < 1 + W * (m : ℝ) := zero_lt_one.trans_le denominator
  have tailSmall (r : Fin m) (hpr : p < r) : ‖scale r‖ ≤ M / (1 + W * (m : ℝ)) := by
    have hreference : P.referenceLog r z.re ≤
        P.referenceLog p z.re - Real.log (1 + W * (m : ℝ)) := by
      linarith only [gap r hpr]
    have hscaleGap : P.scale r z.re ≤ P.scale p z.re / (1 + W * (m : ℝ)) := by
      unfold FreePath.scale
      calc
        _ ≤ Real.exp (P.referenceLog p z.re - Real.log (1 + W * (m : ℝ))) :=
          Real.exp_le_exp.mpr hreference
        _ = _ := by rw [Real.exp_sub, Real.exp_log denominatorPos]
    exact (ownScale r hpr.le).trans (by
      simpa only [M, mul_div_assoc] using mul_le_mul_of_nonneg_left hscaleGap
        (show 0 ≤ Real.exp 1 + 1 by positivity))
  refine ⟨positive, ?_, ?_⟩
  · intro r hr
    rcases lt_or_eq_of_le hr with hr | rfl
    · exact (tailSmall r hr).trans (div_le_self hM denominator)
    · exact ownScale p le_rfl
  · simpa only [M, mul_assoc] using
      norm_barrier_le_of_small_tail p scale L hW hK hM positive (ownScale p le_rfl) tailSmall

#print axioms fullCoupled_proxy_comparisons_of_weight_gap

end Hilbert16.CleanRoom
