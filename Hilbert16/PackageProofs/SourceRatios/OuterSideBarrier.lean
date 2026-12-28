import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.SourceRatios.FractionalRealPart
import Hilbert16.PackageProofs.SourceRatios.OuterLeadingCutoffs
import Hilbert16.PackageProofs.SourceRatios.ProxyLogarithms
import Hilbert16.PackageProofs.SourceRatios.ProxyPhaseStrip
/-!
# Proxy barrier comparison with the owning side expression

Source: 03-separation.tex:670–715.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}


/-- At a source point of band `j`, the positive proxy barrier is at most the
band's own outer side expression, up to the proxy and adjacent errors. -/
theorem proxy_barrier_le_own_side_expression (B : CoupledProxyFamily G) {i : ι} {sign : Bool}
    {j : Fin m} (hjp : j ≤ p) {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (herrB : B.error.value z.re ≤ 1) (hfp : 6 ≤ (A.test i).path.referenceLog p z.re)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ (l : Fin m), p ≤ l → ∀ (j' : Fin m) (hj' : j' < p),
      z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sign j').scale l z‖ ≤ Δ) :
    B.x i z ≤ ((((A.test i).geometry.determination sign j).scale p z).re -
        (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
          (((A.test i).geometry.determination sign j).scale l z).re) +
      (1 + |B.sideWeight| * (m : ℝ)) * (B.error.value z.re + Δ) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have hfull : z ∈ B.domain i := ⟨sign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sign hz
  set w := B.logarithm i p z with hwdef
  have hSp : B.scale i p z = Complex.exp w := (B.lifted_identity i p z le_rfl hfull).symm
  have hwre : 4 ≤ w.re := by
    have := proxy_logarithm_re_lower B le_rfl hfull
    linarith
  have hwnorm : 4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  set K := (B.narrowing i).geometry.sidePower with hK
  have hK2 := (B.narrowing i).geometry.sidePower_lower
  have hK4 := (B.narrowing i).geometry.sidePower_upper
  have hKw : K * Real.pi / 4 ≤ ‖w‖ := by nlinarith
  have him : |w.im| ≤ Real.pi := by
    have h := abs_proxy_logarithm_im_le B le_rfl hfull herr
    have : Real.pi / 2 + 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    linarith
  have hthird := re_exp_div_exp_mul_log_ge (by linarith) hKw (by linarith) him
  rw [← hSp] at hthird
  set t := Real.exp (-(K * Real.log ‖w‖)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := by
    rw [ht, Real.exp_le_one_iff]
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ ‖w‖)
    nlinarith
  set WB := (B.narrowing i).geometry.sideWeight with hWBdef
  have hWB0 : 0 ≤ WB := (B.narrowing i).geometry.sideWeight_positive.le
  have hWBb : WB ≤ |B.sideWeight| := (B.side_weight_bound i).trans (le_abs_self _)
  have hWW : (A.test i).geometry.sideWeight ≤ WB := (B.narrowing i).weight
  set S := Finset.univ.filter (p < ·) with hSdef
  have hxeq : B.x i z = (B.scale i p z).re - WB * ∑ l ∈ S, (B.scale i l z).re -
      (B.scale i p z / Complex.exp ((K : ℂ) * Complex.log w)).re := by
    change (B.scale i p z - (WB : ℂ) * ∑ l ∈ S, B.scale i l z -
      B.scale i p z / Complex.exp ((K : ℂ) * Complex.log w)).re = _
    rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  -- each proxy scale against the own band
  have hstop' : (p : Fin m) ≤ p := le_rfl
  have hnear (l : Fin m) (hpl : p ≤ l) :
      |(B.scale i l z).re - (((A.test i).geometry.determination sign j).scale l z).re| ≤
        B.error.value z.re + Δ := by
    have h1 := B.scale_approximation i l z hpl hfull
    rw [B.rate_on i sign l hpl hz] at h1
    have h2 := packet_rate_near_own_band (G := G) hjp hpl hzo hband hstop hΔ0 (hΔ l hpl)
    have h3 : ‖B.scale i l z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
        B.error.value z.re + Δ := by
      calc ‖B.scale i l z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
          ‖B.scale i l z - (G.packet i sign).rate l z‖ +
            ‖(G.packet i sign).rate l z - ((A.test i).geometry.determination sign j).scale l z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add h1 h2
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h3
  have hZp := Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band (A.test i).geometry (sign := sign) hjp hband
  have hlead : (B.scale i p z).re - t * (B.scale i p z).re ≤
      (((A.test i).geometry.determination sign j).scale p z).re + (B.error.value z.re + Δ) := by
    have h := abs_le.mp (hnear p le_rfl)
    rcases le_or_gt 0 (B.scale i p z).re with h0 | h0
    · have := mul_nonneg ht0.le h0
      linarith
    · have : (B.scale i p z).re * (1 - t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0.le (by linarith)
      have := B.error.nonnegative z.re
      linarith
  have hsumle : ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re -
      (S.card : ℝ) * (B.error.value z.re + Δ) ≤ ∑ l ∈ S, (B.scale i l z).re := by
    have : ∑ l ∈ S, ((((A.test i).geometry.determination sign j).scale l z).re -
        (B.error.value z.re + Δ)) ≤ ∑ l ∈ S, (B.scale i l z).re :=
      Finset.sum_le_sum fun l hl => by
        have := abs_le.mp (hnear l (Finset.mem_filter.mp hl).2.le)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hcard : (S.card : ℝ) ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hZsum0 : 0 ≤ ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re :=
    Finset.sum_nonneg fun l hl =>
      (Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band (A.test i).geometry (hjp.trans (Finset.mem_filter.mp hl).2.le) hband).le
  have herrΔ : 0 ≤ B.error.value z.re + Δ := add_nonneg (B.error.nonnegative _) hΔ0
  have h1 : -(WB * ∑ l ∈ S, (B.scale i l z).re) ≤
      -(WB * ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re) +
        WB * ((S.card : ℝ) * (B.error.value z.re + Δ)) := by
    have := mul_le_mul_of_nonneg_left hsumle hWB0
    linarith
  have h2 : -(WB * ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re) ≤
      -((A.test i).geometry.sideWeight *
        ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re) := by
    have := mul_le_mul_of_nonneg_right hWW hZsum0
    linarith
  have h3 : WB * ((S.card : ℝ) * (B.error.value z.re + Δ)) ≤
      |B.sideWeight| * ((m : ℝ) * (B.error.value z.re + Δ)) :=
    mul_le_mul hWBb (mul_le_mul_of_nonneg_right hcard herrΔ)
      (mul_nonneg (Nat.cast_nonneg _) herrΔ) (abs_nonneg _)
  rw [hxeq]
  linarith


end Hilbert16.PackageProofs.SourceRatios
