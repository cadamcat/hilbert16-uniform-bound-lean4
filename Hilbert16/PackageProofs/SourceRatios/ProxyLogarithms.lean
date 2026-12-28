import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.NamedPieces
/-!
# Lower real-part bounds for the coupled logarithms

The comparison extends through every collar endpoint by vertical continuity.
The side expression's logarithmic divisor retains its quadratic lower bound.
Source: 03-separation.tex:321–433,556–574.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

/-- The physical imaginary heights of the two edges of every collar at
one fixed real coordinate, on both lateral determinations. -/
def collarEndpointHeights {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (u : ℝ) : Set ℝ :=
  Set.range (fun t : Bool × Fin m × Bool => lateralSign t.1 *
    ((geometry.room t.1 t.2.1).good u +
      if t.2.2 then (geometry.room t.1 t.2.1).collarWidth u
      else -(geometry.room t.1 t.2.1).collarWidth u))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- On each named piece the corrected lifted logarithm retains its reference
real part, up to the two stated absolute errors. -/
theorem proxy_logarithm_re_lower_on_named (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {r : Fin m} {z : ℂ} (hpr : p ≤ r)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hnamed : (∃ j : Fin m, j ≤ p ∧ z ∈ coupledInterior (A.test i).geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ ((A.test i).geometry.room sign j).collar) :
    (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re - B.error.value z.re ≤
      (B.logarithm i r z).re := by
  have hdom : z ∈ B.domain i := ⟨sign, hz⟩
  have happrox := B.logarithm_approximation i r z (Or.inl hpr) hdom
  have herr : |(B.logarithm i r z).re - (B.rawLog i r z).re| ≤ B.error.value z.re := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm _).trans happrox
  have hband (j : Fin m) (hjp : j ≤ p)
      (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re ≤
        (((A.test i).geometry.determination sign j).logarithm r z).re := by
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign j r z (hjp.trans hpr) hmem)).1
    linarith
  have hraw : (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re ≤
      (B.rawLog i r z).re := by
    rcases hnamed with ⟨j, hjp, hpiece⟩ | ⟨j, hjp, hcollar⟩
    · rw [B.raw_log_piece i sign j r z hjp hpiece hz]
      exact hband j hjp hpiece.1
    · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hjp; omega
      let next : Fin m := ⟨j.val + 1, hjnext⟩
      have hnext : 0 < next.val := by dsimp only [next]; omega
      have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
        apply Fin.ext
        dsimp only [next]
        omega
      have hnextBand : z ∈ ((A.test i).geometry.room sign next).domain := by
        apply (A.test i).geometry.entering_overlap sign next hnext
        simpa only [hprev] using hcollar
      have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjp
      have ha := hband j hjp.le hcollar.1
      have hb := hband next hnextp hnextBand
      obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hjp).real_range z hcollar
      rw [B.raw_log_join i sign j hjp r z hcollar hz, ← heq]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero]
      have hfirst := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2)
      have hsecond := mul_le_mul_of_nonneg_left hb hθ.1
      nlinarith
  linarith [(abs_le.mp herr).1]

/-- Vertical continuity extends the logarithm's real-part comparison to
all coupled points, including the omitted strict collar endpoints. -/
theorem proxy_logarithm_re_lower (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r) (hz : z ∈ B.domain i) :
    (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re - B.error.value z.re ≤
      (B.logarithm i r z).re := by
  have hcont : ContinuousOn (fun w => (B.logarithm i r w).re) (B.domain i) :=
    Complex.continuous_re.comp_continuousOn
      ((B.logarithm_holomorphic i r (Or.inl hpr)).continuousOn.mono subset_closure)
  apply le_of_vertical_compl_finite (B.domain_open i) hcont hz
    (collarEndpointHeights (A.test i).geometry z.re) (Set.finite_range _)
  intro w hw hreal hnot
  obtain ⟨sign, hsign⟩ := hw
  have hne (j : Fin m) (_hjp : j < p) :
      signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re -
          ((A.test i).geometry.room sign j).collarWidth w.re ∧
      signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re +
          ((A.test i).geometry.room sign j).collarWidth w.re := by
    constructor
    · intro heq
      apply hnot
      refine ⟨(sign, j, false), ?_⟩
      rw [← hreal]
      cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
    · intro heq
      apply hnot
      refine ⟨(sign, j, true), ?_⟩
      rw [← hreal]
      cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
  have hnamed := coupledDomain_cover_away_endpoints (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hsign) hne
  have h := proxy_logarithm_re_lower_on_named B hpr hsign hnamed
  rwa [hreal] at h

/-- The fractional-power denominator of the side expression has at least
quadratic size. -/
theorem norm_div_exp_mul_log_le {s w : ℂ} {K : ℝ} (hK : 2 ≤ K) (hw : 1 ≤ ‖w‖) :
    ‖s / Complex.exp ((K : ℂ) * Complex.log w)‖ ≤ ‖s‖ / ‖w‖ ^ 2 := by
  rw [norm_div, Complex.norm_exp]
  have hre : ((K : ℂ) * Complex.log w).re = K * Real.log ‖w‖ := by
    rw [Complex.re_ofReal_mul, Complex.log_re]
  rw [hre]
  have hlog : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hw
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le one_pos hw
  have hsq : ‖w‖ ^ 2 ≤ Real.exp (K * Real.log ‖w‖) := by
    have heq : ‖w‖ ^ 2 = Real.exp (2 * Real.log ‖w‖) := by
      rw [show (2 : ℝ) * Real.log ‖w‖ = Real.log (‖w‖ ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [heq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hlog)
  exact div_le_div_of_nonneg_left (norm_nonneg s) (pow_pos hpos 2) hsq

end Hilbert16.PackageProofs.SourceRatios
