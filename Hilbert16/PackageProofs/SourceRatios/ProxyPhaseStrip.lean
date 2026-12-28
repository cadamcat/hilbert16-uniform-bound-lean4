import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.SourceRatios.BandPhaseStrip
import Hilbert16.PackageProofs.SourceRatios.NamedPieces
import Hilbert16.PackageProofs.SourceRatios.ProxyLogarithms
/-!
# Principal angular strip across every proxy collar

Source: 03-separation.tex:379–433,640–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- The actual collar lies inward of both original sides and in the next
original band. -/
theorem collar_inward_next {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain ∧
      signedHeight sign z < (geometry.room sign j).side z.re ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).side z.re := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hside := (geometry.room sign j).side_positive z.re hz.1.1
  have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
  have hown : signedHeight sign z < (geometry.room sign j).side z.re := by linarith
  have hfringe : z ∈ (geometry.room sign j).fringe := ⟨hz.1, by linarith, hown.le⟩
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  exact ⟨geometry.fringe_overlap sign j hj hfringe, hown,
    hown.trans (side_height_strictMono geometry sign hstart (by change j.val < j.val + 1; omega))⟩


private theorem abs_interpolation_sub_le {θ a b c M : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : |a - c| ≤ M) (hb : |b - c| ≤ M) :
    |(1 - θ) * a + θ * b - c| ≤ M := by
  obtain ⟨haLower, haUpper⟩ := abs_le.mp ha
  obtain ⟨hbLower, hbUpper⟩ := abs_le.mp hb
  have haL := mul_le_mul_of_nonneg_left haLower (sub_nonneg.mpr hθ.2)
  have haU := mul_le_mul_of_nonneg_left haUpper (sub_nonneg.mpr hθ.2)
  have hbL := mul_le_mul_of_nonneg_left hbLower hθ.1
  have hbU := mul_le_mul_of_nonneg_left hbUpper hθ.1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem rawLog_im_bounds_on_named (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {r : Fin m} {z : ℂ} (hpr : p ≤ r)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hnamed : (∃ j : Fin m, j ≤ p ∧ z ∈ coupledInterior (A.test i).geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ ((A.test i).geometry.room sign j).collar) :
    |(B.rawLog i r z).im| ≤ Real.pi / 2 ∧
      |(B.rawLog i r z).im - z.im * (A.test i).path.rate r z.re| ≤
        (A.test i).geometry.error.value z.re * |z.im| * (A.test i).path.rate r z.re := by
  have hband (j : Fin m) (hjp : j ≤ p)
      (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      |(((A.test i).geometry.determination sign j).logarithm r z).im| ≤ Real.pi / 2 ∧
        |(((A.test i).geometry.determination sign j).logarithm r z).im -
          z.im * (A.test i).path.rate r z.re| ≤
            (A.test i).geometry.error.value z.re * |z.im| * (A.test i).path.rate r z.re :=
    ⟨(abs_logarithm_im_lt_pi_div_two_on_band (A.test i).geometry
      (hjp.trans hpr) hmem herror).le,
      (A.test i).geometry.angular_imaginary sign j r z (hjp.trans hpr) hmem⟩
  rcases hnamed with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [B.raw_log_piece i sign j r z hjp hpiece hz]
    exact hband j hjp hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    obtain ⟨ha, haAngular⟩ := hband j hj.le hcollar.1
    obtain ⟨hb, hbAngular⟩ := hband ⟨j.val + 1, hjnext⟩ hnextp hnext
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [B.raw_log_join i sign j hj r z hcollar hz, ← heq]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_self, zero_mul, mul_zero, zero_add, add_zero]
    constructor
    · simpa only [sub_zero] using (abs_interpolation_sub_le (c := 0) hθ
        (by simpa only [sub_zero] using ha) (by simpa only [sub_zero] using hb))
    · exact abs_interpolation_sub_le hθ haAngular hbAngular

/-- Continuous inequalities on all named pieces extend across collar endpoints. -/
theorem le_of_named_proxy_pieces (B : CoupledProxyFamily G)
    {i : ι} {f : ℂ → ℝ} {z : ℂ} {c : ℝ}
    (hf : ContinuousOn f (B.domain i)) (hz : z ∈ B.domain i)
    (hbound : ∀ (w : ℂ) (sign : Bool),
      w ∈ coupledDomain (B.narrowing i).geometry sign p → w.re = z.re →
      ((∃ j : Fin m, j ≤ p ∧ w ∈ coupledInterior (A.test i).geometry sign j p) ∨
        ∃ j : Fin m, j < p ∧ w ∈ ((A.test i).geometry.room sign j).collar) → c ≤ f w) :
    c ≤ f z := by
  apply le_of_vertical_compl_finite (B.domain_open i) hf hz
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
  exact hbound w sign hsign hreal (coupledDomain_cover_away_endpoints (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hsign) hne)

/-- Actual compatible proxy logarithms have the enlarged principal
angular strip on the full domain, including every collar endpoint. -/
theorem abs_proxy_logarithm_im_le (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r) (hz : z ∈ B.domain i)
    (herror : (A.test i).geometry.error.value z.re ≤ 1) :
    |(B.logarithm i r z).im| ≤ Real.pi / 2 + B.error.value z.re := by
  have hcont : ContinuousOn (fun w => -|(B.logarithm i r w).im|) (B.domain i) :=
    (Complex.continuous_im.comp_continuousOn
      ((B.logarithm_holomorphic i r (Or.inl hpr)).continuousOn.mono subset_closure)).abs.neg
  have hbound : -(Real.pi / 2 + B.error.value z.re) ≤ -|(B.logarithm i r z).im| := by
    apply le_of_named_proxy_pieces B hcont hz
    intro w sign hw hreal hnamed
    have hdom : w ∈ B.domain i := ⟨sign, hw⟩
    have hgeom : (A.test i).geometry.error.value w.re ≤ 1 := by rwa [hreal]
    have hraw := (rawLog_im_bounds_on_named B hpr hw hgeom hnamed).1
    have herr := (Complex.abs_im_le_norm _).trans
      (B.logarithm_approximation i r w (Or.inl hpr) hdom)
    simp only [Complex.sub_im] at herr
    have htriangle : |(B.logarithm i r w).im| ≤ B.error.value w.re + Real.pi / 2 := by
      calc
        _ = |((B.logarithm i r w).im - (B.rawLog i r w).im) + (B.rawLog i r w).im| := by
          congr 1
          ring
        _ ≤ |(B.logarithm i r w).im - (B.rawLog i r w).im| + |(B.rawLog i r w).im| :=
          abs_add_le _ _
        _ ≤ _ := add_le_add herr hraw
    rw [hreal] at htriangle
    linarith
  linarith

end Hilbert16.PackageProofs.SourceRatios
