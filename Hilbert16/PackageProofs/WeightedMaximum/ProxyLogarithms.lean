import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces
/-!
# Real comparison for the actual proxy logarithms

The original piece and join formulas retain the reference logarithm up
to the geometry error. The proxy approximation adds its stated absolute
error, and vertical continuity covers every collar endpoint.
Source: 03-separation.tex:379–433,855–883.
-/

noncomputable section

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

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

/-- Vertical continuity retains the real comparison at every original
coupled point, including the collar endpoints. -/
theorem proxy_logarithm_re_lower (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r) (hz : z ∈ B.domain i) :
    (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re - B.error.value z.re ≤
      (B.logarithm i r z).re := by
  have hcont : ContinuousOn (fun w => (B.logarithm i r w).re) (B.domain i) :=
    Complex.continuous_re.comp_continuousOn
      ((B.logarithm_holomorphic i r (Or.inl hpr)).continuousOn.mono subset_closure)
  apply le_of_named_proxy_pieces B hcont hz
  intro w sign hw hreal hnamed
  have h := proxy_logarithm_re_lower_on_named B hpr hw hnamed
  rwa [hreal] at h

end Hilbert16.PackageProofs.WeightedMaximum
