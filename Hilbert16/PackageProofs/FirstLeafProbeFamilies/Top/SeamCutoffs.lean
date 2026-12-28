import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamWidths
/-!
# Common actual cutoff choices on every original collar

A smooth minorant width places the transition in the upper half of the
collar. The exact pins hold throughout that collar, and the cutoff is
smooth at every point there. All widths share one derivative exponent.
Source: 03-separation.tex:270–294,379–411,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

/-- The actual controlled family supplies smooth cutoff rules on all its
original collars, with exact pins and one common smooth-width exponent. -/
theorem probe_family_seam_cutoffs {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ) (U : UniformFamilyControls A) :
    ∃ (d : ℝ) (w : ℕ → Fin m → ℝ → ℝ)
      (rule : ∀ q sign j, SeamCutoff ((A.test q).geometry.room sign j).collar),
      0 < d ∧ (∀ q j, ContDiff ℝ (⊤ : ℕ∞) (w q j)) ∧
      (∀ q sign j u, ((A.test q).geometry.room sign j).start < u →
        0 < w q j u ∧ w q j u ≤ ((A.test q).geometry.room sign j).collarWidth u ∧
        |deriv (w q j) u| ≤ Real.exp (d * (A.test q).path.referenceLog j u) ∧
        1 / w q j u ≤ Real.exp (d * (A.test q).path.referenceLog j u)) ∧
      (∀ q sign j, (rule q sign j).value = probeSeamValue sign
        (fun u => ((A.test q).geometry.room sign j).good u + w q j u / 4)
        (fun u => w q j u / 2)) ∧
      (∀ q sign j z, z ∈ ((A.test q).geometry.room sign j).collar →
        ContDiffAt ℝ (⊤ : ℕ∞) (rule q sign j).value z) ∧
      (∀ q sign j z, z ∈ ((A.test q).geometry.room sign j).collar →
        signedHeight sign z ≤ ((A.test q).geometry.room sign j).good z.re →
        (rule q sign j).value z = 0) ∧
      ∀ q sign j z, z ∈ ((A.test q).geometry.room sign j).collar →
        ((A.test q).geometry.room sign j).good z.re +
          ((A.test q).geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z →
        (rule q sign j).value z = 1 := by
  obtain ⟨d, w, hd, hw, hwidth⟩ := probe_family_smooth_seam_widths A U
  have hsmooth (q : ℕ) (sign : Bool) (j : Fin m) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (probeSeamValue sign
          (fun u => ((A.test q).geometry.room sign j).good u + w q j u / 4)
          (fun u => w q j u / 2))
        {z : ℂ | ((A.test q).geometry.room sign j).start < z.re} :=
    probeSeamValue_contDiffOn
      (((A.test q).geometry.room sign j).smooth_good.add ((hw q j).div_const 4).contDiffOn)
      ((hw q j).div_const 2).contDiffOn
      (fun u hu => half_pos (hwidth q sign j u hu).1)
  let rule : ∀ q sign j, SeamCutoff ((A.test q).geometry.room sign j).collar :=
    fun q sign j => {
      value := probeSeamValue sign
        (fun u => ((A.test q).geometry.room sign j).good u + w q j u / 4)
        (fun u => w q j u / 2)
      smooth := (hsmooth q sign j).mono (fun _ hz => hz.1.1)
      real_range := fun z _ => probeSeamValue_range _ _ _ z
    }
  refine ⟨d, w, rule, hd, hw, hwidth, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro q sign j z hz
    exact (hsmooth q sign j).contDiffAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1.1)
  · intro q sign j z hz hle
    change probeSeamValue sign
      (fun u => ((A.test q).geometry.room sign j).good u + w q j u / 4)
      (fun u => w q j u / 2) z = 0
    apply probeSeamValue_zero (w := fun u => w q j u / 2)
      (half_pos (hwidth q sign j z.re hz.1.1).1)
    linarith
  · intro q sign j z hz hle
    change probeSeamValue sign
      (fun u => ((A.test q).geometry.room sign j).good u + w q j u / 4)
      (fun u => w q j u / 2) z = 1
    apply probeSeamValue_one (w := fun u => w q j u / 2)
      (half_pos (hwidth q sign j z.re hz.1.1).1)
    linarith [(hwidth q sign j z.re hz.1.1).2.1]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
