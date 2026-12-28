import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteDecayData
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PaidChildIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Paid earlier terms with individual decay data

Each earlier child may have its own positive precision, constant and far
threshold. A finite combination on the same controlled family preserves
one positive precision and removes precisely those actual summands.
Source: 03-separation.tex:1080–1092,1288–1299,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Individual child estimates combine before all members, signs and
collar points, with the actual unpaid truncation retained exactly. -/
theorem probe_child_collar_paid_isolation_finite (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (ht : ∀ sign, probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (chosen : ∀ sign, (sign, PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a) ∈ R.labels)
    (windows : ∀ sign, probeTransitionLabels C
      (probeChildTransition (exponentCoordinates m ν) sign p a) ⊆ R.labels)
    (hzero : [] ∈ R.derivatives) (εlow : ℝ) (hεlow : 0 < εlow)
    (hlow : ∀ i, εlow ≤ (A.test i).geometry.epsilon p)
    (paid : Finset ℝ) (K₁ c₁ : ℝ → ℝ) (H₁ : ℝ → RateThreshold m)
    (hK₁ : ∀ t ∈ paid, 0 < K₁ t) (hc₁ : ∀ t ∈ paid, 0 < c₁ t)
    (hH₁ : ∀ t ∈ paid, ∀ e ∈ (H₁ t).comparisons,
      ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (bound : ∀ t ∈ paid, ∀ i sign z,
      z ∈ ((A.test i).geometry.room sign p).collar →
      (A.test i).InWindow (H₁ t) z.re →
      t ∈ (B.transition (probeChildTransition (exponentCoordinates m ν) sign p a)
        (ht sign)).truncation.terms.filter (· < a) →
      ‖Complex.exp (((a - t : ℝ) : ℂ) *
          ((A.test i).geometry.determination sign p).scale p z) *
        ((E i).raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z‖ ≤
        K₁ t * Real.exp (-c₁ t * (A.test i).path.joinCost p z.re)) :
    ∃ (K c : ℝ), 0 < K ∧ 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).collar →
        (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        ‖Complex.exp ((a : ℂ) * ((A.test i).geometry.determination sign p).scale p z) *
            ((E i).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
          ((E i).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z -
          probeChildTransitionSum (E i) ν sign p a
            (((B.transition (probeChildTransition (exponentCoordinates m ν) sign p a)
              (ht sign)).truncation.terms.filter (· < a)) \ paid) z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost p z.re) := by
  obtain ⟨K₀, c₀, H₀, hK₀, hc₀, hH₀, hdata⟩ :=
    probe_finite_decay_data paid K₁ c₁ H₁ A.threshold hK₁ hc₁ hH₁
  apply probe_child_collar_paid_isolation B ν p hp a ht chosen windows hzero
    εlow hεlow hlow paid K₀ c₀ hK₀ hc₀ H₀ hH₀
  intro i sign z hz hr t ht' hpaid
  have h := hdata t hpaid
  have hJ : 0 ≤ (A.test i).path.joinCost p z.re :=
    (div_pos (Real.exp_pos _) ((A.test i).geometry.rates_positive sign p z.re hz.1.1)).le
  exact (bound t hpaid i sign z hz ⟨hr.1, fun e he => hr.2 e (h.2.2 he)⟩ ht').trans
    (mul_le_mul h.1 (Real.exp_le_exp.mpr (by nlinarith [h.2.1]))
      (Real.exp_pos _).le hK₀.le)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
