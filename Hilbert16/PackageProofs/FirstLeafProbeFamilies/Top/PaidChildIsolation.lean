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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierTermRemoval
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PartialIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Isolation with only the unpaid earlier contribution retained

One common threshold combines the original remainder and later-term
estimate with the supplied paid earlier terms. The residual finite sum
keeps every other term of the actual truncation.
Source: 03-separation.tex:1065–1102,1288–1299,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Paid terms can be removed from the earlier sum while preserving one
positive precision over both collars and the entire controlled family. -/
theorem probe_child_collar_paid_isolation (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (ht : ∀ sign, probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (chosen : ∀ sign, (sign, PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a) ∈ R.labels)
    (windows : ∀ sign, probeTransitionLabels C (probeChildTransition (exponentCoordinates m ν) sign p a) ⊆ R.labels)
    (hzero : [] ∈ R.derivatives) (εlow : ℝ) (hεlow : 0 < εlow)
    (hlow : ∀ i, εlow ≤ (A.test i).geometry.epsilon p)
    (paid : Finset ℝ) (K₁ c₁ : ℝ) (hK₁ : 0 < K₁) (hc₁ : 0 < c₁)
    (H₁ : RateThreshold m)
    (hH₁ : ∀ e ∈ H₁.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (bound : ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).collar →
      (A.test i).InWindow H₁ z.re → ∀ t,
      t ∈ (B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation.terms.filter (· < a) →
      t ∈ paid →
      ‖Complex.exp (((a - t : ℝ) : ℂ) *
          ((A.test i).geometry.determination sign p).scale p z) *
        ((E i).raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z‖ ≤
        K₁ * Real.exp (-c₁ * (A.test i).path.joinCost p z.re)) :
    ∃ (K c : ℝ), 0 < K ∧ 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).collar →
        (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        ‖Complex.exp ((a : ℂ) * ((A.test i).geometry.determination sign p).scale p z) *
            ((E i).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
          ((E i).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z -
          probeChildTransitionSum (E i) ν sign p a
            (((B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation.terms.filter
              (· < a)) \ paid) z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost p z.re) := by
  classical
  obtain ⟨K₀, c₀, hK₀, hc₀, H₀, hH₀, hpartial⟩ :=
    probe_child_collar_partial_isolation B ν p hp a ht chosen windows hzero εlow hεlow hlow
  let c := min c₀ c₁
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  refine ⟨K₀ + (paid.card : ℝ) * K₁, c,
    add_pos_of_pos_of_nonneg hK₀ (mul_nonneg (Nat.cast_nonneg _) hK₁.le),
    lt_min hc₀ hc₁, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact hH₁ e he
  · intro i sign z hz hanchor hready
    let terms := (B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation.terms.filter (· < a)
    let J := (A.test i).path.joinCost p z.re
    let M := Real.exp (-c * J)
    have hJ : 0 < J := div_pos (Real.exp_pos _)
      ((A.test i).geometry.rates_positive sign p z.re hz.1.1)
    have hprec : ∀ d, c ≤ d → Real.exp (-d * J) ≤ M := by
      intro d hd
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h₀ := (hpartial i sign z hz hanchor
      (fun e he => hready e (List.mem_append_left _ he))).trans
      (mul_le_mul_of_nonneg_left (hprec c₀ (min_le_left _ _)) hK₀.le)
    have h₁ : ‖probeChildTransitionSum (E i) ν sign p a (terms ∩ paid) z‖ ≤
        (paid.card : ℝ) * K₁ * M := by
      apply probe_child_paid_sum_bound (E i) ν sign p a terms paid z K₁ M hK₁.le (Real.exp_pos _).le
      intro t ht' hpaid
      exact (bound i sign z hz
        ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, fun e he => hready e (List.mem_append_right _ he)⟩ t ht' hpaid).trans
        (mul_le_mul_of_nonneg_left (hprec c₁ (min_le_right _ _)) hK₁.le)
    have hid := probe_child_transition_sum_partition (E i) ν sign p a terms paid z
    have heq : ∀ x y r s : ℂ, x - y - (r + s) + s = x - y - r := by intros; ring
    rw [← heq _ _ _ (probeChildTransitionSum (E i) ν sign p a (terms ∩ paid) z), ← hid]
    exact (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by
      change K₀ * M + (paid.card : ℝ) * K₁ * M = (K₀ + (paid.card : ℝ) * K₁) * M
      ring))

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
