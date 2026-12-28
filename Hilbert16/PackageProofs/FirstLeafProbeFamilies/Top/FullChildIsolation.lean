import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FinitePaidIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Full isolation after all earlier children are paid

The actual one-sided truncation contributes only members of the original
paired earlier-child set. Paying that finite set leaves no residual on
either side; no equality between the two truncations is needed.
Source: 03-separation.tex:1065–1102,1288–1299,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Each actual earlier truncation is contained in the paired finite
support, independently of its chosen cutoff and lateral sign. -/
theorem probe_child_earlier_truncation_subset (ν : Hilbert16.Retest.FlagExponent m)
    (p : Fin m) (a : ℝ) (sign : Bool)
    (U : PrefixTruncation C.tree sign p (prefixCoefficients (exponentCoordinates m ν) p)
      (probeChildTransition (exponentCoordinates m ν) sign p a).budget) :
    U.terms.filter (· < a) ⊆
      (earlierChildSet_finite C p (exponentCoordinates m ν) a).toFinset := by
  classical
  intro t ht
  obtain ⟨hterm, hlt⟩ := Finset.mem_filter.mp ht
  have hchild := ((U.exact_terms t).mp hterm).1
  apply (earlierChildSet_finite C p (exponentCoordinates m ν) a).mem_toFinset.mpr
  refine ⟨?_, hlt⟩
  cases sign
  · exact Or.inr hchild
  · exact Or.inl hchild

/-- Individual estimates for every original earlier child give full
isolation on the same controlled family with one common positive precision. -/
theorem probe_child_collar_full_isolation (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (ht : ∀ sign, probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (chosen : ∀ sign, (sign, PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a) ∈ R.labels)
    (windows : ∀ sign, probeTransitionLabels C
      (probeChildTransition (exponentCoordinates m ν) sign p a) ⊆ R.labels)
    (hzero : [] ∈ R.derivatives) (εlow : ℝ) (hεlow : 0 < εlow)
    (hlow : ∀ i, εlow ≤ (A.test i).geometry.epsilon p)
    (K₁ c₁ : ℝ → ℝ) (H₁ : ℝ → RateThreshold m)
    (hK₁ : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a, 0 < K₁ t)
    (hc₁ : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a, 0 < c₁ t)
    (hH₁ : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a,
      ∀ e ∈ (H₁ t).comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (bound : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a,
      ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).collar →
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
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost p z.re) := by
  classical
  let paid := (earlierChildSet_finite C p (exponentCoordinates m ν) a).toFinset
  obtain ⟨K, c, hK, hc, H, hH, hisolation⟩ :=
    probe_child_collar_paid_isolation_finite B ν p hp a ht chosen windows hzero
      εlow hεlow hlow paid K₁ c₁ H₁
      (fun t ht => hK₁ t ((earlierChildSet_finite C p (exponentCoordinates m ν) a).mem_toFinset.mp ht))
      (fun t ht => hc₁ t ((earlierChildSet_finite C p (exponentCoordinates m ν) a).mem_toFinset.mp ht))
      (fun t ht => hH₁ t ((earlierChildSet_finite C p (exponentCoordinates m ν) a).mem_toFinset.mp ht))
      (fun t ht => bound t ((earlierChildSet_finite C p (exponentCoordinates m ν) a).mem_toFinset.mp ht))
  refine ⟨K, c, hK, hc, H, hH, ?_⟩
  intro i sign z hz hanchor hr
  have hempty : ((B.transition (probeChildTransition (exponentCoordinates m ν) sign p a)
      (ht sign)).truncation.terms.filter (· < a)) \ paid = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr
      (probe_child_earlier_truncation_subset ν p a sign _)
  simpa only [hempty, probeChildTransitionSum, Finset.sum_empty, sub_zero] using
    hisolation i sign z hz hanchor hr

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
