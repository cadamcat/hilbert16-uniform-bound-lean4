import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildIdentity
import Hilbert16.Retest.PrefixSupport
/-!
# Removing finitely many paid terms from an actual transition

The remaining sum uses the original truncation with exactly the paid
terms removed. A term absent on one side contributes nothing there.
Source: 03-separation.tex:1080–1092,1288–1299,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The literal transition splits into its unpaid and paid terms without
inserting any raw value whose label is absent from the truncation. -/
theorem probe_child_transition_sum_partition (E : PacketEvaluation C T)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m) (a : ℝ)
    (terms paid : Finset ℝ) (z : ℂ) :
    probeChildTransitionSum E ν sign p a terms z =
      probeChildTransitionSum E ν sign p a (terms \ paid) z +
      probeChildTransitionSum E ν sign p a (terms ∩ paid) z := by
  classical
  unfold probeChildTransitionSum
  have hdiff : terms \ (terms ∩ paid) = terms \ paid := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  simpa only [hdiff] using
    (Finset.sum_sdiff (f := fun t => Complex.exp (((a - t : ℝ) : ℂ) *
      (T.geometry.determination sign p).scale p z) *
        (E.raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z)
      (Finset.inter_subset_left : terms ∩ paid ⊆ terms)).symm

/-- A common bound for the paid actual summands bounds their entire
contribution by the cardinality of the prescribed finite paid set. -/
theorem probe_child_paid_sum_bound (E : PacketEvaluation C T)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m) (a : ℝ)
    (terms paid : Finset ℝ) (z : ℂ) (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (bound : ∀ t ∈ terms, t ∈ paid →
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z‖ ≤ K * M) :
    ‖probeChildTransitionSum E ν sign p a (terms ∩ paid) z‖ ≤
      (paid.card : ℝ) * K * M := by
  classical
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ terms ∩ paid, K * M :=
      Finset.sum_le_sum (fun t ht => bound t (Finset.mem_inter.mp ht).1
        (Finset.mem_inter.mp ht).2)
    _ = ((terms ∩ paid).card : ℝ) * (K * M) := by simp
    _ ≤ (paid.card : ℝ) * (K * M) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK hM)
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : terms ∩ paid ⊆ paid)
    _ = _ := by ring

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
