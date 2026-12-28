import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PositiveTargetValue
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.TargetBox
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Positive operands near their limiting values on all free tails -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Target

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {Q : RealPacketField T F n b}

/-- One fixed ordinary radius works for every free target
sequence of the initial chart. The target need only enter the
restricted chart on its own tail.
Source: `04-calculus.tex:197–209,561–586,623–652`. -/
theorem close_to_constant (cut : PacketRestriction C Q.core) (law : ComplexDatumLaw Q.core)
    (positive : Q.Positive) (sign : Bool) {ε : ℝ} (pos : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {S : PacketRequest m n k b} (A : PacketTargets C S),
      ∀ᶠ j in atTop, ∀ t ∈ ball b r,
        let x := Fin.append t (packetFreeInput (A.point j))
        x ∈ Q.core.realDomain ∧
        dist (Q.value x : ℂ) ((Q.core.coefficient sign 0).value (fun i => (b i : ℂ))) < ε := by
  obtain ⟨L⟩ := limit_of_positive Q law positive
  obtain ⟨R,_,test⟩ := realPositiveTarget_value Q positive L.value L.analytic_at
    (L.zero_coefficient true) (realZeroSeparation law.choose)
    (realLeadingSeparation law.choose) (PacketRequest.nonempty m n k b).some
  have pay (A : PacketTargets Q.core R) :
      ∀ᶠ j in atTop, dist (Q.value (A.point j)) (L.value (Q.ordinaryInput (A.point j))) < ε/2 := by
    have result := (test A).norm
    rw [norm_zero] at result
    simpa only [dist_eq_norm] using result.eventually (gt_mem_nhds (half_pos pos))
  obtain ⟨r,hr,bounds⟩ := restricted_box cut
    (fun x => dist (Q.value x) (L.value (Q.ordinaryInput x)) < ε/2) pay
  obtain ⟨u,hu,near⟩ := Metric.mem_nhds_iff.mp
    (L.analytic_at.continuousAt.eventually (ball_mem_nhds _ (half_pos pos)))
  refine ⟨min r u,lt_min hr hu,?_⟩
  intro S A
  filter_upwards [bounds A] with j hj t ht
  obtain ⟨inside,close⟩ := hj t (ball_subset_ball (min_le_left _ _) ht)
  let x := Fin.append t (packetFreeInput (A.point j))
  have eq : Q.ordinaryInput x = t := funext fun _ => Fin.append_left _ _ _
  have small : dist (L.value t) (L.value b) < ε/2 :=
    mem_ball.mp (near (ball_subset_ball (min_le_right _ _) ht))
  refine ⟨inside,?_⟩
  rw [zero_representative,L.zero_coefficient]
  change dist (Q.value x : ℂ) (L.value b : ℂ) < ε
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
  change dist (Q.value x) (L.value (Q.ordinaryInput x)) < ε/2 at close
  rw [eq] at close
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add close small).trans_eq (add_halves ε))

#print axioms close_to_constant

end Hilbert16.CleanRoom.Target
