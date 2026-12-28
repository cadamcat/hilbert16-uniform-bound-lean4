import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledSideCharge
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideLog
import Hilbert16.CleanRoom.Calculus.ScheduledSidePower
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.Separation.GoodPhase
/-! # The bound for the analytic divisor at the two side edges

The error in the original equation and the unit correction of the
owning scale cost one unit each. The later scales are positive and
each correction absorbs at most a factor of two.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–481,799–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a x : ℝ} {S : Fin m → ℂ → ℂ} {s : Bool} {z : ℂ}

theorem SideScales.pay (sc : SideScales T p a S) (past : T.geometry.commonStart < a)
    (hz : z ∈ closure (sideCut T p a))
    (edge : signedHeight s z = (T.geometry.room s p).side z.re)
    (small : T.geometry.error.value z.re ≤ 1) (depth : 4 ≤ T.path.referenceLog p z.re)
    (large : ∀ r, p ≤ r → 5 ≤ (S r z).re) :
    (S p z).re ≤ (sideCharge p T.geometry.sideWeight S z).re := by
  let G := T.geometry
  let D := G.determination s p
  let I := Finset.univ.filter (p < ·)
  obtain ⟨after, _⟩ := sideCut_closed hz
  have started := past.trans_le after
  obtain ⟨sign, high⟩ := wedgeSign_on_side (T := T) started edge
  have hit := (sideAboveGood (T := T) started high.le edge.le).1
  have close (r) (le : p ≤ r) : ‖S r z - D.scale r z‖ ≤ 1 := by
    have h := sc.near r le z hz p le_rfl (by rw [sign]; exact hit) (fun h => (lt_irrefl _ h).elim)
    rw [sign] at h
    exact h
  have sub (r) (le : p ≤ r) : |(S r z).re - (D.scale r z).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (close r le)
  have pay : G.sideWeight * (∑ r ∈ I, (D.scale r z).re) ≤
      2 * G.sideWeight * (∑ r ∈ I, (S r z).re) := by
    rw [mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ G.sideWeight_positive.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have le := (Finset.mem_filter.mp hr).2.le
    linarith [(abs_le.mp (sub r le)).1, large r le]
  have deep : 3 ≤ (D.logarithm p z).re := by
    have low := (abs_le.mp ((G.angular_real s p p z le_rfl hit).trans small)).1
    change 3 ≤ ((G.determination s p).logarithm p z).re
    linarith
  have amount : 4 ≤ (D.scale p z).re := by linarith [large p le_rfl, (abs_le.mp (sub p le_rfl)).2]
  have cost := sidePowerBound G.sidePower_lower deep amount (close p le_rfl)
  have zero := G.side_equation s p z.re hit.1
  rw [← edge, atHeight_signedHeight] at zero
  have approx := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    ((G.side_approximation s p z hit).trans small))).1
  rw [Complex.sub_re, zero] at approx
  change -1 ≤ 0 - (D.barrier p G.sideWeight G.sidePower z).re at approx
  rw [BandDetermination.barrier, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.re_sum] at approx
  rw [sideCharge_re]
  change (S p z).re ≤ 2 + 2 * G.sideWeight * (∑ r ∈ I, (S r z).re) + _
  change -1 ≤ 0 - ((D.scale p z).re - G.sideWeight * (∑ r ∈ I, (D.scale r z).re) -
    (D.scale p z / Complex.exp ((G.sidePower : ℂ) * Complex.log (D.logarithm p z))).re) at approx
  unfold BandDetermination.scale at *
  linarith [(abs_le.mp (sub p le_rfl)).2]

#print axioms SideScales.pay

end Hilbert16.CleanRoom.Route
