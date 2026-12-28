import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequestControls
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.GeneralFamilyFromJoins
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceEvaluation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorOldJoinDecay
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# The complete next coupling on the scalar isolation family

The new scalar join and every inherited join use the same actual pieces
on the same successor. Their finite constants and thresholds combine
before constructing the coupled packets and selected prefixes.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Full scalar isolation supplies the new join while the actual parent's
controls transport all old joins into this same successor coupling. -/
theorem probe_successor_control_from_isolation
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val)
    {R R' : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν))
    (Q : CoupledQuantitativeControl G) (exact : S'.Exact) (floor : S'.StartFloor)
    (a ε : ℝ) (hε : 0 < ε)
    (href : (probeChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R')
    (extension : LaterRequestExtension R R')
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (newjoins : R'.retainedJoins = insert p R.retainedJoins)
    (shift : ℝ) (successor : S.Successor shift S') (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (phase' : UniformHorizontalPhase S'.family)
    (clock' : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1)
    (isolation : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
      (S'.family.test q).workingAnchor ≤ z.re → H.Ready (S'.family.test q).path z.re →
      ‖Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign p).scale p z) *
          ((S'.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
        ((S'.evaluation q).raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z‖ ≤
        K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re)) :
    ∃ (G' : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) p a))
      (Q' : CoupledQuantitativeControl G') (P' : SelectedCoupledFamily D.pathSupply G'),
      G'.bounds.constant = S'.bounds.constant ∧ Q'.far.threshold = G'.bounds.threshold ∧
      (∀ q, (P'.selected q).history = S'.history q ∧
        (P'.selected q).control.far.threshold = Q'.far.threshold ∧
        (P'.selected q).coupled.bounds.threshold = G'.bounds.threshold) ∧
      Q'.cutoffLoss.value = (fun u => Real.exp (-u)) := by
  let next : Fin m := ⟨p.val + 1, hp⟩
  let ell := Function.update (exponentCoordinates m ν) p a
  have hpn : p ≤ next := Nat.le_succ _
  obtain ⟨raw, retained, normalizations, zeroth, first, side, taylor, window⟩ :=
    probe_child_request_controls ν p hp positive G Q a ε hε href extension
  let piece := fun q sign j (hj : j ≤ next) =>
    probeCoupledPieceEvaluation (S'.evaluation q) sign j next ell (raw sign j hj)
  obtain ⟨Hold, Kold, cold, hHold, hKold, hcold, old⟩ :=
    probe_successor_old_join_decay hp S S' G Q shift successor kept clock offset anchor
      (fun sign j hj => raw sign j (hj.trans hpn)) (fun q sign j hj => piece q sign j (hj.trans hpn))
  have anchor' q : (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift) := by
    have hpath := (successor q).1.2.2.2.2.1
    rw [(successor q).2.1]
    linarith [anchor q]
  obtain ⟨B, _, hreadyB⟩ := probe_bounds_above_working_anchor S'.bounds H hH
    (offset + shift) anchor' clock'
  let Hall : RateThreshold m := ⟨Hold.comparisons ++ B.threshold.comparisons⟩
  have hHall : ∀ e ∈ Hall.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1 :=
    fun e he => (List.mem_append.mp he).elim (hHold e) (B.threshold_expressions e)
  let Kall := max Kold K
  let call := min cold c
  have hKall : 0 < Kall := hKold.trans_le (le_max_left _ _)
  have hcall : 0 < call := lt_min hcold hc
  have weaken {x J : ℝ} (hJ : 0 ≤ J) (K₀ c₀ : ℝ)
      (hK₀ : K₀ ≤ Kall) (hc₀ : call ≤ c₀)
      (bound : x ≤ K₀ * Real.exp (-c₀ * J)) : x ≤ Kall * Real.exp (-call * J) := by
    apply bound.trans
    apply mul_le_mul hK₀ _ (Real.exp_pos _).le hKall.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc₀) hJ)
  have alljoins q sign j (hj : j < next) z
      (hz : z ∈ ((S'.family.test q).geometry.room sign j).collar)
      (hr : Hall.Ready (S'.family.test q).path z.re) :
      ‖(piece q sign j hj.le).jet [] z -
        (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) next.isLt⟩
          (by change j.val + 1 ≤ next.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
        Kall * Real.exp (-call * (S'.family.test q).path.joinCost j z.re) := by
    have hJ : 0 ≤ (S'.family.test q).path.joinCost j z.re :=
      div_nonneg (Real.exp_pos _).le ((S'.family.test q).geometry.rates_positive sign j z.re hz.1.1).le
    by_cases hcurrent : j = p
    · subst j
      have hnew : ‖(piece q sign p hpn).jet [] z - (piece q sign next le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
        have hb : B.threshold.Ready (S'.family.test q).path z.re :=
          fun e he => hr e (List.mem_append_right _ he)
        have h := hreadyB q z.re hb
        have hm := probe_join_membership B.toUniformPacketBounds ell q sign p next rfl
          (raw sign p hpn) (raw sign next le_rfl) hz
          ⟨(sub_le_self _ R'.backstep_nonnegative).trans h.2.2, hb⟩
        rw [probe_child_piece_join_identity (S'.evaluation q) sign p hp (exponentCoordinates m ν) a
          (piece q sign p hpn) (piece q sign next le_rfl) z hz hm]
        exact isolation q sign z hz h.2.2 h.2.1
      exact weaken hJ K c (le_max_right _ _) (min_le_right _ _) hnew
    · have hjp : j < p := by
        change j.val < p.val
        change j.val < p.val + 1 at hj
        have hne : j.val ≠ p.val := fun h => hcurrent (Fin.ext h)
        omega
      exact weaken hJ Kold cold (le_max_left _ _) (min_le_left _ _)
        (old q sign j
          ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjp) p.isLt⟩ hjp
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjp) rfl z hz
          (fun e he => hr e (List.mem_append_left _ he)))
  have joins' : ∀ j ∈ R'.retainedJoins, j < next := by
    intro j hj
    rw [newjoins] at hj
    have hpn' : p < next := Nat.lt_succ_self _
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hpn'
    · exact (joins j hj).trans hpn'
  have weight : 2 + ∑ j, |ell j| ≤ R'.minimumSideWeight :=
    (le_max_right _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  obtain ⟨G', Q', P', hconstant, hfar, hP, hloss, _⟩ :=
    probe_general_family_from_joins S' exact floor next ell piece raw retained joins' normalizations
      zeroth first side taylor window phase' clock' (offset + shift) anchor'
      (fun q => weight.trans (S'.family.test q).side_weight_guard)
      Kall call hKall hcall Hall hHall alljoins
  exact ⟨G', Q', P', hconstant, hfar, hP, hloss⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
