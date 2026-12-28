import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeJet
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeProximity
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # The common analytic approximation on the inner wedge

On the real line the two glued functions have the same germ.
Their defect estimate therefore holds throughout the full wedge.
The uniform Cauchy correction applies on each later cut of this
wedge, including the cut selected for a moving target.
Source: `03-separation.tex:270–294,337–411,435–481,1197–1209`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p : Fin m}
  {T : PacketTest F n b R} {H : RateThreshold m} {z : ℂ}
  {w : List (ComplexDerivativeSlot (n + k))} {lead η : ℝ}

theorem wedgePair_local (f : Bool → ℂ → ℂ)
    (same : z.im = 0 → f true =ᶠ[𝓝 z] f false) :
    (fun v => f (wedgeSign v) v) =ᶠ[𝓝 z] f (wedgeSign z) := by
  rcases lt_trichotomy 0 z.im with up | eq | down
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds up)] with v hv
    simp [wedgeSign, hv.le, up.le]
  · filter_upwards [same eq.symm] with v hv
    rw [show wedgeSign z = true from if_pos eq.le]
    cases wedgeSign v
    · exact hv.symm
    · rfl
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds down)] with v hv
    simp [wedgeSign, not_le.mpr hv, not_le.mpr down]

theorem wedgePoint (past : T.geometry.commonStart < z.re)
    (high : signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) p).good z.re) :
    z ∈ coupledDomain T.geometry (wedgeSign z) p := by
  have started : (T.geometry.room (wedgeSign z) p).start < z.re := by rwa [T.geometry.common_start]
  have order := ((T.geometry.room (wedgeSign z) p).ordered _ started).2.1
  have collar := (T.geometry.room (wedgeSign z) p).collar_positive _ started
  have side := (T.geometry.room (wedgeSign z) p).side_positive _ started
  exact mem_coupledDomain_of_nonneg_below_outer_side _ _ _ past (wedgeSign_height z) (by linarith)

namespace JetWeight

variable (W : JetWeight F p)

def joined (σ : StateSeams T H p) (E : PacketEvaluation C T)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  σ.glue (wedgeSign z) (fun j => W.error E (wedgeSign z) j w) z

set_option maxHeartbeats 2400000 in
theorem joinedRegular (rates : CommonFar A A.threshold) (angular : O.family.InAngularRooms)
    (hw : w ∈ Q.derivatives) (words : Q.derivatives ⊆ R.derivatives) (empty : [] ∈ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (gaps : JetGapsBelow O w lead p.val) :
    ∃ (N : RateThreshold m) (σ : ∀ i, StateSeams (O.family.test i) N p) (H : RateThreshold m) (K : ℝ),
      CommonFar A H ∧ 0 ≤ K ∧
      ∀ i z, z ∈ coupledDomain (O.family.test i).geometry (wedgeSign z) p →
        H.Ready (A.test i).path z.re → lead ≤ familyLead A i z →
        let f := W.joined (σ i) (O.evaluation i) w
        ContDiffAt ℝ 1 f z ∧ ‖pathDefect f z‖ ≤ K * Real.exp (-z.re) ∧ |z.im| ≤ 1 := by
  obtain ⟨N, σ, J, K, common, pos, bound⟩ := W.coupledDefect rates angular hw words empty labels coeff gaps
  obtain ⟨G, named, _, main, _⟩ := presence
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  refine ⟨N, σ, ⟨J.comparisons ++ A.threshold.comparisons ++ G.comparisons ++ L.comparisons⟩, K,
    ((common.append rates).append named).append cl, pos, ?_⟩
  intro i z inside ready late f
  obtain ⟨r, rl⟩ := (RateThreshold.ready_append _ L).mp ready
  obtain ⟨r, rg⟩ := (RateThreshold.ready_append _ G).mp r
  obtain ⟨rj, ra⟩ := (RateThreshold.ready_append J A.threshold).mp r
  let T := O.family.test i
  have past := T.geometry.commonStart_lt_of_mem_coupledDomain inside
  have clock := time i z.re past ((O.ready_iff i _ _).mpr rl)
  let piece (s : Bool) := (σ i).glue s (fun j => W.error (O.evaluation i) s j w)
  have same : f =ᶠ[𝓝 z] piece (wedgeSign z) := by
    apply wedgePair_local piece
    intro axis
    apply W.gluedAxis _ _ past axis
    intro s
    have start : (T.geometry.room s C.firstBand).start < z.re := by rwa [T.geometry.common_start]
    have up : signedHeight s z = 0 := by simp [signedHeight, axis]
    have hit := firstBelowGood (G := T.geometry) C.firstBand_zero past up.ge
      (up.le.trans ((T.geometry.room s C.firstBand).collar_small _ start).1.le)
    exact main i s _ z hit ⟨(A.test i).cut_le_re_of_mem_room (O.domain_subset i s _ hit.1),
      RateThreshold.Ready.rateReady ra, rg⟩
  obtain ⟨smooth, defect⟩ := bound i _ z inside rj late
  rw [pathDefect_congr same]
  obtain ⟨_, _, hz, _⟩ := inside
  exact ⟨smooth.congr_of_eventuallyEq same, defect, clock.strip hz⟩

#print axioms joinedRegular

end JetWeight
end Hilbert16.CleanRoom.Route
