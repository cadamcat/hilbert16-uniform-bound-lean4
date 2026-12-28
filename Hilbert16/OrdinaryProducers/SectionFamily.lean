import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.Pending.ThickenOrdinaryDeriv
import Hilbert16.OrdinaryProducers.Pending.ThickenOrdinaryDrift
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionTest
/-!
# Controlled families along the ordinary zero section

A controlled family of the pulled-back request pushes to a controlled
family of the old request. The free path, the thresholds and the angular
geometry stay in place. The inserted ordinary coordinate is identically
zero, so its real jets vanish and the retained coordinates keep their bounds.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {n k : ℕ}

/-- The inserted ordinary coordinate of a thickened test is the zero function. -/
theorem thickenOrdinary_realJet_last {N : ℕ}
    (T : OrdinaryTest n (0 : Space n) N) (a : ℕ) :
    realJet a (fun v => ((thickenOrdinaryTest T).real_reference v (Fin.last n) : ℂ)) =
      fun _ => (0 : ℂ) := by
  have hfun :
      (fun v => ((thickenOrdinaryTest T).real_reference v (Fin.last n) : ℂ)) =
        fun _ => (0 : ℂ) := by
    funext v
    have href : (thickenOrdinaryTest T).real_reference v =
        ordinaryZeroSection n (T.real_reference v) := rfl
    rw [href, ordinaryZeroSection_apply]
    simp [Fin.snoc_last]
  rw [hfun]
  exact realJet_const_zero a

/-- A retained ordinary coordinate keeps the lower real jet. -/
theorem thickenOrdinary_realJet_cast {N : ℕ}
    (T : OrdinaryTest n (0 : Space n) N) (i : Fin n) (a : ℕ) :
    realJet a (fun v => ((thickenOrdinaryTest T).real_reference v i.castSucc : ℂ)) =
      realJet a (fun v => (T.real_reference v i : ℂ)) := by
  have hfun :
      (fun v => ((thickenOrdinaryTest T).real_reference v i.castSucc : ℂ)) =
        fun v => (T.real_reference v i : ℂ) := by
    funext v
    have href : (thickenOrdinaryTest T).real_reference v =
        ordinaryZeroSection n (T.real_reference v) := rfl
    rw [href, ordinaryZeroSection_apply]
    simp [Fin.snoc_castSucc]
  rw [hfun]

/-- Push a controlled family of `pullbackPacketRequest W` onto `W`. -/
def pushControlledTests {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι) :
    ControlledPacketTests F (0 : Space (n + 1)) W ι where
  test i := sectionPacketTest (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := by
    intro i e he
    have hpath : (sectionPacketTest (A.test i)).path = (A.test i).path := rfl
    rw [hpath]
    exact A.comparisons_diverge i e he
  ordinary_jet_bound := by
    intro i j a ha u hu hcut
    have hu0 : (u : ℂ) ∈ (A.test i).ordinary.domain := by
      simpa [sectionPacketTest, thickenOrdinaryTest] using hu
    have hord : (sectionPacketTest (A.test i)).ordinary =
        thickenOrdinaryTest (A.test i).ordinary := rfl
    refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [hord, congrFun (thickenOrdinary_realJet_last (A.test i).ordinary a) u]
      simp
      exact le_of_lt A.commonBound_positive
    · rw [hord, congrFun (thickenOrdinary_realJet_cast (A.test i).ordinary t a) u]
      exact A.ordinary_jet_bound i t a ha u hu0 hcut
  positive_jet_small := by
    intro L i j a ha hN u hu hcut hL
    have hu0 : (u : ℂ) ∈ (A.test i).ordinary.domain := by
      simpa [sectionPacketTest, thickenOrdinaryTest] using hu
    have hord : (sectionPacketTest (A.test i)).ordinary =
        thickenOrdinaryTest (A.test i).ordinary := rfl
    refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [hord, congrFun (thickenOrdinary_realJet_last (A.test i).ordinary a) u]
      simp
      exact (A.smallJets L).nonnegative u
    · rw [hord, congrFun (thickenOrdinary_realJet_cast (A.test i).ordinary t a) u]
      exact A.positive_jet_small L i t a ha hN u hu0 hcut hL
  backgroundControl := A.backgroundControl
  background_domain := by
    intro i sign j l
    have hgeom : (sectionPacketTest (A.test i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.background_domain i sign j l
  background_value := by
    intro i sign j l
    have hgeom : (sectionPacketTest (A.test i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.background_value i sign j l
  background_reference := by
    intro i sign j l u
    have hpath : (sectionPacketTest (A.test i)).path = (A.test i).path := rfl
    rw [hpath]
    exact A.background_reference i sign j l u
  background_bound := A.background_bound
  geometry_bound := by
    intro i
    have hgeom : (sectionPacketTest (A.test i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound := by
    intro i u
    have hgeom : (sectionPacketTest (A.test i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.geometry_error_bound i u
  ordinary_room_growth :=
    OrdinaryRoomGrowth.of_deriv_le A.ordinary_room_growth _ A.threshold id A.bufferBound
      A.buffer_bound 1 0 zero_le_one le_rfl (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => le_add_of_le_of_nonneg
        ((thickenOrdinaryTest_deriv_le (A.test i).ordinary z
          ((A.test i).room_ordinary_range hz).1).trans (one_mul _).symm.le) le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    OrdinaryRoomDrift.of_le A.ordinary_room_drift _ id 1 zero_le_one (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => (thickenOrdinaryTest_drift_le (A.test i).ordinary z z.re).trans
        (one_mul _).symm.le) (fun _ => le_rfl)
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.coordinates
    (fun _ _ _ => Set.Subset.rfl) le_rfl (by
      intro i j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · refine Or.inr ⟨0, ?_, ?_⟩
        · funext z
          simp [sectionPacketTest, thickenOrdinaryTest, complexOrdinarySection_apply]
        · funext u
          simp [sectionPacketTest, thickenOrdinaryTest, ordinaryZeroSection_apply]
      · refine Or.inl ⟨l, ?_, ?_⟩
        · funext z
          simp [sectionPacketTest, thickenOrdinaryTest, complexOrdinarySection_apply]
        · funext u
          simp [sectionPacketTest, thickenOrdinaryTest, ordinaryZeroSection_apply])
  individual_return := by
    intro W hW hb i
    have hpre : IsOpen ((ordinaryZeroSection n) ⁻¹' W) :=
      hW.preimage (ordinaryZeroSection n).continuous
    have h0 : (0 : Space n) ∈ (ordinaryZeroSection n) ⁻¹' W := by
      simpa [ordinaryZeroSection_zero] using hb
    obtain ⟨start, hstart⟩ := A.individual_return _ hpre h0 i
    refine ⟨start, ?_⟩
    intro u hu
    have href : (sectionPacketTest (A.test i)).ordinary.real_reference u =
        ordinaryZeroSection n ((A.test i).ordinary.real_reference u) := rfl
    rw [href]
    exact hstart u hu

/-- Drop the last ordinary coordinate. -/
def projectOrdinaryTest {N : ℕ}
    (T : OrdinaryTest (n + 1) (0 : Space (n + 1)) N) :
    OrdinaryTest n (0 : Space n) N where
  domain := T.domain
  domain_open := T.domain_open
  value := fun z => complexOrdinaryProjection n (T.value z)
  holomorphic :=
    ((complexOrdinaryProjection n).analyticOnNhd (univ : Set (ComplexSpace (n + 1)))).comp
      T.holomorphic (mapsTo_univ _ _)
  real_symmetric := by
    intro z hz hzstar
    funext j
    have h := congrFun (T.real_symmetric z hz hzstar) j.castSucc
    simpa [complexOrdinaryProjection_apply] using h
  start := T.start
  halfWidth := T.halfWidth
  halfWidth_positive := T.halfWidth_positive
  forward_domain := T.forward_domain
  real_reference := fun u j => T.real_reference u j.castSucc
  real_agreement := by
    intro u hu
    funext j
    have h := congrFun (T.real_agreement u hu) j.castSucc
    simpa [complexOrdinaryProjection_apply] using h
  return_to_germ := by
    have hlim :=
      ((complexOrdinaryProjection n).continuous.tendsto _).comp T.return_to_germ
    have h0 : complexOrdinaryProjection n (fun j => ((0 : Space (n + 1)) j : ℂ)) =
        fun j => ((0 : Space n) j : ℂ) := by
      funext j
      simp [complexOrdinaryProjection_apply]
    exact h0 ▸ hlim
  slow_jets := by
    intro j a ha hN
    exact T.slow_jets j.castSucc a ha hN

/-- A packet test of the old request, with ordinary value on the zero section,
projects to a test of the pulled-back request. -/
def projectPacketTest {m : ℕ} {F : FlagSignature m k}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (T : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (hsec : ∀ z, T.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (T.ordinary.value z))) :
    PacketTest F n (0 : Space n) (pullbackPacketRequest W) where
  path := T.path
  ordinary := projectOrdinaryTest T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := by
    simpa [pullbackPacketRequest] using T.geometry_order
  side_weight_guard := by
    simpa [pullbackPacketRequest] using T.side_weight_guard
  join_epsilon_guard := by
    simpa [pullbackPacketRequest] using T.join_epsilon_guard
  full_ordinary_range := by
    intro sign j z hz _
    obtain ⟨hdom, hval⟩ := T.room_ordinary_range hz
    refine ⟨hdom, ?_⟩
    change complexOrdinaryProjection n (T.ordinary.value z) ∈
      complexOrdinarySection n ⁻¹' W.ordinary.larger
    rw [mem_preimage, ← hsec z]
    exact hval
  backstep_room := by
    simpa [pullbackPacketRequest, projectOrdinaryTest] using T.backstep_room
  path_backstep := by
    simpa [pullbackPacketRequest] using T.path_backstep
  geometry_backstep := T.geometry_backstep

#print axioms thickenOrdinary_realJet_last
#print axioms thickenOrdinary_realJet_cast
#print axioms pushControlledTests
#print axioms projectOrdinaryTest
#print axioms projectPacketTest

end Hilbert16.OrdinaryProducers
