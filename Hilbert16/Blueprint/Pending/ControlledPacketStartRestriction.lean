import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSubRooms
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem restricted_background_eq {P₁ P₂ : FreePath F}
    (hp : P₁ = P₂) {G₁ : AngularGeometry P₁} {G₂ : AngularGeometry P₂}
    (hg : HEq G₁.determination G₂.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G₁.determination sign j).background z l =
      (G₂.determination sign j).background z l := by
  subst hp
  have hEq : G₁.determination = G₂.determination := eq_of_heq hg
  exact congrArg (fun D : Bool → Fin m → BandDetermination P₁ =>
    (D sign j).background z l) hEq

private theorem choose_packetTest_startRestriction (T : PacketTest F n b R)
    (s a : ℝ) (hs : T.geometry.commonStart ≤ s)
    (ha : T.workingAnchor ≤ a) (hback : s = a - R.backstep) :
    ∃ U : PacketTest F n b R, PacketTestStartRestriction T U s a := by
  obtain ⟨G, hcommon, hdet, hsideDef, hsideWeight, hsidePower, hepsilon,
      hconstant, herror, hjet, hpolylog, hbuffer, hrooms, hdomains,
      hcollars, hfringes⟩ :=
    angular_start_restriction_proof m k F T.path T.geometry s hs
  let U : PacketTest F n b R := {
    path := T.path
    ordinary := T.ordinary
    workingAnchor := a
    working_anchor_after_tuning := le_trans T.working_anchor_after_tuning ha
    geometry := G
    geometry_order := by rw [hjet]; exact T.geometry_order
    side_weight_guard := by rw [hsideWeight]; exact T.side_weight_guard
    join_epsilon_guard := by
      intro j
      rw [hepsilon]
      exact T.join_epsilon_guard j
    full_ordinary_range := by
      intro sign j z hz hf
      rw [hdomains sign j] at hz
      exact T.full_ordinary_range sign j z hz.1
        ((sub_le_sub_right ha R.backstep).trans hf)
    backstep_room := by linarith [T.backstep_room]
    path_backstep := by linarith [T.path_backstep]
    geometry_backstep := hcommon.trans hback
  }
  refine ⟨U, ?_⟩
  refine {
    path := rfl
    ordinary := rfl
    anchor := rfl
    input := rfl
    start := hcommon
    determination := heq_of_eq hdet
    sideDefining := hsideDef
    sideWeight := hsideWeight
    sidePower := hsidePower
    epsilon := hepsilon
    constant := hconstant
    error := herror
    jetOrder := hjet
    polylogPower := hpolylog
    bufferPower := hbuffer
    rooms := ?_
    domains := hdomains
    collars := hcollars
    fringes := hfringes
  }
  intro sign j
  rcases hrooms sign j with ⟨_, hlower, hgood, hside, hupper, hcollar, hwidth⟩
  exact ⟨hlower, hgood, hside, hupper, hcollar, hwidth⟩

/-- Restrict each test, retaining the entire common-control record.
Choose the preceding test witness separately for each member. Copy bounds,
moduli, comparisons and background controls; use the domain intersections
for background coverage and the unchanged ordinary test for every real jet.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem controlledPacket_startRestriction_exists (A : ControlledPacketTests F b R ι)
    (s a : ι → ℝ) (hs : ∀ i, (A.test i).geometry.commonStart ≤ s i)
    (ha : ∀ i, (A.test i).workingAnchor ≤ a i)
    (hback : ∀ i, s i = a i - R.backstep) :
    Nonempty (ControlledPacketStartRestriction A s a) := by
  have hex : ∀ i, ∃ U : PacketTest F n b R,
      PacketTestStartRestriction (A.test i) U (s i) (a i) := by
    intro i
    exact choose_packetTest_startRestriction (A.test i) (s i) (a i)
      (hs i) (ha i) (hback i)
  let test : ι → PacketTest F n b R := fun i => Classical.choose (hex i)
  have hcut : ∀ i, PacketTestStartRestriction (A.test i) (test i) (s i) (a i) :=
    fun i => Classical.choose_spec (hex i)
  have hpath : ∀ i, (test i).path = (A.test i).path := fun i => (hcut i).path
  have hordinary : ∀ i, (test i).ordinary = (A.test i).ordinary :=
    fun i => (hcut i).ordinary
  have hbuffer : ∀ i, (test i).geometry.bufferPower ≤ A.bufferBound := by
    intro i
    rw [(hcut i).bufferPower]
    exact A.buffer_bound i
  have hangular : PacketFamilyAngularControls test :=
    domainRestrictionAngularControls A.test test A.angularControls hpath
      (fun i sign j z hz => by
        rw [(hcut i).domains sign j] at hz
        exact hz.1)
      A.polylogBound (fun i => (hcut i).polylogPower.symm ▸ A.polylog_bound i) A.bufferBound hbuffer
  let family : ControlledPacketTests F b R ι := {
    test := test
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id
      (fun i => congrArg OrdinaryTest.value (hordinary i))
      (fun i => congrArg OrdinaryTest.real_reference (hordinary i)) (by
        intro i sign j z hz
        rw [(hcut i).domains sign j] at hz
        exact hz.1) le_rfl
    ordinary_forward_strip := fun i z hz hf hw => by
      rw [(hcut i).start] at hz
      rw [(hcut i).anchor] at hf
      rw [hordinary i] at hw ⊢
      exact A.ordinary_forward_strip i z (lt_of_le_of_lt (hs i) hz)
        ((sub_le_sub_right (ha i) R.backstep).trans hf) hw
    ordinary_room_width := fun i sign j z hz => by
      rw [(hcut i).domains sign j] at hz
      rw [hordinary i]
      exact A.ordinary_room_width i sign j z hz.1
    anchorFloor := A.anchorFloor
    anchor_floor := fun i => by
      rw [hpath i]
      exact A.anchor_floor i
    startFloor := hangular.startFloor
    start_floor := hangular.start_floor
    polylogBound := hangular.polylogBound
    polylog_bound := hangular.polylog_bound
    bufferBound := hangular.bufferBound
    buffer_bound := hangular.buffer_bound
    free_rules := fun i => (hpath i).symm ▸ A.free_rules i
    cap_control := A.cap_control.reindex id
      (fun i => by rw [hpath i]; rfl)
      (fun i => by rw [(hcut i).anchor]; exact sub_le_sub_right (ha i) _)
    commonBound := A.commonBound
    commonBound_positive := A.commonBound_positive
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun i e he => by
      rw [hpath i]
      exact A.comparisons_diverge i e he
    ordinary_jet_bound := fun i j r hr u hu hf => by
      rw [(hcut i).anchor] at hf
      rw [hordinary i] at hu ⊢
      exact A.ordinary_jet_bound i j r hr u hu ((sub_le_sub_right (ha i) R.backstep).trans hf)
    positive_jet_small := fun L i j r hr hr' u hu hf hw => by
      rw [(hcut i).anchor] at hf
      rw [hpath i] at hw
      rw [hordinary i] at hu ⊢
      exact A.positive_jet_small L i j r hr hr' u hu
        ((sub_le_sub_right (ha i) R.backstep).trans hf) hw
    backgroundControl := A.backgroundControl
    background_domain := fun i sign j l z hz => by
      obtain ⟨hz, hf⟩ := hz
      rw [(hcut i).domains sign j] at hz
      rw [(hcut i).anchor] at hf
      exact A.background_domain i sign j l
        ⟨hz.1, (sub_le_sub_right (ha i) R.backstep).trans hf⟩
    background_value := fun i sign j l z hz => by
      rw [(hcut i).domains sign j] at hz
      have hval := A.background_value i sign j l hz.1
      calc
        (A.backgroundControl i sign j l).value z =
            ((A.test i).geometry.determination sign j).background z l := hval
        _ = ((test i).geometry.determination sign j).background z l := by
          exact (restricted_background_eq (hpath i) (hcut i).determination
            sign j l z).symm
    background_reference := fun i sign j l u => by
      rw [hpath i]
      exact A.background_reference i sign j l u
    background_bound := A.background_bound
    geometry_bound := fun i => by
      rw [(hcut i).constant]
      exact A.geometry_bound i
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u hf => by
      rw [(hcut i).anchor] at hf
      rw [(hcut i).error]
      exact A.geometry_error_bound i u ((sub_le_sub_right (ha i) R.backstep).trans hf)
    individual_return := fun W hW hb i => by
      obtain ⟨start, hstart⟩ := A.individual_return W hW hb i
      refine ⟨start, fun u hu => ?_⟩
      rw [hordinary i]
      exact hstart u hu
    ordinary_room_growth := OrdinaryRoomGrowth.of_sub_rooms A.ordinary_room_growth test hpath
      (fun i => congrArg OrdinaryTest.value (hordinary i)) (fun i => (hcut i).determination)
      (fun i sign j z hz => by
        rw [(hcut i).domains sign j] at hz
        exact hz.1)
      A.threshold (fun _ _ h => h)
      (fun i => by rw [(hcut i).anchor]; exact sub_le_sub_right (ha i) R.backstep)
    ordinary_room_drift := OrdinaryRoomDrift.of_sub_rooms A.ordinary_room_drift test id
      (fun i => congrArg OrdinaryTest.value (hordinary i))
      (fun i => congrArg OrdinaryTest.real_reference (hordinary i))
      (fun i sign j z hz => by
        rw [(hcut i).domains sign j] at hz
        exact hz.1)
      (fun i => by rw [(hcut i).anchor]; exact sub_le_sub_right (ha i) R.backstep)
  }
  exact ⟨{
    family := family
    tests := hcut
    commonBound := rfl
    smallJets := rfl
    threshold := rfl
    backgrounds := rfl
    geometry_error := rfl
  }⟩

end Hilbert16.Blueprint
