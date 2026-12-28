import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryTargets
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedLogFloors
import Hilbert16.ChartRoomContinuation.InitialLaterDependentScale
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.Separation.GoodPhase
/-! # Common bounds for later dependent scales at a free node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
  Hilbert16.InversePackets.DatumEstimates Hilbert16.PackageProofs.RetainedContours

/-- At each late forward column, the original and selected real paths
both bound a later dependent logarithm by half the unchanged free
logarithm. The floor is common before the selected paths.
Source: `02-flags.tex:323–336,409–424`, `04-calculus.tex:46–57,795–812`. -/
theorem initialFamily_laterDependent_half_bounds_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    {V : FlagSequence F} (saturated : Saturated V)
    {M : ℝ} (backgroundCap : 0 ≤ M) :
    ∃ U : ℝ, ∀ (i : ι) (P : FreePath F) (u : ℝ) (late : U ≤ u),
      P.start < u → (A.test i).workingAnchor - R.backstep < u →
      P.freeLog = (A.test i).path.freeLog → FollowsFreeRules P →
      (∀ j, |P.referenceBackground u j| ≤ M) →
      ∀ j l : Fin m, j < l → j ∈ Set.range F.freeNode → l ∉ Set.range F.freeNode →
        (A.test i).path.referenceLog l u ≤ P.referenceLog j u / 2 ∧
          P.referenceLog l u ≤ P.referenceLog j u / 2 := by
  let bound := max A.commonBound M
  have boundNonnegative : 0 ≤ bound := backgroundCap.trans (le_max_right _ _)
  obtain ⟨θ, θPositive, angles⟩ := fixed_chart_angle_floor E A rooms
  obtain ⟨floor, half⟩ := initialFree_laterDependent_log_le_half_exists F boundNonnegative
  obtain ⟨U, floors⟩ := initialFamily_mixed_log_floors_exists A saturated θPositive angles
    boundNonnegative (max 1 floor)
  refine ⟨U, ?_⟩
  intro i P u late pathLate oldCut freeLog rules background j l order free dependent
  let T := A.test i
  have oldLate : T.path.start < u := T.path_backstep.trans_lt oldCut
  have oldBackground (r : Fin m) : |T.path.referenceBackground u r| ≤ bound := by
    have roomLate : (T.geometry.room true r).start < u := by
      rwa [T.geometry.common_start, T.geometry_backstep]
    let z := atHeight true u ((T.geometry.room true r).good u)
    have zReal : z.re = u := Separation.atHeight_re _ _ _
    have inside : z ∈ (T.geometry.room true r).domain := good_height_mem_band _ roomLate
    have control := A.background_domain i true r r ⟨inside, by rw [zReal]; exact oldCut.le⟩
    have vertical : (u : ℂ) + Complex.I * z.im = z := by
      rw [mul_comm, ← zReal]
      exact Complex.re_add_im z
    have h := (A.backgroundControl i true r r).real_jet_bound 0 (Nat.zero_le _) u ⟨z.im, by rwa [vertical]⟩
    simp only [realJet, Function.iterate_zero, id_eq, A.background_reference,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans ((A.background_bound i true r r).trans (le_max_left _ _))
  have newBackground (r : Fin m) : |P.referenceBackground u r| ≤ bound :=
    (background r).trans (le_max_right _ _)
  have oldFloors := floors i T.path u late oldLate oldCut rfl (A.free_rules i) oldBackground
  have newFloors := floors i P u late pathLate oldCut freeLog rules newBackground
  have ordered (Q : FreePath F)
      (gaps : ∀ a b, a < b → max 1 floor ≤ Q.referenceLog a u - Q.referenceLog b u)
      {a b : Fin m} (ab : a ≤ b) : Q.referenceLog b u ≤ Q.referenceLog a u := by
    rcases ab.eq_or_lt with same | strict
    · simp [same]
    · have positiveGap : (1 : ℝ) ≤ Q.referenceLog a u - Q.referenceLog b u :=
        (le_max_left _ _).trans (gaps a b strict)
      linarith only [positiveGap]
  have sameReference : T.path.referenceLog j u = P.referenceLog j u := by
    obtain ⟨a, rfl⟩ := free
    rw [T.path.free_agreement a u oldLate, P.free_agreement a u pathLate, freeLog]
  have original := half T.path u oldLate (A.free_rules i)
    (fun r => (le_max_right _ _).trans (oldFloors.1 r))
    (fun a b ab => (le_max_right _ _).trans (oldFloors.2 a b ab)) oldBackground
    (fun a b ab => ordered T.path oldFloors.2 ab) j l order free dependent
  have selected := half P u pathLate rules
    (fun r => (le_max_right _ _).trans (newFloors.1 r))
    (fun a b ab => (le_max_right _ _).trans (newFloors.2 a b ab)) newBackground
    (fun a b ab => ordered P newFloors.2 ab) j l order free dependent
  exact ⟨by simpa only [sameReference] using original, selected⟩

#print axioms initialFamily_laterDependent_half_bounds_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
