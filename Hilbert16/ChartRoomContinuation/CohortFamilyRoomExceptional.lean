import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortNoncappedExceptionalForward
import Hilbert16.ChartRoomContinuation.InitialCappedExceptionalRoom
import Hilbert16.ChartRoomContinuation.InitialFamilyLaterDependentScale
import Hilbert16.ChartRoomContinuation.InitialFamilyRoomExceptional
import Hilbert16.ChartRoomContinuation.InitialFreeNoDatumCapOwner
import Hilbert16.ChartRoomContinuation.InitialSamplePathAtCut
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Common exceptional estimates in the selected angular rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
  Hilbert16.InversePackets.DatumEstimates Hilbert16.PackageProofs.RetainedContours

/-- The selected room has one common exceptional error. The dependent
and uncapped bounds use the real estimates. At a capped free transition
the old exceptional bound transfers at the buffered side with the
retained side parameters.
Source: `02-flags.tex:602–634,793–829` and `04-calculus.tex:46–57,795–817`. -/
theorem chartFamily_room_exceptional_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    {compactRange : Set (ComplexSpace n)} (compact : IsCompact compactRange) (chart : compactRange ⊆ E.domain)
    (order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder)
    {V : FlagSequence F} (saturated : Saturated V)
    {M : ℝ} (backgroundCap : 0 ≤ M) :
    ∃ (floor U : ℝ) (ω : VanishingModulus),
      ∀ (i : ι) {J : ℕ} (ordinary : OrdinaryTest n b J) (sample : ℂ) (cut : ℝ)
        (Q : InitialChartSamplePath E (A.test i) sample ordinary cut),
        U ≤ cut → (A.test i).workingAnchor - R.backstep ≤ cut →
        ordinary.domain = interpolationStrip 1 →
        MapsTo ordinary.value (interpolationStrip 1) compactRange →
        4 ≤ (A.test i).geometry.constant →
        (∀ l u, cut < u → |Q.path.referenceBackground u l| ≤ M) →
        (∀ l u, cut < u → floor ≤ Q.path.referenceLog l u) →
        ∀ {D : Bool → Fin m → BandDetermination Q.path} {N : ℕ} {width start : ℝ}
          {H : PathEstimates Q.path D N width start} (S : Setup H),
          S.S0 ≤ cut → S.w = (A.test i).geometry.sideWeight → S.K = (A.test i).geometry.sidePower →
          ∀ {buffer : ℕ}, S.K + 2 ≤ (buffer : ℝ) → buffer ≤ 6 →
          ∀ sign (j : Fin m) (hj : 0 < j.val) (z : ℂ) (side shift : ℝ),
            cut < z.re → 0 ≤ signedHeight sign z →
            signedHeight sign z < side + 2 * (2 /
              ((A.test i).geometry.constant * Q.path.rate j z.re * (1 + Q.path.referenceLog j z.re) ^ buffer)) →
            |signedHeight sign z| ≤ 2 / Q.path.rate j z.re →
            |th (D sign j) sign j z.re (signedHeight sign z)| ≤ Real.pi / 2 →
            side ∈ Icc (S.lroot sign j 1 z.re) (S.lroot sign j 2 z.re) → |shift| ≤ 1 / 100 →
            ((D sign j).barrier j S.w S.K (atHeight sign z.re side)).re + shift = 0 →
            Q.path.scale j z.re / (1 + Q.path.referenceLog j z.re) ^ buffer ≤ ((D sign j).scale j z).re →
            Real.log (2 + Q.path.rate ⟨j.val - 1, by omega⟩ z.re) ≤
              (A.test i).geometry.constant * Q.path.enteringExceptional j +
                ω.value z.re * ((D sign j).scale j z).re := by
  obtain ⟨w, _, same⟩ := rooms.2
  obtain ⟨floor, capped⟩ := initialFreeRoom_exceptional_upper_exists E w A.commonBound A.commonBound_positive
  obtain ⟨laterU, later⟩ := initialFamily_laterDependent_half_bounds_exists E A rooms saturated backgroundCap
  obtain ⟨realError, realU, real⟩ :=
    chartFamily_exceptional_of_dependent_or_uncapped E A rooms compact chart order 1 le_rfl
  obtain ⟨errorU, errorSmall⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  let α := 2 * Real.exp 2
  have αNonnegative : 0 ≤ α := by dsimp only [α]; positivity
  let ω : VanishingModulus := {
    value := fun u => α * A.geometry_error.value u + (realError 6).value u
    nonnegative := fun u => add_nonneg
      (mul_nonneg αNonnegative (A.geometry_error.nonnegative u)) ((realError 6).nonnegative u)
    tends_zero := by
      simpa only [mul_zero, zero_add] using
        (A.geometry_error.tends_zero.const_mul α).add (realError 6).tends_zero }
  refine ⟨max 1 floor, max errorU (max laterU realU), ω, ?_⟩
  intro i J ordinary sample cut Q late oldCut strip range constant backgrounds refs D N width start H S
    setupStart weight power buffer bufferOrder bufferSix sign j hj z side shift after nonnegative upper
    height phase bracket shiftBound equation retained
  let T := A.test i
  let u := z.re
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have pastOld := oldCut.trans_lt after
  have pathLate : Q.path.start < u := lt_of_le_of_lt (by linarith only [Q.start]) after
  have setupLate : S.S0 < u := setupStart.trans_lt after
  have refOne : 1 ≤ Q.path.referenceLog j u := (le_max_left _ _).trans (refs j u after)
  have denominator : 0 < 1 + Q.path.referenceLog j u := by linarith only [refOne]
  have retainedNonnegative : 0 ≤ ((D sign j).scale j z).re := by
    refine le_trans ?_ retained
    exact div_nonneg (Real.exp_pos _).le (pow_nonneg denominator.le _)
  have exceptionalNonnegative := Setup.enteringExceptional_nonneg Q.path j
  change Real.log (2 + Q.path.rate prev u) ≤ _ + ω.value u * _
  by_cases covered : prev ∉ Set.range F.freeNode ∨ Q.path.uncappedAnchor prev ≠ none
  · have uBound : realU ≤ cut := (le_max_right _ _).trans ((le_max_right _ _).trans late)
    have bound := real i ordinary sample cut Q uBound oldCut strip range j hj 6 u after covered
    have two : 1 ≤ 1 + Q.path.referenceLog j u := by linarith only [refOne]
    have bufferLe : Q.path.scale j u / (1 + Q.path.referenceLog j u) ^ 6 ≤ ((D sign j).scale j z).re :=
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos denominator _) (pow_le_pow_right₀ two bufferSix)).trans retained
    have errorLe : (realError 6).value u ≤ ω.value u :=
      le_add_of_nonneg_left (mul_nonneg αNonnegative (A.geometry_error.nonnegative _))
    rw [one_mul, mul_div_assoc] at bound
    exact bound.trans (add_le_add
      (le_mul_of_one_le_left exceptionalNonnegative (by linarith only [constant]))
      (mul_le_mul errorLe bufferLe (div_nonneg (Real.exp_pos _).le (pow_nonneg denominator.le _)) (ω.nonnegative _)))
  · have prevFree : prev ∈ Set.range F.freeNode := Classical.byContradiction fun h => covered (.inl h)
    have noDatum : Q.path.uncappedAnchor prev = none := Classical.byContradiction fun h => covered (.inr h)
    have adjacent : j.val = prev.val + 1 := by dsimp only [prev]; omega
    have free := initialFree_successor_free_of_no_datum Q.path Q.free_rules prevFree adjacent noDatum
    obtain ⟨ref, rate⟩ : Q.path.referenceLog j u = T.path.referenceLog j u ∧
        Q.path.rate j u = T.path.rate j u := by
      obtain ⟨l, rfl⟩ := free
      exact Q.free_reference l u pastOld.le
    have oldLate : (T.geometry.room sign j).start < u := by
      rwa [T.geometry.common_start, T.geometry_backstep]
    have oldSmall := errorSmall u ((le_max_left _ _).trans (late.trans after.le))
    have error : T.geometry.error.value u ≤ 1 / 100 :=
      (A.geometry_error_bound i u pastOld.le).trans oldSmall.le
    have laterLate : laterU ≤ u :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (late.trans after.le))
    have dependent (l : Fin m) (jl : j < l) (isDependent : l ∉ Set.range F.freeNode) :=
      later i Q.path u laterLate pathLate pastOld Q.freeLog Q.free_rules (fun a => backgrounds a u after)
        j l jl free isDependent
    have result := capped T (rooms.1 i) S (weight.trans (same i).1) (same i).1 power
      constant (A.geometry_bound i) Q.freeLog Q.uncapped sign j hj prevFree free z setupLate oldLate
      pathLate ((le_max_right _ _).trans (refs j u after)) ref rate error dependent
      bufferOrder bufferSix bracket shiftBound equation nonnegative upper.le height ((le_abs_self _).trans phase)
    have errorLe : α * T.geometry.error.value u ≤ ω.value u :=
      (mul_le_mul_of_nonneg_left (A.geometry_error_bound i u pastOld.le) αNonnegative).trans
        (le_add_of_nonneg_right ((realError 6).nonnegative _))
    exact result.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right errorLe retainedNonnegative))

#print axioms chartFamily_room_exceptional_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
