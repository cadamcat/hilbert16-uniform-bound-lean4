import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedContourNativeCompatibility
import Hilbert16.CleanRoom.Calculus.PreparedContourRegime
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PackageProofs.RetainedContours.Construction.Contour
import Hilbert16.PackageProofs.RetainedContours.Construction.FirstLower
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # The finite contour request on the prepared native path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : BandDetermination P} {N : ℕ} {start : ℝ}

/-- The contour error pays the angular, exceptional and real gap
errors together. Source: `02-flags.tex:636–697,793–835`. -/
def nativeContourError (angular exceptional ratio : VanishingModulus) : VanishingModulus where
  value := fun u => angular.value u + exceptional.value u + ratio.value u
  nonnegative := fun u => add_nonneg (add_nonneg (angular.nonnegative u) (exceptional.nonnegative u))
    (ratio.nonnegative u)
  tends_zero := by
    simpa only [add_zero] using (angular.tends_zero.add exceptional.tends_zero).add ratio.tends_zero

/-- A common positive lower bound for all the requested ceilings,
including one half. Source: `02-flags.tex:581–619,659–697`. -/
theorem nativeContour_ceilingFloor (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) :
    ∃ minimum : ℝ, 0 < minimum ∧ minimum ≤ 1 / 2 ∧ ∀ j, minimum ≤ ceiling j := by
  classical
  let values : Finset ℝ := insert (1 / 2) (Finset.univ.image ceiling)
  have present : values.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let minimum := values.min' present
  refine ⟨minimum, ?_, Finset.min'_le values _ (Finset.mem_insert_self _ _), ?_⟩
  · change 0 < values.min' present
    have mem := Finset.min'_mem values present
    rcases Finset.mem_insert.mp mem with half | later
    · rw [half]
      norm_num
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp later
      rw [← eq]
      exact positive i
  · intro j
    exact Finset.min'_le values _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))

/-- A common positive lower bound for all the joins of a request, whose multiples by the joins stay below one
quarter. Source: `02-flags.tex:581–619,659–697`. -/
theorem nativeContour_joinFloor (join : Fin m → ℝ) (positive : ∀ j, 0 < join j) :
    ∃ minimum : ℝ, 0 < minimum ∧ minimum ≤ 1 / 2 ∧ ∀ j, minimum ≤ join j ∧ 4 * join j * minimum ≤ 1 := by
  obtain ⟨least, least0, half, below⟩ := nativeContour_ceilingFloor
    (fun j => min (join j) (1 / (4 * join j))) fun j => lt_min (positive j) (by have := positive j; positivity)
  refine ⟨least, least0, half, fun j => ⟨(below j).trans (min_le_left _ _), ?_⟩⟩
  have h := (below j).trans (min_le_right _ _)
  rw [le_div_iff₀ (by have := positive j; positivity)] at h
  linarith

/-- The selected common contour side weight also pays the positive
leading rows. Source: `02-flags.tex:602–619,659–697`;
`04-calculus.tex:60–77`. -/
theorem nativeContour_sideWeight (F : FlagSignature m k) (requested : ℝ) :
    ∃ weight : ℝ, 2 ≤ weight ∧ requested ≤ weight ∧
      ∀ r j, 0 < F.coefficient r j → 2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight := by
  classical
  let expense (p : Fin m × Fin m) :=
    2 + (∑ l, |F.coefficient p.1 l|) / F.coefficient p.1 p.2
  let costs : Finset ℝ := {2, requested} ∪ Finset.univ.image expense
  have present : costs.Nonempty := ⟨2, by simp [costs]⟩
  let weight := costs.max' present
  refine ⟨weight, Finset.le_max' costs _ (by simp [costs]), Finset.le_max' costs _ (by simp [costs]), ?_⟩
  intro r j positive
  exact Finset.le_max' costs (expense (r, j))
    (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(r,j), Finset.mem_univ _, rfl⟩)))

/-- The explicit start and numerical floor serve the actual native
contour. The common constant and buffer are independent of the test
member. The chosen side weight and the prescribed ceilings belong
to this request.
Source: `02-flags.tex:581–697`; `03-separation.tex:114–120`;
`04-calculus.tex:46–77`. -/
theorem preparedNativeContour_with_joins (m : ℕ) {C weight minimum sidePower requested : ℝ}
    (Cnonnegative : 0 ≤ C) (weightLarge : 2 ≤ weight) (weightRequest : requested ≤ weight)
    (minimumPositive : 0 < minimum) (minimumSmall : minimum ≤ 1 / 2)
    (sideLower : 2 ≤ sidePower) (sideUpper : sidePower ≤ 4) (polylog : ℕ)
    (ceiling ε : Fin m → ℝ) (joins : ∀ j, minimum ≤ ε j ∧ 4 * ε j * minimum ≤ 1) (below : ∀ j, ε j ≤ ceiling j)
    (same : ∀ j, ceiling j ≤ 1 / 2 → ε j = ceiling j) :
    ∃ floor : ℝ, ∀ {k : ℕ} {F : FlagSignature m k} {P : FreePath F} {D : BandDetermination P}
      {N : ℕ} {start : ℝ} (H : PathEstimates P (fun _ _ => D) N 4 start),
      H.constant ≤ C → H.polylogPower ≤ polylog →
      ∀ (S₀ S : ℝ), start ≤ S₀ → S₀ < S → P.start ≤ S →
      (∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
        2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight) →
      (∀ u, S₀ < u → H.error.value u ≤ 1 / 100) →
      (∀ u, S₀ < u → ∀ i, floor ≤ P.referenceLog i u) →
      (∀ u, S₀ < u → ∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
      (∀ u, S < u → ∀ i, 4 ≤ P.rate i u) →
      ∀ gap : VanishingModulus,
      (∀ u, S₀ < u → ∀ i j, i < j →
        2 * Real.exp (-(P.referenceLog i u - P.referenceLog j u)) *
          (1 + 4 * C * (P.referenceLog i u - P.referenceLog j u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ polylog) ≤ gap.value u) →
      (∀ u, S < u → (nativeContourError H.error (H.exceptional_error 8) gap).value u < 1 / 4) →
      ∃ V : ContourConstruction H requested sidePower ceiling,
        V.geometry.commonStart = S ∧ V.geometry.sideWeight = weight ∧ V.geometry.constant = C + 104 ∧
        V.geometry.error = nativeContourError H.error (H.exceptional_error 8) gap ∧
        V.geometry.epsilon = ε ∧
        V.geometry.jetOrder = N ∧ V.geometry.polylogPower = polylog ∧ V.geometry.bufferPower = 8 ∧
        (∀ sign (j : Fin m), j.val = 0 → ∀ u, S < u → (V.geometry.room sign j).lower u ≤ -(1 / (4 * P.rate j u))) ∧
        ∀ sign j z, z ∈ (V.geometry.room sign j).domain →
          Hilbert16.OneRateLayers.PathSupply.ChartLogRegion P j z := by
  obtain ⟨floor, serve⟩ := preparedContour_regime_of_logGapFloor m Cnonnegative
    (zero_lt_two.trans_le weightLarge) minimumPositive polylog
  refine ⟨floor, ?_⟩
  intro k F P D N start H const poly S₀ S S₀start cut pStart dominating angular nodes gaps
    speed gap gapBound error
  let T : Setup H := {
    C := C
    Pw := polylog
    w := weight
    K := sidePower
    ε := ε
    εmin := minimum
    S0 := S₀
    hC := const
    hP := poly
    hw := le_rfl
    hwt := weightLarge
    hK2 := sideLower
    hK4 := sideUpper
    hεmin := minimumPositive
    hεh := minimumSmall
    hε := joins
    hS0 := S₀start
    regime := fun u past => serve H u (S₀start.trans_lt past) (angular u past) (nodes u past) (gaps u past) }
  let E := nativeContourError H.error (H.exceptional_error 8) gap
  have control : ErrorControl T E := {
    angular := fun u _ => by
      change H.error.value u ≤ H.error.value u + (H.exceptional_error 8).value u + gap.value u
      linarith only [(H.exceptional_error 8).nonnegative u, gap.nonnegative u]
    exceptional := fun u _ => by
      change (H.exceptional_error 8).value u ≤ H.error.value u + (H.exceptional_error 8).value u + gap.value u
      linarith only [H.error.nonnegative u, gap.nonnegative u]
    ratio := fun u later i j ord => (gapBound u later i j ord).trans
      (le_add_of_nonneg_left (add_nonneg (H.error.nonnegative u) ((H.exceptional_error 8).nonnegative u))) }
  have ceilingBound (i : Fin m) : T.ε i ≤ ceiling i := below i
  have ceilingEq (i : Fin m) (small : ceiling i ≤ 1 / 2) : T.ε i = ceiling i := same i small
  let V := T.contour (preparedNative_bandCompatible H T.hS0) cut pStart dominating E control requested
    weightRequest ceiling ceilingBound ceilingEq
  have logRegion := preparedNative_contour_logRegion T cut pStart dominating E control requested
    weightRequest ceiling ceilingBound ceilingEq error speed
  refine ⟨V, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun sign j first u later => ?_, logRegion⟩
  · change C + 4 + 100 = C + 104
    ring
  · change frz (T.lowerF sign j) S u ≤ _
    rw [frz, max_eq_left later.le, Setup.lowerF, dif_pos first]
    have good := (T.good_bounds sign j (cut.trans later)).1
    have same : 1 / (4 * P.rate j u) = 1 / P.rate j u / 4 := by rw [mul_comm, ← div_div]
    rw [same]
    linarith only [good]

/-- The native contour whose joins are the ceilings, cut at one half.
Source: `02-flags.tex:581–697`; `03-separation.tex:114–120`; `04-calculus.tex:46–77`. -/
theorem preparedNativeContour_at_start (m : ℕ) {C weight minimum sidePower requested : ℝ}
    (Cnonnegative : 0 ≤ C) (weightLarge : 2 ≤ weight) (weightRequest : requested ≤ weight)
    (minimumPositive : 0 < minimum) (minimumSmall : minimum ≤ 1 / 2)
    (sideLower : 2 ≤ sidePower) (sideUpper : sidePower ≤ 4) (polylog : ℕ)
    (ceiling : Fin m → ℝ) (minimumLe : ∀ j, minimum ≤ ceiling j) :
    ∃ floor : ℝ, ∀ {k : ℕ} {F : FlagSignature m k} {P : FreePath F} {D : BandDetermination P}
      {N : ℕ} {start : ℝ} (H : PathEstimates P (fun _ _ => D) N 4 start),
      H.constant ≤ C → H.polylogPower ≤ polylog →
      ∀ (S₀ S : ℝ), start ≤ S₀ → S₀ < S → P.start ≤ S →
      (∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
        2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight) →
      (∀ u, S₀ < u → H.error.value u ≤ 1 / 100) →
      (∀ u, S₀ < u → ∀ i, floor ≤ P.referenceLog i u) →
      (∀ u, S₀ < u → ∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
      (∀ u, S < u → ∀ i, 4 ≤ P.rate i u) →
      ∀ gap : VanishingModulus,
      (∀ u, S₀ < u → ∀ i j, i < j →
        2 * Real.exp (-(P.referenceLog i u - P.referenceLog j u)) *
          (1 + 4 * C * (P.referenceLog i u - P.referenceLog j u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ polylog) ≤ gap.value u) →
      (∀ u, S < u → (nativeContourError H.error (H.exceptional_error 8) gap).value u < 1 / 4) →
      ∃ V : ContourConstruction H requested sidePower ceiling,
        V.geometry.commonStart = S ∧ V.geometry.sideWeight = weight ∧ V.geometry.constant = C + 104 ∧
        V.geometry.error = nativeContourError H.error (H.exceptional_error 8) gap ∧
        V.geometry.epsilon = (fun j => min (ceiling j) (1 / 2)) ∧
        V.geometry.jetOrder = N ∧ V.geometry.polylogPower = polylog ∧ V.geometry.bufferPower = 8 ∧
        (∀ sign (j : Fin m), j.val = 0 → ∀ u, S < u → (V.geometry.room sign j).lower u ≤ -(1 / (4 * P.rate j u))) ∧
        ∀ sign j z, z ∈ (V.geometry.room sign j).domain →
          Hilbert16.OneRateLayers.PathSupply.ChartLogRegion P j z :=
  preparedNativeContour_with_joins m Cnonnegative weightLarge weightRequest minimumPositive minimumSmall sideLower
    sideUpper polylog ceiling (fun j => min (ceiling j) (1 / 2))
    (fun j => ⟨le_min (minimumLe j) minimumSmall, join_of_half minimumPositive minimumSmall (min_le_right _ _)⟩)
    (fun _ => min_le_left _ _) fun _ => min_eq_left

#print axioms nativeContourError
#print axioms nativeContour_ceilingFloor
#print axioms nativeContour_sideWeight
#print axioms preparedNativeContour_with_joins
#print axioms preparedNativeContour_at_start

end Hilbert16.CleanRoom
