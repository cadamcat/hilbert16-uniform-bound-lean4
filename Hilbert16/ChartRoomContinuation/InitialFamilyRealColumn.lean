import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedGapFractions
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedRealJets
import Hilbert16.ChartRoomContinuation.InitialRelativeGapSupply
import Hilbert16.ChartRoomContinuation.InitialSaturatedCapTransfer
import Hilbert16.ChartRoomContinuation.InitialSecondRateSmall
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.PackageProofs.RetainedContours.Construction.Exponential
/-! # Common real estimates on the selected chart columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.PackageProofs.RetainedContours

/-- The real data consumed by the chart's vertical induction at a
forward column. The floor, jet bound and small modulus are common. -/
structure InitialChartRealColumn {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (u B floor : ℝ) (p N : ℕ) (fraction : Fin m → ℝ)
    (error : VanishingModulus) : Prop where
  node : ∀ j, floor ≤ P.referenceLog j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
    JetsAt N B p (P.referenceLog j) u
  gap : ∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u ∧
    (P.referenceLog i u - P.referenceLog j u) / 2 ≤ P.rate i u - P.rate j u ∧
    JetsAt N B p (fun v => P.referenceLog i v - P.referenceLog j v) u
  relative : ∀ (i : Fin m) (h : i.val + 1 < m), let j : Fin m := ⟨i.val + 1, h⟩
    (P.rate i u - P.rate j u) / (P.referenceLog i u - P.referenceLog j u) ≤ 2 * P.rate j u
  mixed : ∀ (i : Fin m) (h : i.val + 1 < m), let j : Fin m := ⟨i.val + 1, h⟩
    ((i ∈ Set.range F.freeNode ∧ j ∉ Set.range F.freeNode) ∨
      (i ∉ Set.range F.freeNode ∧ j ∈ Set.range F.freeNode)) →
    fraction i * P.referenceLog i u ≤ P.referenceLog i u - P.referenceLog j u
  expFloor : ∀ j, Real.exp u ≤ P.referenceLog j u
  clock : ∀ j, u - P.anchor ≤ P.referenceLog j u
  second : ∀ j, |deriv (P.rate j) u| ≤ error.value u * (P.rate j u) ^ 2
  secondAtMost : error.value u ≤ 1 / 16

/-- The family conditions furnish the real jet, relative rate and mixed
gap estimates with constants fixed before any selected path or column.
Source: `02-flags.tex:338–424,429–501` and `04-calculus.tex:46–57,795–817`. -/
theorem initialFamily_chart_real_column_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    {θ M : ℝ} (θPositive : 0 < θ) (angles : ∀ i j, θ ≤ (A.test i).geometry.epsilon j)
    (backgroundCap : 0 ≤ M) (N : ℕ) (two : 2 ≤ N)
    (order : ∀ i, N ≤ (A.test i).geometry.jetOrder) :
    ∃ (B : ℝ) (p : ℕ) (fraction : Fin m → ℝ) (ω : VanishingModulus), 1 ≤ B ∧
      (∀ j, 0 < fraction j ∧ fraction j ≤ 1) ∧
      ∀ requestedFloor : ℝ, ∃ U : ℝ, ∀ (i : ι) (P : FreePath F) (u : ℝ),
        U ≤ u → P.start < u → (A.test i).workingAnchor - R.backstep < u →
        P.freeLog = (A.test i).path.freeLog → P.anchor = (A.test i).path.anchor →
        FollowsFreeRules P →
        (∀ l r, r ≤ N → |iteratedDeriv r (fun v => P.referenceBackground v l) u| ≤ M) →
        InitialChartRealColumn P u B (max 16 requestedFloor) p N fraction ω := by
  have positiveOrder : 1 ≤ N := (by decide : 1 ≤ 2).trans two
  obtain ⟨B, p, BOne, jets⟩ :=
    initialFamily_mixed_real_jets_exists A saturated θPositive angles backgroundCap N positiveOrder order
  have cap : 0 ≤ B := zero_le_one.trans BOne
  obtain ⟨ω, second⟩ := initialSecondRateSmall_exists cap p N two
  obtain ⟨limitU, small⟩ := eventually_atTop.mp
    (ω.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)))
  obtain ⟨mixedFloor, mixedU, fraction, positive, mixed⟩ :=
    initialFamily_mixed_gap_fractions_exists A saturated M backgroundCap
  obtain ⟨relativeFloor, tolerance, tolerancePositive, relative⟩ :=
    initialPath_relative_gaps_exists V M B backgroundCap cap p
  obtain ⟨capU, capControl⟩ := initialFamily_cap_transfer_exists A saturated tolerance tolerancePositive
  let clockCap := max 1 A.anchorFloor
  obtain ⟨clockU, clockBound⟩ := eventually_atTop.mp
    (Hilbert16.PackageProofs.RetainedContours.eventually_poly_le_exp clockCap 1)
  refine ⟨B, p, fraction, ω, BOne, positive, ?_⟩
  intro requestedFloor
  let floor := max 16 requestedFloor
  let target := max floor (max mixedFloor relativeFloor)
  obtain ⟨jetU, jet⟩ := jets target
  let U := max jetU (max mixedU (max capU (max limitU (max clockU 0))))
  have floorLe : floor ≤ target := le_max_left _ _
  have mixedLe : mixedFloor ≤ target := (le_max_left _ _).trans (le_max_right _ _)
  have relativeLe : relativeFloor ≤ target := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U, ?_⟩
  intro i P u late pathLate oldCut same anchor rules bg
  obtain ⟨node, gap⟩ := jet i P u ((le_max_left _ _).trans late) pathLate oldCut same rules bg
  have mixedLate : mixedU ≤ u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans late)
  have capLate : capU ≤ u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans late))
  have tail : max limitU (max clockU 0) ≤ u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans late))
  have limitLate : limitU ≤ u := (le_max_left _ _).trans tail
  have clockLate : clockU ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans tail)
  have uPositive : 0 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans tail)
  have ref (j : Fin m) : target ≤ P.referenceLog j u := (le_max_right _ _).trans (node j).1
  have positiveGap (i j : Fin m) (ij : i < j) : target ≤ P.referenceLog i u - P.referenceLog j u :=
    (le_max_right _ _).trans (gap i j ij).1
  have floorSixteen : 16 ≤ floor := le_max_left _ _
  have fOne (j : Fin m) : 1 ≤ P.referenceLog j u :=
    (by norm_num : (1 : ℝ) ≤ 16).trans (floorSixteen.trans (floorLe.trans (ref j)))
  have gOne (i j : Fin m) (ij : i < j) : 1 ≤ P.referenceLog i u - P.referenceLog j u :=
    (by norm_num : (1 : ℝ) ≤ 16).trans (floorSixteen.trans (floorLe.trans (positiveGap i j ij)))
  have ordered (i j : Fin m) (ij : i ≤ j) : P.rate j u ≤ P.rate i u := by
    rcases ij.eq_or_lt with same | strict
    · simp [same]
    · linarith only [gOne i j strict, (gap i j strict).2.1]
  have rateOne (j : Fin m) : 1 ≤ P.rate j u := by
    linarith only [floorSixteen.trans (floorLe.trans (ref j)), (node j).2.1]
  have rateUpper (j : Fin m) :
      |P.rate j u| ≤ B * P.referenceLog j u * plog p (P.referenceLog j u) := by
    have h := (node j).2.2 1 (by decide) positiveOrder
    rw [iteratedDeriv_one] at h
    exact h
  have referenceExp (j : Fin m) : Real.exp u ≤ P.referenceLog j u := by
    have last : j ≤ P.smallestNode := by
      rw [Fin.le_def]
      have size := j.isLt
      have smallest := P.smallest_last
      omega
    rw [← P.smallest_log u pathLate]
    rcases last.eq_or_lt with same | strict
    · rw [same]
    · linarith only [gOne j P.smallestNode strict]
  have clock (j : Fin m) : u - P.anchor ≤ P.referenceLog j u := by
    have anchorBound : -P.anchor ≤ clockCap := by
      rw [anchor]
      have lower := A.anchor_floor i
      have upper : A.anchorFloor ≤ clockCap := le_max_right _ _
      change -A.anchorFloor ≤ (A.test i).path.anchor at lower
      linarith only [lower, upper]
    calc
      _ ≤ clockCap * u + clockCap := by
        have h := le_mul_of_one_le_left uPositive (show 1 ≤ clockCap from le_max_left _ _)
        linarith only [h, anchorBound]
      _ = clockCap * (1 + u) ^ 1 := by rw [pow_one]; ring
      _ ≤ Real.exp u := clockBound u clockLate
      _ ≤ _ := referenceExp j
  have bgValue (j : Fin m) : |P.referenceBackground u j| ≤ M := by
    simpa only [iteratedDeriv_zero] using bg j 0 (Nat.zero_le _)
  have bgRate (j : Fin m) : |deriv (fun v => P.referenceBackground v j) u| ≤ M := by
    simpa only [iteratedDeriv_one] using bg j 1 positiveOrder
  refine {
    node := fun j => ⟨floorLe.trans (ref j), (node j).2⟩
    gap := fun j l jl => ⟨floorLe.trans (positiveGap j l jl), (gap j l jl).2⟩
    relative := relative P rules u pathLate (fun j => ⟨relativeLe.trans (ref j), fOne j⟩)
      (fun j l jl => relativeLe.trans (positiveGap j l jl)) bgValue bgRate
      (fun j => ⟨rateOne j, (node j).2.1, rateUpper j⟩) ordered clock
      (capControl i P u capLate pathLate oldCut same)
    mixed := mixed i P u mixedLate pathLate oldCut same rules (fun j => mixedLe.trans (ref j))
      (fun j l jl => mixedLe.trans (positiveGap j l jl)) (fun j => (node j).2.1) ordered bgValue bgRate
    expFloor := referenceExp
    clock := clock
    second := fun j => second P u j pathLate (fun l jl => by linarith only [gOne j l jl])
      (fOne j) (node j).2.1 (node j).2.2
    secondAtMost := (small u limitLate).le }

#print axioms initialFamily_chart_real_column_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
