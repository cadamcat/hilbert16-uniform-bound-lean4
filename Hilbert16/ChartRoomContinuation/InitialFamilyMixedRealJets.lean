import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedGapJets
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedLogFloors
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedRealRates
import Hilbert16.FlagPaths.RealCalc
/-! # Common real rates and jets before choosing the contour floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The jet constant and exponent of a selected family can be fixed before
the logarithm floor required for contour construction. The floor affects
only the common real threshold. Source: `02-flags.tex:366–387,409–492,581–630`
and `04-calculus.tex:46–57,795–817`. -/
theorem initialFamily_mixed_real_jets_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    {θ M : ℝ} (θPositive : 0 < θ) (angles : ∀ i j, θ ≤ (A.test i).geometry.epsilon j)
    (backgroundCap : 0 ≤ M) (N : ℕ) (positiveOrder : 1 ≤ N)
    (order : ∀ i, N ≤ (A.test i).geometry.jetOrder) :
    ∃ (B : ℝ) (p : ℕ), 1 ≤ B ∧ ∀ target : ℝ, ∃ U : ℝ,
      ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u →
        P.start < u → (A.test i).workingAnchor - R.backstep < u →
        P.freeLog = (A.test i).path.freeLog → FollowsFreeRules P →
        (∀ j a, a ≤ N → |iteratedDeriv a (fun v => P.referenceBackground v j) u| ≤ M) →
        (∀ j, max 2 target ≤ P.referenceLog j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
          JetsAt N B p (P.referenceLog j) u) ∧
        ∀ j l, j < l → max 2 target ≤ P.referenceLog j u - P.referenceLog l u ∧
          (P.referenceLog j u - P.referenceLog l u) / 2 ≤ P.rate j u - P.rate l u ∧
          JetsAt N B p (fun v => P.referenceLog j v - P.referenceLog l v) u := by
  obtain ⟨B, rateStart, p, positive, real⟩ :=
    initialFamily_mixed_real_rates_exists A saturated θPositive angles backgroundCap N positiveOrder order 2
  obtain ⟨C, gapFloor, gapStart, q, _, gapJets⟩ :=
    initialFamily_mixed_gap_jets_exists A saturated positive.le backgroundCap p N positiveOrder order
  let bound := max 1 (max B C)
  let power := max p q
  have boundB : B ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have boundC : C ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨bound, power, le_max_left _ _, ?_⟩
  intro target
  let L := max (max 2 target) gapFloor
  obtain ⟨start, floors⟩ :=
    initialFamily_mixed_log_floors_exists A saturated θPositive angles backgroundCap L
  let U := max rateStart (max gapStart start)
  refine ⟨U, ?_⟩
  intro i P u late past cut same rules bg
  have startLe : start ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans late)
  have gapStartLe : gapStart ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans late)
  have rateStartLe : rateStart ≤ u := (le_max_left _ _).trans late
  have bgValue (j : Fin m) : |P.referenceBackground u j| ≤ M := by
    simpa only [iteratedDeriv_zero] using bg j 0 (Nat.zero_le _)
  have logs := floors i P u startLe past cut same rules bgValue
  obtain ⟨node, gap⟩ := real i P u rateStartLe past cut same rules bg
  have gapJet := gapJets i P u gapStartLe past cut same rules
    (fun j => ⟨(le_max_right _ _).trans (logs.1 j), (node j).2⟩)
    (fun j l lt => ⟨(le_max_right _ _).trans (logs.2 j l lt), (gap j l lt).2⟩) bg
  refine ⟨?_, ?_⟩
  · intro j
    have large := (le_max_left _ _).trans (logs.1 j)
    have one : 1 ≤ P.referenceLog j u := (by norm_num : (1 : ℝ) ≤ 2).trans
      ((le_max_left _ _).trans large)
    exact ⟨large, (node j).2.1, (node j).2.2.mono boundB (le_max_left _ _) one⟩
  · intro j l lt
    have large := (le_max_left _ _).trans (logs.2 j l lt)
    have one : 1 ≤ P.referenceLog j u - P.referenceLog l u := (by norm_num : (1 : ℝ) ≤ 2).trans
      ((le_max_left _ _).trans large)
    exact ⟨large, (gap j l lt).2, (gapJet j l lt).mono boundC (le_max_right _ _) one⟩

#print axioms initialFamily_mixed_real_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
