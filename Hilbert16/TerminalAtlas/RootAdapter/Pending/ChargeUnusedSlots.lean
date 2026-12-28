import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableInstance
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PresentationIgnoredSlots
/-! # The charge presentations at a node which no clock uses

The proportional presentation has no exponent at such a node. The separated
presentation lists a ratio for every later node. The coefficient of a ratio is
zero when the clock does not use the node, so the value reads only arguments
without an exponent at the unused node.
Source: `08-mixed.tex:209–262,468–517`, `04-calculus.tex:1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}

/-- No clock uses the node, and neither does the logarithm row of a node of a clock.
Source: `05-elimination.tex:100–182`, `08-mixed.tex:1395–1408`. -/
structure MixedClocksUnusedAt (A : PrimitiveFlagMap (.mixed S C) D) (j : Fin m) : Prop where
  clock : ∀ c, clockCoefficients (A.clockExpression c) j = 0
  row : ∀ c l, clockCoefficients (A.clockExpression c) l ≠ 0 → F.coefficient l j = 0

namespace MixedClocksUnusedAt

variable {A : PrimitiveFlagMap (.mixed S C) D} {j : Fin m} (h : MixedClocksUnusedAt A j)
include h

omit h in
private theorem primary_coefficient (l : Fin m) :
    (mixedPrimary A).coefficient l = clockCoefficients (A.clockExpression 0) l := by
  rw [(mixed_first_clock_primary A).choose_spec]
  rfl

private theorem primary_row {l : Fin m} (used : (mixedPrimary A).coefficient l ≠ 0) : F.coefficient l j = 0 :=
  h.row 0 l (primary_coefficient l ▸ used)

private theorem lead_row : F.coefficient (mixedLeadNode A) j = 0 := h.primary_row (mixedLeadCoeff_pos A).ne'

/-- The leading node of the first clock is used. -/
theorem ne_lead : j ≠ mixedLeadNode A := by
  intro eq
  have zero := h.clock 0
  rw [← primary_coefficient j, eq] at zero
  exact (mixedLeadCoeff_pos A).ne' zero

/-- The proportional presentation has no exponent at the unused node.
Source: `08-mixed.tex:209–262`. -/
theorem comparable_exponent (ν : ℝ) (P : ℕ) (t : Fin (P + m + 2)) : mixedExponent A ν P t j = 0 := by
  classical
  have clock : (mixedPrimary A).coefficient j = 0 := (primary_coefficient j).trans (h.clock 0)
  have lead := h.lead_row
  unfold mixedExponent
  split_ifs with _ _ _ _ used <;> simp_all [MixedRatioUsed, h.primary_row]

private theorem detuning_row {l : Fin m} (used : mixedDetuningCoeff A c₀ l ≠ 0) : F.coefficient l j = 0 := by
  by_cases first : clockCoefficients (A.clockExpression 0) l = 0
  · refine h.row 1 l fun second => used ?_
    simp [mixedDetuningCoeff, first, second]
  · exact h.row 0 l first

omit h in
private theorem detuning_node (nonzero : mixedDetuningLeadCoeff A c₀ ≠ 0) :
    mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) ≠ 0 := by
  unfold mixedDetuningLeadCoeff leadValue at nonzero
  unfold mixedDetuningNode
  cases read : leadIndex (mixedDetuningCoeff A c₀) with
  | top => rw [read] at nonzero; exact (nonzero rfl).elim
  | coe i => rw [read] at nonzero; exact nonzero

variable {E : FlagChartExtension D} {Y : MixedChartData A E}

/-- The separated value reads only arguments without an exponent at the unused
node. Source: `08-mixed.tex:468–517`. -/
theorem separated_value (nonzero : mixedDetuningLeadCoeff A c₀ ≠ 0) (R : MixedComplexRecipe S)
    (ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (y y' : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (ordinary : y.2 = y'.2)
    (live : ∀ t, mixedSepExponent A c₀ ν Q dec t j = 0 → y.1 t = y'.1 t) :
    mixedSepChargeValue Y R c₀ ν Q enc y = mixedSepChargeValue Y R c₀ ν Q enc y' := by
  classical
  obtain ⟨u,w⟩ := y
  obtain ⟨u',w'⟩ := y'
  obtain rfl : w = w' := ordinary
  dsimp only at live
  have lead := h.lead_row
  have second : F.coefficient (mixedDetuningNode A c₀) j = 0 := h.detuning_row (detuning_node nonzero)
  have clock (s : Fin Q) : u ⟨s.val,by omega⟩ = u' ⟨s.val,by omega⟩ := by
    refine live _ ?_
    unfold mixedSepExponent
    rw [dite_eq_left s.isLt]
    split_ifs
    · exact lead
    · simp [mixedDetuningCoeff, h.clock, lead, second]
  have first : u ⟨Q,by omega⟩ = u' ⟨Q,by omega⟩ := by
    refine live _ ?_
    unfold mixedSepExponent
    rw [dite_eq_right (lt_irrefl Q), ite_eq_left rfl]
    exact lead
  have later : u ⟨Q + 1 + m,by omega⟩ = u' ⟨Q + 1 + m,by omega⟩ := by
    refine live _ ?_
    unfold mixedSepExponent
    rw [dite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega), ite_eq_left rfl]
    exact second
  have ratio (l : Fin m) (row : F.coefficient l j = 0) :
      u ⟨Q + 1 + l.val,by omega⟩ = u' ⟨Q + 1 + l.val,by omega⟩ := by
    refine live _ ?_
    unfold mixedSepExponent
    rw [dite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
    have node : (⟨Q + 1 + l.val - (Q + 1),by omega⟩ : Fin m) = l := Fin.ext (by simp)
    split_ifs
    · rw [Pi.sub_apply, node, lead, row, sub_zero]
    · exact lead
  have detuningRatio (l : Fin m) (row : F.coefficient l j = 0) :
      u ⟨Q + 2 + m + l.val,by omega⟩ = u' ⟨Q + 2 + m + l.val,by omega⟩ := by
    refine live _ ?_
    unfold mixedSepExponent
    rw [dite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
      ite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
    have node : (⟨Q + 2 + m + l.val - (Q + 2 + m),by omega⟩ : Fin m) = l := Fin.ext (by simp)
    split_ifs
    · rw [Pi.sub_apply, node, second, row, sub_zero]
    · exact lead
  have thetaL : mixedSepThetaL Y Q (u,w) = mixedSepThetaL Y Q (u',w) := by
    unfold mixedSepThetaL
    dsimp only
    rw [first]
    refine congrArg (· + _) (Finset.sum_congr rfl fun l _ => ?_)
    by_cases used : (mixedPrimary A).coefficient l = 0
    · simp [mixedRatioCoeff, used]
    · rw [ratio l (h.primary_row used)]
  have thetaH : mixedSepThetaH Y c₀ Q (u,w) = mixedSepThetaH Y c₀ Q (u',w) := by
    unfold mixedSepThetaH
    dsimp only
    rw [later]
    refine congrArg (· + _) (Finset.sum_congr rfl fun l _ => ?_)
    by_cases used : mixedDetuningCoeff A c₀ l = 0
    · simp [mixedDetuningRatioCoeff, used]
    · rw [detuningRatio l (h.detuning_row used)]
  have delta : mixedSepDelta Y c₀ Q (u,w) = mixedSepDelta Y c₀ Q (u',w) := by
    unfold mixedSepDelta
    rw [thetaL, thetaH]
    dsimp only
    rw [ratio _ second]
  have clockPart (B : ℚ) (μ : MixedMonomial) :
      mixedSepClockPart Y c₀ Q enc B μ (u,w) = mixedSepClockPart Y c₀ Q enc B μ (u',w) := by
    unfold mixedSepClockPart
    simp only [thetaL, thetaH, delta, first, clock]
  have zeroPart (μ : MixedMonomial) :
      mixedSepZeroClockPart Y c₀ Q μ (u,w) = mixedSepZeroClockPart Y c₀ Q μ (u',w) := by
    unfold mixedSepZeroClockPart
    simp only [thetaL, delta, first]
  unfold mixedSepChargeValue
  simp only [clockPart, zeroPart]

/-- A chart of proportional clocks reads no argument of an unused node.
Source: `08-mixed.tex:209–262`. -/
theorem proportional (X : MixedComparableChart G c₀ word A) (compatible : (mixedTreeSize G).Compatible C)
    (ν : ℝ) (hν : 0 ≤ ν) : ((X.toChargeChart compatible).pres ν hν).ValueUnusedAt j :=
  fun _ _ ordinary live => congrArg _
    (Prod.ext (funext fun t => live t (h.comparable_exponent ν _ t)) ordinary)

/-- A chart of separated clocks reads no argument of an unused node.
Source: `08-mixed.tex:468–517`. -/
theorem separated (X : MixedSeparatedChart G c₀ word A) (compatible : (mixedTreeSize G).Compatible C)
    (ν : ℝ) (hν : 0 ≤ ν) : ((X.toChargeChart compatible).pres ν hν).ValueUnusedAt j :=
  h.separated_value X.detuning_coeff _ ν _ (X.baseRooms.dec ν) _

end MixedClocksUnusedAt

#print axioms MixedClocksUnusedAt.proportional
#print axioms MixedClocksUnusedAt.separated

end Hilbert16.MixedLayers
