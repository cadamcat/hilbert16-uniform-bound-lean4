import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.Normalization.ValueEqOfRegime
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteNormalization
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The initial order of a prepared scalar at zero anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

namespace PreparedState.Reading

/-- The selected result is zero on its own regime if the formula is
zero on the old reference sequence. Source: `04-calculus.tex:223–241`;
`05-elimination.tex:35–48,60–67`. -/
theorem limit_center_zero {v : Space (n + k) → ℝ} {ready : PreparedRawReady LaterWords Y}
    (read : (PreparedState.initial (A := B) ready).Reading v)
    (L : OrdinaryPacketLimit (read.next.fields read.slot))
    (zero : ∀ a, v (B.point a) = 0) : L.value b = 0 := by
  obtain ⟨N, R, point⟩ :=
    Hilbert16.EliminationCharts.packetRestriction_regime_tail_exists read.restriction B (PacketRequest.nonempty m n k b).some
  have values (a : ℕ) : (read.next.fields read.slot).value (R.point a) = 0 := by
    rw [read.value_on_result (R.admissible a), point]
    exact zero _
  apply L.value_eq_of_regime R
  rw [show (fun a => (read.next.fields read.slot).value (R.point a)) = fun _ => 0 from funext values]
  exact tendsto_const_nhds

end PreparedState.Reading

/-- The first directional order of a scalar vanishing at the anchors
is computed from its actual prepared normalization and ordinary
limit. Source: `04-calculus.tex:223–264,561–586`; `05-elimination.tex:687–718`. -/
theorem PreparedFormulaFormation.first_term_at_zeros (laws : PreparedFormulaFormation LaterWords Y B)
    (ready : PreparedRawReady LaterWords Y) (i : Fin (d + 1))
    (nonzero : ¬ (Y i).core.tree.array.IsZero) (zeros : ∀ a, (Y i).value (B.point a) = 0) :
    ∃ (r : ℕ) (g : Space n → ℝ) (analytic : AnalyticAt ℝ g b),
      0 < r ∧
      (∀ sign, ((Y i).core.tree.array sign).coeff (first_paired_exponent _ nonzero).choose =
        realCoefficientGerm g analytic) ∧
      (∀ p < r, ∀ v, iteratedFDeriv ℝ p g b (fun _ => v) = 0) ∧
      ∃ v, iteratedFDeriv ℝ r g b (fun _ => v) ≠ 0 := by
  let ν := (first_paired_exponent (Y i).core nonzero).choose
  have first : FirstPairedExponent (Y i).core ν := (first_paired_exponent _ nonzero).choose_spec
  obtain ⟨read, positive, coefficient⟩ := laws.leading_shift ready i ν first
  obtain ⟨L⟩ := read.ordinary_limit positive
  have both (sign : Bool) : ((Y i).core.tree.array sign).coeff ν =
      realCoefficientGerm L.value L.analytic_at :=
    (coefficient sign).symm.trans (L.zero_coefficient sign)
  obtain ⟨sign, hsign⟩ := first.1
  have germ : realCoefficientGerm L.value L.analytic_at ≠ 0 := fun h => hsign ((both sign).trans h)
  have center : L.value b = 0 := read.limit_center_zero L (fun a => by
    simp [value, PacketFormula.eval, zeros a])
  obtain ⟨j, v, _, lower, top⟩ := first_direction L.analytic_at germ center
  exact ⟨j + 1, L.value, L.analytic_at, Nat.succ_pos _, both,
    fun p hp => lower p (Nat.le_of_lt_succ hp), v, top⟩

#print axioms PreparedState.Reading.limit_center_zero
#print axioms PreparedFormulaFormation.first_term_at_zeros

end Hilbert16.CleanRoom.PacketFormula
