import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterCases
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisible
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationNormalization.LeadingNormalization
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The visible even sum on its selected lower chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.EliminationNormalization (exponentCoordinates_zero_eq)
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

namespace PreparedVisibleOutput

variable {X : PreparedEndpoint later source} {i : Fin (X.d + 1)}
  (out : PreparedVisibleOutput X i)

/-- The selected scalar reads the old numerical values on the same
clock as the exact hit. Source: `05-elimination.tex:627–633,751–766`. -/
theorem samples_eq (a : ℕ) :
    preparedSamples out.endpoint out.scalar a = preparedSamples X i (out.clock a) := by
  exact (out.pullback _ (out.endpoint.anchors.admissible a)).trans
    (congrArg (X.slots i).value (out.hit a))

/-- The selected normalized packet tends to its exponent-zero value at
those exact hits. Source: `04-calculus.tex:197–205`; `05-elimination.tex:631–633,751–755`. -/
theorem unit_tendsto :
    Tendsto (preparedSamples out.endpoint out.unit) atTop (𝓝 (out.germ out.endpoint.b)) := by
  let E := out.endpoint
  have packet := E.chain.ready.1.1.complex out.unit
  obtain ⟨L⟩ := limit_of_positive _ packet (E.chain.ready.2 out.unit)
  have cut := E.chain.ready.1.2.2.1 out.unit
  have read : EqOn (E.slots out.unit).value (E.slots out.unit).value (E.slots out.unit).core.realDomain :=
    fun _ _ => rfl
  have limits := Hilbert16.CleanRoom.OrdinaryPacketLimit.tendsto_of_frozen L cut read E.anchors.point id strictMono_id
    E.anchors.ordinary_converges (fun _ => rfl)
  have same := (L.zero_coefficient true).symm.trans (out.unit_coefficient true)
  have germ : ((fun t => (L.value t : ℂ)) : Germ (𝓝 E.b) ℂ) = (fun t => (out.germ t : ℂ)) :=
    congrArg Subtype.val same
  have base : L.value E.b = out.germ E.b :=
    Complex.ofReal_injective (Germ.coe_eq.mp germ).self_of_nhds
  rw [base] at limits
  exact limits

/-- On the lower chart the normalized visible packet is exactly the
selected even sum divided by the twice-powered monomial root.
Source: `05-elimination.tex:751–759`. -/
theorem unit_eq_center_quotient (l : ℕ) (hl : 0 < l)
    (x : Space (out.endpoint.n + out.endpoint.k)) (hx : x ∈ (out.endpoint.slots 0).core.realDomain) :
    (out.endpoint.slots out.unit).value x = (out.endpoint.slots out.scalar).value x /
      preparedCenterRoot (out.endpoint.slots 0) out.exponent l x ^ (2 * l) := by
  let μ := (out.endpoint.slots 0).monomial out.exponent x
  have pos : 0 < μ := Real.exp_pos _
  have root : preparedCenterRoot (out.endpoint.slots 0) out.exponent l x ^ (2 * l) = μ := by
    change (μ ^ (1 / (2 * (l : ℝ)))) ^ (2 * l) = μ
    rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity : 2 * (l : ℝ) ≠ 0), Real.rpow_one]
  rw [root, eq_div_iff pos.ne']
  exact (mul_comm _ _).trans (out.factor x hx).symm

/-- When the original samples tend to zero, the monomial of the visible
output has strict positive order. Source: `05-elimination.tex:737–755`. -/
theorem strict_exponent_of_tends_zero (zero : Tendsto (preparedSamples X i) atTop (𝓝 0)) :
    0 < out.exponent := by
  by_contra! h
  have eq := le_antisymm h out.nonnegative
  have same : preparedSamples out.endpoint out.unit = preparedSamples X i ∘ out.clock := by
    funext a
    have factor := out.factor _ (out.endpoint.anchors.admissible a)
    rw [eq] at factor
    simpa only [preparedSamples, Function.comp_apply, RealPacketField.monomial,
      exponentCoordinates_zero_eq, zero_mul, Finset.sum_const_zero, neg_zero, Real.exp_zero, one_mul] using
      ((out.samples_eq a).symm.trans factor).symm
  have limit := zero.comp out.strict.tendsto_atTop
  rw [← same] at limit
  exact out.nonzero (tendsto_nhds_unique out.unit_tendsto limit)

/-- Nonnegative selected samples give a positive numerical unit. Its
coefficients remain positive in the formal sense on both signs.
Source: `05-elimination.tex:737–739,751–755`. -/
theorem germ_pos_of_samples_nonneg (nonnegative : ∀ᶠ a in atTop, 0 ≤ preparedSamples X i a) :
    0 < out.germ out.endpoint.b := by
  refine lt_of_le_of_ne (ge_of_tendsto out.unit_tendsto ?_) (Ne.symm out.nonzero)
  filter_upwards [out.strict.tendsto_atTop.eventually nonnegative] with a ha
  change 0 ≤ (out.endpoint.slots out.unit).value (out.endpoint.anchors.point a)
  rw [out.unit_eq_center_quotient 1 Nat.one_pos _ (out.endpoint.anchors.admissible a)]
  exact div_nonneg (show 0 ≤ preparedSamples out.endpoint out.scalar a from
      (out.samples_eq a).symm ▸ ha) (pow_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) _)

end PreparedVisibleOutput

section SelectedCenter

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space 1}
  {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : PreparedChain later source free Y B}
  {equation sumSlot : Fin (d + 1)} {regular : Stage.Regular Y (fun _ : Fin 1 => equation)}

/-- Call the smaller-dimension visible assertion on the even sum slot of
the selected center graph. The selected floor belongs to these samples
and no physical hit of the upper chart is asserted on the graph itself.
Source: `05-elimination.tex:731–755`. -/
theorem prepared_visible_on_selected_center
    (step : PreparedRegularStep (@later m n k b)
      (Stage.system Y (fun _ : Fin 1 => equation) H.solverReady regular) Y B)
    (selected : ℕ → ℕ) (strict : StrictMono selected) (δ : NumericalWidth)
    (visible : Visible δ (fun a => (step.slots sumSlot).value (step.regime.point (selected a))))
    (lower : ∀ (X : PreparedEndpoint later source) (i : Fin (X.d + 1)) (δ : NumericalWidth),
      X.n ≤ n → Visible δ (preparedSamples X i) → Nonempty (PreparedVisibleOutput X i)) :
    let X := ((H.implicit (fun _ : Fin 1 => equation) H.solverReady regular step).subsequence
      selected strict).endpoint
    ∃ out : PreparedVisibleOutput X sumSlot, ∀ a, preparedSamples out.endpoint out.scalar a =
      (step.slots sumSlot).value (step.regime.point (selected (out.clock a))) := by
  dsimp only
  let X := ((H.implicit (fun _ : Fin 1 => equation) H.solverReady regular step).subsequence
    selected strict).endpoint
  obtain ⟨out⟩ := lower X sumSlot δ le_rfl visible
  exact ⟨out, out.samples_eq⟩

end SelectedCenter

namespace PreparedVisibleCenterCase

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space 1}
  {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : PreparedChain later source free Y B}
  {equation sumSlot : Fin (d + 1)} {l : ℕ} {regular : Stage.Regular Y (fun _ : Fin 1 => equation)}
  (center : PreparedVisibleCenterCase H equation sumSlot l regular)

/-- The lower input is the actual solved graph and the selected even-sum
clock. The transverse coordinate has already been set to zero there.
Source: `05-elimination.tex:731–748`. -/
def lowerEndpoint : PreparedEndpoint later source :=
  ((H.implicit (fun _ : Fin 1 => equation) H.solverReady regular center.step).subsequence
    center.selected center.strict).endpoint

/-- Apply the smaller-dimension visible assertion to the selected even
sum. The lower output keeps the same even-sum samples and the comparison
with the original transverse coordinate on its own strict clock.
Source: `05-elimination.tex:737–766`. -/
theorem lower_visible
    (lower : ∀ (X : PreparedEndpoint later source) (i : Fin (X.d + 1)) (δ : NumericalWidth),
      X.n ≤ n → Visible δ (preparedSamples X i) → Nonempty (PreparedVisibleOutput X i)) :
    ∃ out : PreparedVisibleOutput center.lowerEndpoint sumSlot,
      (∀ a, preparedSamples out.endpoint out.scalar a =
        (center.step.slots sumSlot).value (center.step.regime.point (center.selected (out.clock a)))) ∧
      (∀ a, |(Y equation).value (B.point (center.step.clock (center.selected (out.clock a))))| ^ (2*l) ≤
        center.K * |preparedSamples out.endpoint out.scalar a|) := by
  obtain ⟨out, samples⟩ := prepared_visible_on_selected_center (H := H) (sumSlot := sumSlot) center.step center.selected
    center.strict center.width center.visible lower
  refine ⟨out, samples, fun a => ?_⟩
  rw [samples, ← center.width_eq (out.clock a)]
  exact center.bounded (out.clock a)

end PreparedVisibleCenterCase

#print axioms PreparedVisibleOutput.samples_eq
#print axioms PreparedVisibleOutput.unit_tendsto
#print axioms PreparedVisibleOutput.unit_eq_center_quotient
#print axioms PreparedVisibleOutput.strict_exponent_of_tends_zero
#print axioms PreparedVisibleOutput.germ_pos_of_samples_nonneg
#print axioms prepared_visible_on_selected_center
#print axioms PreparedVisibleCenterCase.lower_visible

end Hilbert16.CleanRoom.Route
