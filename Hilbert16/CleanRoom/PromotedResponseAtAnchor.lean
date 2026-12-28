import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerError
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.ThicknessResponseAtAnchor
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthDerivative
/-! # The transverse estimate at the independent promotion anchor

Before exact correction the selected center width is comparable to
the promoted width. Use the independent-input comparison for the
lower entries and the exact promotion identity for the last one.
Source: `05-elimination.tex:120–135,319–345,352–381,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' pw budget cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {sign : Bool}
  {proj : CommonInputs J I 1} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}
  {γ : Fin cnt → Space D.m}

theorem compared.promotion_response (calculus : Packages.FormulaPacketClosure source)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time
      R.ambientReferenceTransverse pw budget γ)
    (eq : R.PromotionEquation V.earlier sign) (hits : C.Hits) (le : 2 ≤ budget)
    {j : Fin (I.n + I.k)}
    (direct : ∀ᶠ i in atTop, 1 / 2 ≤ |fderiv ℝ (Real.log ∘ R.widthPower)
      (V.atStart (E.anchors.point i)) (Pi.single j 1)|) :
    ∀ᶠ i in atTop, ∀ v (u : ℝ),
      V.hitScale R.ambientReferenceTransverse i * |u| ≤ 4 *
        (‖fderiv ℝ (M.square i) (M.anchor i) v‖ +
        ‖M.tangent i (M.anchor i) v - u • (Pi.single j 1 : Space (I.n + I.k))‖) := by
  let x := V.atStart ∘ E.anchors.point
  let y := R.zeroHit ∘ time
  let w := V.hitScale R.ambientReferenceTransverse
  have aligned := row.final_anchor
  have estimate := row.inputs (order := 0) (accuracy := 2) le
  obtain ⟨retain, clock, strict, index, keep, _, _, lim, unit, _⟩ := row
  have pos := unit.mono fun _ h => h.1
  obtain ⟨q, lower, move⟩ := estimate.lower_error p keep aligned lim pos (by decide : 1 < 2)
  obtain ⟨fixed, near⟩ := zeroHit_near (R := R) (V := V) strict.tendsto_atTop index aligned
  have analytic := R.regular.derivative_segment calculus R.power_pos V.earlier.tracks_anchors
    (Eventually.of_forall fun i => V.earlier.inside _ (E.anchors.admissible i)) fixed near
    (by norm_num : (0 : ℝ) < 1 / 2)
  have onClock : w = R.referenceTransverse ∘ time := R.selected_scale V.earlier index
  filter_upwards [aligned, analytic, move 1 one_pos, pos, direct] with i ha hs hm hp hd v u
  have center := M.assemble_anchor_of_free i
    (R.start_free_of_tracking V retain clock hits p i (time i) (index i) ha)
  have inside : M.anchor i ∈ M.domain i := by
    change M.assemble i (M.anchor i) ∈ E.field.core.realDomain
    rw [center]
    exact E.anchors.admissible _
  obtain ⟨smooth, deriv, close⟩ := hs
  have base := R.zeroHit_dist lower (time i) (x i)
  have read : x i R.augmented.transverseIndex = R.widthPower (x i) * lateralSign sign :=
    eq _ (E.anchors.admissible i)
  rw [read] at base
  rw [one_mul, pow_one] at hm
  have signUnit : |lateralSign sign| = 1 := by cases sign <;> norm_num [lateralSign]
  have scale : w i ≤ 2 * |R.widthPower (x i)| := by
    refine thickness_factor_lower (a := lateralSign sign) (d := dist (y i) (x i))
      hp (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by rw [signUnit]; norm_num)
      (base.trans (max_le_max hm.le le_rfl)) ?_
    rw [show w i = R.referenceTransverse (time i) from congrFun onClock i, ← R.zeroHit_width]
    exact close
  refine eq.response retain inside ?_ ?_ ?_ v u
  · rw [center]
    exact smooth.differentiableAt
  · rw [center]
    exact deriv.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  · rw [center]
    exact direct_width_lower smooth.differentiableAt hp scale hd

#print axioms compared.promotion_response

end Hilbert16.CleanRoom.LiftRequest
