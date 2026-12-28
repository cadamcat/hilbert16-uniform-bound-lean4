import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.PromotionAxisUniform
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChosenUnit
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryNormalization
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryTaylorRead
import Hilbert16.CleanRoom.Tools.PromotionRetestedPrefix
import Hilbert16.CleanRoom.Tools.PromotionSuffixMonomial
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionCofinalReplay
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The positive promoted quotient in the physical calculation

The regular physical prefix reads the same original scalar and
flag scales on the actual ordinary comparisons of the lift. The
common Taylor bound thus justifies the positive quotient by the
retained leading monomial and the prescribed promoted monomial.
Source: `05-elimination.tex:439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y U I₀ I J D E K : Endpoint source} {z : Fin Y.n}
  {C : Segment K J D} {L : Layout C e r}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The uniform directional bound from the actual ordinary inputs
establishes positivity on the completed ambient field list before
its anchors are corrected. The cofinal real map comparison of the
retested physical prefix suffices on these ordinary continuations. -/
theorem positive_of_ordinary_axis_bound
    (calculus : Packages.FormulaPacketClosure source) (R : LiftRequest U I L)
    (i : Fin (X.d+1)) (p : ℕ)
    (axisH : axis X i p Y z) (prior : Y.Earlier U)
    (B : Segment X X U) (plain : B.Plain) (hits : B.Hits)
    (G : Segment X I₀ I) (V : Segment U I E) (retain : V.retention = R.retention)
    (literal : R.retention.LiteralStart R.clock)
    (ins : V.retention.sameInsertion G.retention) (reads : V.InitialReadings)
    (maps : V.retention.AlongFree (fun x => G.input x = B.input (V.retention.project x)))
    {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c q ξ)
    (bound : ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop,
        |(Y.slots (Fin.last Y.d)).value (Y.inputAt U prior (V.input (E.inputAt Z tail (Z.anchors.point a))))| ≤
          K * (R.currentPower (V.earlier.trans tail) a)^p) :
    ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (j : Fin (E.d+1)), j.val = i.val ∧
      ∃ ok : (E.history.packet (.mul (.base j) (.monomial
        (-((G.extend V.suffix).axisExponent i p nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)))))).isSome,
        ((E.history.packet (.mul (.base j) (.monomial
          (-((G.extend V.suffix).axisExponent i p nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)))))).get ok).Positive := by
  let W := G.extend V.suffix
  obtain ⟨nz,factor⟩ := axis_factor_on_chart axisH
  let j := V.outputSlot (B.outputSlot i hits.slots) (V.retention.d_le.trans V.earlier.d_le)
  have name : j.val = i.val := by
    change (V.retention.slot (B.outputSlot i hits.slots)).val = i.val
    rw [retain,R.retention.slot_eq_cast literal.count,Fin.val_cast,Segment.outputSlot,plain.1]
    rfl
  refine ⟨nz,j,name,?_⟩
  have positions := Segment.replay_positions B G V plain ins
  have comparison (Z : Endpoint source) (tail : E.Earlier Z) :
      ∀ᶠ a in atTop,
        W.input (E.inputAt Z tail (Z.anchors.point a)) = B.input (V.input (E.inputAt Z tail (Z.anchors.point a))) := by
    filter_upwards [maps.on_earlier (V.earlier.trans tail) Z.anchors] with a ha
    let x := E.inputAt Z tail (Z.anchors.point a)
    have hx := tail.inside _ (Z.anchors.admissible a)
    have admitted := (reads _ hx).1
    have free : V.retention.FreeAdmitted (I.inputAt Z (V.earlier.trans tail) (Z.anchors.point a)) := by
      rw [Endpoint.inputAt_trans,Function.comp_apply]
      exact ((U.field.core.real_domain_product _).mp admitted).2
    have eq := (ha free).self_of_nhds
    rw [Segment.extend_input,Function.comp_apply]
    rw [Endpoint.inputAt_trans,Function.comp_apply] at eq
    exact eq
  have current (Z : Endpoint source) (tail : E.Earlier Z) (_ : tail.fixedFree) :
      ∀ᶠ a in atTop, ∀ i,
        let x := E.inputAt Z tail (Z.anchors.point a)
        E.field.scale x (W.oldNode i) = X.field.scale (W.input x) i := by
    filter_upwards [comparison Z tail] with a ha i
    let x := E.inputAt Z tail (Z.anchors.point a)
    have hx := tail.inside _ (Z.anchors.admissible a)
    obtain ⟨h,scale⟩ := V.earlier.current
    have read := scale x hx (V.oldNode (B.oldNode i))
    change I.field.scale (V.atStart x) (Fin.cast h (V.oldNode (B.oldNode i))) = _ at read
    change I.field.scale (V.atStart x) (V.retention.node (B.oldNode i)) = _ at read
    change E.field.scale x (W.oldNode i) = X.field.scale (W.input x) i
    rw [positions.1,← read,(reads _ hx).2.1,ha,hits.current _ (reads _ hx).1]
  obtain ⟨K,hK,normBound⟩ := bound
  have taylor (Z : Endpoint source) (tail : E.Earlier Z) (fixed : tail.fixedFree) :
      ∀ᶠ a in atTop,
        let x := E.inputAt Z tail (Z.anchors.point a)
        |(E.slots j).value x| ≤ K * monomialValue X.field (exponentCoordinates X.m (X.firstExponent i nz))
          (W.input x) * (R.currentPower (V.earlier.trans tail) a)^p := by
    filter_upwards [normBound Z tail fixed,comparison Z tail] with a hb ha
    let x := E.inputAt Z tail (Z.anchors.point a)
    have hx := tail.inside _ (Z.anchors.admissible a)
    have adm := (reads _ hx).1
    let s := B.outputSlot i hits.slots
    have slot := V.earlier.slot (V.retention.slot s) j rfl x hx
    change (E.slots j).value x = (I.slots (V.retention.slot s)).value (V.atStart x) at slot
    rw [(reads x hx).2.2 s] at slot
    have scalar := hits.values i (V.input x) adm
    change (U.slots s).value (V.input x) = _ at scalar
    rw [scalar] at slot
    have arg := factor (Y.inputAt U prior (V.input x)) (prior.inside _ adm)
    have map : X.inputAt Y axisH.1 (Y.inputAt U prior (V.input x)) = B.input (V.input x) := by
      exact (congrFun (Endpoint.inputAt_trans axisH.1 prior) (V.input x)).symm.trans
        (congrFun plain.input (V.input x)).symm
    change W.input x = B.input (V.input x) at ha
    rw [map,← ha] at arg
    rw [← ha] at slot
    change |(E.slots j).value x| ≤ K * monomialValue X.field
      (exponentCoordinates X.m (X.firstExponent i nz)) (W.input x) *
      (R.currentPower (V.earlier.trans tail) a)^p
    have monPos : 0 < monomialValue X.field
        (exponentCoordinates X.m (X.firstExponent i nz)) (W.input x) := Real.exp_pos _
    rw [slot,arg,abs_mul,abs_of_pos monPos]
    change |(Y.slots (Fin.last Y.d)).value (Y.inputAt U prior (V.input x))| ≤ _ at hb
    calc
      _ ≤ monomialValue X.field _ (W.input x) * (K * (R.currentPower (V.earlier.trans tail) a)^p) :=
        mul_le_mul_of_nonneg_left hb monPos.le
      _ = _ := by ring
  obtain ⟨M,hM,uniform⟩ := axis_normalization_of_suffix_taylor calculus R W i p current j V.earlier V.sameFlag nz mode K hK taylor
  exact E.positive_normalization_of_suffix_bound calculus j
    (W.axisExponent i p nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)) M hM uniform

#print axioms positive_of_ordinary_axis_bound

namespace PromotionCall

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin) {Y U I₀ I J D E K : Endpoint origin.prepared}
  {z : Fin Y.n} {C : Segment K J D} {L : Layout C e r} (R : LiftRequest U I L)

theorem positive_from_ordinary_direction
    (axisH : axis Q.X Q.i Q.r Y z) (prior : Y.Earlier U)
    (B : Segment Q.X Q.X U) (plain : B.Plain) (hits : B.Hits)
    (G : Segment Q.X I₀ I) (V : Segment U I E) (retain : V.retention = R.retention)
    (literal : R.retention.LiteralStart R.clock)
    (ins : V.retention.sameInsertion G.retention) (reads : V.InitialReadings)
    (maps : V.retention.AlongFree (fun x => G.input x = B.input (V.retention.project x)))
    {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c q ξ)
    (bound : ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint origin.prepared) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop,
        |(Y.slots (Fin.last Y.d)).value (Y.inputAt U prior (V.input (E.inputAt Z tail (Z.anchors.point a))))| ≤
          K * (R.currentPower (V.earlier.trans tail) a)^Q.r) :
    ∃ (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (j : Fin (E.d+1)), j.val = Q.i.val ∧
      ∃ ok : (E.history.packet (.mul (.base j) (.monomial
        (-(Q.prescribedExponent (G.extend V.suffix) nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)))))).isSome,
        ((E.history.packet (.mul (.base j) (.monomial
          (-(Q.prescribedExponent (G.extend V.suffix) nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)))))).get ok).Positive := by
  exact positive_of_ordinary_axis_bound Q.available.1 R Q.i Q.r axisH prior B plain hits G V retain literal ins reads maps mode bound

#print axioms positive_from_ordinary_direction

end PromotionCall
end Hilbert16.CleanRoom.InductionCases
