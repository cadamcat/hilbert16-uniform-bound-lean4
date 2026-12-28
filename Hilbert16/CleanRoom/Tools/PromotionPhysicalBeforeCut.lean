import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChosenUnit
import Hilbert16.CleanRoom.Tools.PromotionEventualUnit
import Hilbert16.CleanRoom.Tools.PromotionFinalMonomial
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCosts
import Hilbert16.CleanRoom.Tools.PromotionRetestedPrefix
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
import Hilbert16.CleanRoom.Tools.PromotionSuffixMonomial
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.FlagSequences.ExponentTransport
/-! # The unit of the corrected physical calculation before its cut

The exact hit on the local lift identifies the original scalar and
its old leading monomial eventually, using the retained input maps.
The prescribed promoted monomial has a nonzero signed ratio to the
same physical transverse value. Source: `05-elimination.tex:383–401,
627–635,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source}

namespace Segment

/-- The locally retained comparison at the input of the suffix
suffices on every admitted regime of its actual endpoint. -/
theorem physical_map_on_regimes (B : Segment X X U) (G : Segment X I₀ I) (V : Segment U I E)
    (hits : V.Hits) (maps : V.retention.AlongFree (fun x => G.input x = B.input (V.retention.project x))) :
    ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      G.input (V.atStart (W.point a)) = B.input (V.input (W.point a)) := by
  intro W
  filter_upwards [maps.on_earlier V.earlier W] with a ha
  have admitted := hits.inside (W.admissible a)
  have free : V.retention.FreeAdmitted (V.atStart (W.point a)) :=
    ((U.field.core.real_domain_product _).mp admitted).2
  exact (ha free).self_of_nhds

/-- Advancing the local start on its actual correction clock retains
the common earlier physical clock eventually. -/
theorem physical_clock_on_suffix (B : Segment X X U) (G : Segment X I₀ I) (V : Segment U I E)
    (clock : ∀ᶠ a in atTop, G.index a = B.index (V.clock a)) :
    ∀ᶠ a in atTop, (G.extend V.suffix).index a = (B.index ∘ V.index) a := by
  filter_upwards [(Endpoint.indexAt_strictMono V.earlier).tendsto_atTop.eventually clock] with a ha
  rw [G.extend_index,Function.comp_apply]
  exact ha

#print axioms physical_map_on_regimes
#print axioms physical_clock_on_suffix

end Segment

namespace InductionCases

variable (B : Segment X X U) (G : Segment X I₀ I) (V : Segment U I E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The local corrected hits already identify both factors of the
original normalized scalar on the common physical sequence. -/
theorem axis_unit_before_physical_cut (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (p : ℕ) (bh : B.Hits) (vh : V.Hits) (plain : B.Plain)
    (ins : V.retention.sameInsertion G.retention)
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (ν : Space E.m)
    (idx : ℕ → ℕ) (w : ℕ → ℝ) (clock : ∀ a, B.index (V.index a) = idx a)
    {c : ℝ} (hc : c ≠ 0)
    (lim : Tendsto (fun a => (X.samples i (idx a) / X.leadingSize i nz (idx a)) / w a^p) atTop (𝓝 c))
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / w a) atTop (𝓝 d))
    (j : Fin (E.d+1)) (slot : j.val = (V.retention.slot (B.outputSlot i bh.slots)).val)
    (ok : (E.history.packet (.mul (.base j) (.monomial (-((G.extend V.suffix).axisExponent i p nz ν))))).isSome)
    (positive : ((E.history.packet (.mul (.base j) (.monomial (-((G.extend V.suffix).axisExponent i p nz ν))))).get ok).Positive) : E.UnitAt j := by
  let C := G.extend V.suffix
  let oldSlot := B.outputSlot i bh.slots
  have same : j = V.outputSlot oldSlot vh.slots := Fin.ext slot
  have scalar : ∀ᶠ a in atTop, E.samples j a = X.samples i (idx a) := by
    refine Eventually.of_forall fun a => ?_
    change (E.slots j).value (E.anchors.point a) = (X.slots i).value (X.anchors.point (idx a))
    rw [same,vh.values oldSlot _ (E.anchors.admissible a),vh.exact_hit,bh.values i _ (U.anchors.admissible _),bh.exact_hit,clock]
  have position := (Segment.replay_positions B G V plain ins).1
  have current (a : ℕ) (i : Fin X.m) :
      E.field.scale (E.anchors.point a) (C.oldNode i) = X.field.scale (X.anchors.point (idx a)) i := by
    change E.field.scale (E.anchors.point a) ((G.extend V.suffix).oldNode i) = _
    rw [position,vh.current _ (E.anchors.admissible a),vh.exact_hit,
      bh.current _ (U.anchors.admissible _),bh.exact_hit,clock]
  let γ := exponentCoordinates X.m (X.firstExponent i nz)
  let old := OrderEmbedding.ofStrictMono C.oldNode (fun i j h => by
    change (C.retention.node i).val < (C.retention.node j).val
    exact C.retention.node.strictMono h)
  have factor : ∀ᶠ a in atTop, monomialValue E.field (C.axisExponent i p nz ν) (E.anchors.point a) =
      X.leadingSize i nz (idx a) * monomialValue E.field ν (E.anchors.point a)^p := by
    refine Eventually.of_forall fun a => ?_
    let x := E.anchors.point a
    have sum : (∑ j, (extendScaleCoefficient old γ + p • ν) j * E.field.scale x j) =
        (∑ j, γ j * X.field.scale (X.anchors.point (idx a)) j) +
          (p : ℝ) * (∑ j, ν j * E.field.scale x j) := by
      have term (j : Fin E.m) : (extendScaleCoefficient old γ + p • ν) j * E.field.scale x j =
          extendScaleCoefficient old γ j * E.field.scale x j + (p : ℝ) * (ν j * E.field.scale x j) := by
        change (extendScaleCoefficient old γ j + p • ν j) * E.field.scale x j = _
        rw [nsmul_eq_mul]
        ring
      simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,extendScaleCoefficient_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show old j = C.oldNode j from rfl,current]
    simp only [Endpoint.leadingSize,Function.comp_apply,RealPacketField.monomial,monomialValue]
    change Real.exp (-(∑ j, (extendScaleCoefficient old γ + p • ν) j * E.field.scale x j)) = _
    rw [sum,neg_add,Real.exp_add,show -((p : ℝ) * (∑ j, ν j * E.field.scale x j)) =
      (p : ℝ) * (-(∑ j, ν j * E.field.scale x j)) by ring,Real.exp_nat_mul]
  exact unit_of_axis_factorization calculus i p j (C.axisExponent i p nz ν) ν nz idx w hc lim
    scalar factor hd calibrated ok positive

#print axioms axis_unit_before_physical_cut

namespace PromotionCall

variable {origin : RootCertificate P A} (Q : PromotionCall origin)
  {U I₀ I E : Endpoint origin.prepared}
  (B : Segment Q.X Q.X U) (G : Segment Q.X I₀ I) (V : Segment U I E)

theorem unit_before_physical_cut (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) (bh : B.Hits) (vh : V.Hits) (plain : B.Plain)
    (ins : V.retention.sameInsertion G.retention)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (ν : Space E.m)
    (s : ℕ → ℕ) (hs : StrictMono s) (clock : ∀ a, B.index (V.index a) = Q.clock (s a))
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / Q.w (s a)) atTop (𝓝 d))
    (j : Fin (E.d+1)) (slot : j.val = (V.retention.slot (B.outputSlot Q.i bh.slots)).val)
    (ok : (E.history.packet (.mul (.base j) (.monomial (-(Q.prescribedExponent (G.extend V.suffix) nz ν))))).isSome)
    (positive : ((E.history.packet (.mul (.base j) (.monomial (-(Q.prescribedExponent (G.extend V.suffix) nz ν))))).get ok).Positive) : E.UnitAt j := by
  obtain ⟨nz₀,c,hc,lim⟩ := Q.original_signed_limit negligible
  have same : nz₀ = nz := Subsingleton.elim _ _
  subst nz₀
  exact axis_unit_before_physical_cut B G V Q.available.1 Q.i Q.r bh vh plain ins nz ν
    (Q.clock ∘ s) (Q.w ∘ s) clock hc (lim.comp hs.tendsto_atTop) hd calibrated j slot ok positive

#print axioms unit_before_physical_cut

end PromotionCall
end InductionCases
end Hilbert16.CleanRoom
