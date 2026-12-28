import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.OrderOneCoordinate
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.VisibleNormalization
import Hilbert16.CleanRoom.Tools.VisibleOrderOne
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Promotion of the actual regular order-one coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The remaining direct promotion is made on the actual regular
coordinate, with the original normalized scalar read on its room
and all reference values taken at exact hits of the completed prefix.
The sign selection is made on this very coordinate sequence.
Source: `05-elimination.tex:100–175,627–635,710–729`,
`04-calculus.tex:1107–1144`. -/
def PromoteSimpleCoordinate (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i δ, Visible δ (X.samples i) →
    ∀ (Y W : Endpoint origin.prepared) z (C : Segment X X W),
      axis X i 1 Y z → Y.b = 0 → OrderOneTrace (Y := Y) C → C.Plain →
      ∀ (hits : C.Hits) (l : ℕ) (dim : W.n = l+1)
        (nz : ¬ (X.slots i).core.tree.array.IsZero),
        W.n = X.n → W.b = 0 → (∀ c ∈ C.changes, c.Structural) →
        (∀ x ∈ W.field.core.realDomain,
          X.history.value (X.division i nz) (C.input x) =
            x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) →
        let values := fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))
        Tendsto values atTop (𝓝 0) →
        ∀ (s : ℕ → ℕ) (hs : StrictMono s) (sign : Bool),
          (∀ a, 0 < lateralSign sign * values (s a)) →
          Visible (alongFloor (alongFloor δ C.index hits.strict) s hs) (values ∘ s) →
          VisibleOutput X i

/-- Every visible original scalar has a visible regular transverse
coordinate on any selected exact normalized chart. -/
theorem simple_coordinate_visible (calculus : Packages.FormulaPacketClosure source)
    {X W : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (seen : Visible δ (X.samples i)) (C : Segment X X W) (hits : C.Hits)
    (l : ℕ) (dim : W.n = l+1) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (read : ∀ x ∈ W.field.core.realDomain,
      X.history.value (X.division i nz) (C.input x) =
        x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) :
    Visible (alongFloor δ C.index hits.strict)
      (fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) := by
  obtain ⟨ok,pos,can,lim,coefficient,actual⟩ := X.leading_normalization calculus i nz
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have bound : ∀ᶠ a in atTop, |X.samples i a| ≤ |normalizedSamples X i nz a| := by
    filter_upwards [PacketFormula.result_tail X.slots X.anchors res,
      monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)] with a ha hb
    have fact : X.samples i a = X.leadingSize i nz a * normalizedSamples X i nz a := by
      exact (actual _ ha).trans (congrArg (X.leadingSize i nz a * ·) (res.2.2.1 ha))
    rw [fact, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb
  have eq (a : ℕ) : normalizedSamples X i nz (C.index a) =
      W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) := by
    have sample := read (W.anchors.point a) (W.anchors.admissible a)
    rw [hits.exact_hit] at sample
    exact sample
  obtain ⟨e,he,hseen⟩ := seen
  refine ⟨e,he,?_⟩
  filter_upwards [hits.strict.tendsto_atTop.eventually (hseen.and bound)] with a h
  rw [← eq a]
  exact h.1.trans h.2

theorem direct_signed_promotion_of_coordinate (origin : RootCertificate P A)
    (promote : PromoteSimpleCoordinate origin) : DirectSignedPromotion origin := by
  intro given X i δ seen Y z direction center nz s hs sign lim signed vis
  obtain ⟨Tag,M,K,N,d,G,c,Y',A,H,C,l,dim,nz',plain,hits,same,base,structural,trace,read⟩ :=
    order_one_coordinate given.1 X Y i z direction center
  let W := H.endpoint
  let w := fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))
  have t : Tendsto w atTop (𝓝 0) := by
    have h := tendsto_pi_nhds.mp W.anchors.ordinary_converges (Fin.cast dim.symm (Fin.last l))
    have hb : W.b (Fin.cast dim.symm (Fin.last l)) = 0 := congrFun base _
    rw [hb] at h
    exact h
  have seenW : Visible (alongFloor δ C.index hits.strict) w :=
    simple_coordinate_visible given.1 i δ seen C hits l dim nz' read
  obtain ⟨mark,u,hu,sgn⟩ := Hilbert16.EliminationCharts.signed_nonzero_subsequence w seenW.nonzero
  exact promote given X i δ seen Y W z C direction center trace plain hits l dim nz'
    same base structural read t u hu mark sgn (seenW.reindex u hu)

/-- The actual regular coordinate and numerical selections have
been constructed before the signed promotion. -/
theorem simple_visible_of_coordinate_promotion (origin : RootCertificate P A)
    (promote : PromoteSimpleCoordinate origin) : SimpleVisible origin :=
  simple_visible_of_promotion origin (direct_signed_promotion_of_coordinate origin promote)

#print axioms simple_coordinate_visible
#print axioms direct_signed_promotion_of_coordinate
#print axioms simple_visible_of_coordinate_promotion

end Hilbert16.CleanRoom.InductionCases
