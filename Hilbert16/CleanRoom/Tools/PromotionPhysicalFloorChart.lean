import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.OpeningUnits
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact numerical promotion at the physical reference

Choose the scalar expansion on the actual physical parent, including
all preceding reference records. The retest preserves the prescribed
transverse input and realizes the full logarithmic width there.
Source: `05-elimination.tex:383–401,593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- A numerical width chosen at the actual physical references has
an exact permitted realization on the retested chart. Its prescribed
positive logarithmic unit and common power room refer to the same
physical inputs. -/
theorem physical_floor_chart (δ : NumericalWidth) (j : Fin I.n)
    (physical : ∀ a, δ.value a = |I.anchors.point a (Fin.castAdd I.k j)|)
    (library : RelativePrimitiveNearLibrary source)
    (retest : ∀ (E J : Endpoint source) (g : Retention E.first J), RetestAlong E J g) :
    ∃ R : FloorPlan I, R.Realizes (Segment.identity I) δ ∧ R.Permitted (Segment.identity I) [] ∧
      R.OneResidual ∧ Nonempty (ChainShape R) ∧ Rows R.extension (fun _ _ => True) ∧
      ∃ (U : Type) (Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit)
        (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
        (p : Retention I H.endpoint) (t : ℕ → ℕ) (pw : ℕ),
        StrictMono t ∧ p.node = R.extension.oldNode ∧ p.free = R.free ∧ p.ordinary = R.extension.retainedOrdinary ∧
        (∀ᶠ a in atTop, B.point a = Refinement.point R.extension (t a)) ∧
        (∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (t a)) ∧
        R.addedRows (Y 0).core ∧ p.LiteralStart (R.extension.subsequence ∘ t) ∧
        R.width.Regular H.endpoint ∧ R.width.moderateUnit H.endpoint ∧ R.width.logRemainder H.endpoint ∧
        1 ≤ pw ∧ RoomIn H.endpoint.anchors.point (R.width.current H.endpoint ∘ H.endpoint.anchors.point)
          pw (frozenSlice p.free H.endpoint.anchors.point) H.endpoint.field.core.realDomain ∧
        (∀ᶠ a in atTop, R.width.current H.endpoint (B.point a) = δ.value (R.extension.subsequence (t a))) ∧
        ∀ᶠ a in atTop, R.width.current H.endpoint (B.point a) = |B.point a (p.position (Fin.castAdd I.k j))| := by
  let S := Segment.identity I
  obtain ⟨R,v,hv,eq,realizes,one,value,rows,chain⟩ := selected_chain_realization S δ id strictMono_id
  have perm : R.Permitted S [] := by
    apply R.permitted_along_near_of_library S [] R.extension.subsequence R.extension.strictMono _ _ library rows realizes.1
    · intro a
      rw [Endpoint.indexAt_self_RetestFreeCorrectionCase]
      rfl
    · simp
  obtain ⟨U,d,Y,B,H,p,t,ht,node,free,ord,points,scales,receipt,starts,reg,width,room⟩ :=
    R.initialRoom_of_retest realizes.1 perm (retest I) R.addedRowsKept
  have count : I.d = d := starts.count
  subst d
  have added := R.addedRows_of_primitive_start H p node starts.starts receipt
  have log : R.width.logRemainder H.endpoint := by
    cases e : R.remainder with
    | none => exact Or.inl (by simp [FloorPlan.width,e])
    | some cv => exact Or.inr ⟨cv.1,cv.2,by simp [FloorPlan.width,e]⟩
  have moderate : R.width.moderateUnit H.endpoint := by
    unfold Width.moderateUnit
    rcases log with h | ⟨c,v,h⟩
    · rw [h]
      exact OpeningCharge.constant_admitted _ _ _
    · rw [h]
      exact OpeningCharge.log_admitted _ _ _ c v
  obtain ⟨pw,hpw,ball⟩ := room R.width rfl reg moderate
  have calibrated : ∀ᶠ a in atTop, R.width.current H.endpoint (B.point a) = δ.value (R.extension.subsequence (t a)) := by
    filter_upwards [width] with a ha
    exact ha.trans (value (t a))
  refine ⟨R,realizes,perm,one,chain,rows,U,Y,B,H,p,t,pw,ht,node,free,ord,points,scales,added,starts,reg,moderate,log,hpw,ball,calibrated,?_⟩
  filter_upwards [calibrated,starts.starts.project_anchors] with a ha hb
  rw [p.project_eq] at hb
  have read := congrFun hb (Fin.castAdd I.k j)
  simp only [coordinateSelector_apply] at read
  change B.point a (p.position (Fin.castAdd I.k j)) = I.anchors.point (R.extension.subsequence (t a)) (Fin.castAdd I.k j) at read
  rw [ha,physical,read]

#print axioms physical_floor_chart

end Hilbert16.CleanRoom.FloorPlan
