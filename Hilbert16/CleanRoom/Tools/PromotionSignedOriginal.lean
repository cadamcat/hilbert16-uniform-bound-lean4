import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.ProjectedAxisLine
import Hilbert16.CleanRoom.Tools.ProjectedCenterZero
import Hilbert16.CleanRoom.Tools.ProjectedDerivativeStore
import Hilbert16.CleanRoom.Tools.ProjectedNormalization
import Hilbert16.CleanRoom.Tools.ProjectedSignedTaylorLimit
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionOriginalLimit
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The signed negligible-center Taylor limit on the full clock

All quantities in the numerical Taylor formula are read in the
original normalized chart, at the physical point and its actual
projected center. The signed derivative is the normalizing width,
so this limit holds before any subsequence is selected. Source: `05-elimination.tex:836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The signed transverse normalization has a nonzero limit on the
whole original physical clock, hence on every later selected hit. -/
theorem original_signed_limit (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) :
    ∃ (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun a => (Q.X.samples Q.i (Q.clock a) / Q.X.leadingSize Q.i nz (Q.clock a)) / Q.w a ^ Q.r) atTop (𝓝 c) := by
  obtain ⟨_,hs,clock,lpos,multiple,_,raw⟩ := Q.center.1
  let v : ℕ → ℕ := id
  have hv : StrictMono v := strictMono_id
  apply Reached.elim raw
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  intro J hJ
  obtain ⟨z,j₀,a,b,u,start,step,pick,axis,center,dim,ambient,slot,slot',stored,sectionEq,⟨tail,tailEq,only⟩,read⟩ := hJ
  let h := (start.trans step).trans pick
  let s := Y.indexAt Q.Z h ∘ v
  have sStrict : StrictMono s := (Endpoint.indexAt_strictMono h).comp hv
  let x := Y.inputAt Q.Z h ∘ Q.Z.anchors.point ∘ v
  have t := h.tracks_anchors
  have track : Tracks Y.anchors.point Y.b x s :=
    ⟨t.1.comp hv.tendsto_atTop,t.2.1.comp hv.tendsto_atTop,fun ε he => hv.tendsto_atTop.eventually (t.2.2 ε he)⟩
  have inside : ∀ᶠ i in atTop, x i ∈ Y.field.core.realDomain := Eventually.of_forall fun i => h.inside _ (Q.Z.anchors.admissible _)
  obtain ⟨noAdjust,keep⟩ := projected_suffix_keeps b u start step pick stored sectionEq tail tailEq only
  have last : z.val = a := by have := axis.2.2.2.1; omega
  have same (i : ℕ) (j : Fin (Y.n+Y.k)) (ne : j ≠ Fin.castAdd Y.k z) : x i j = Y.anchors.point (s i) j :=
    projected_pullback_off_axis h ambient last noAdjust keep (v i) j ne
  have allInstructions : Q.Z.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z Q.r Q.multiple (Q.r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[Q.r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ++ [.restrict a] ++ tail := by
    rw [tailEq,sectionEq,stored]
  have sumRead : Q.Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z Q.r Q.multiple (Q.r-1))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.singleton_append]
    rfl
  have derivativeRead : Q.Z.instructions[Y.instructions.length+1]? = some (.absorb
      ((PacketFormula.deriv (Fin.last a))^[Q.r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right (by omega : Y.instructions.length ≤ Y.instructions.length+1),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨dslot,idx,zero⟩ := Endpoint.projected_center_derivative_zero b u step pick stored sectionEq
  have gap (i : ℕ) : ambientJet (List.replicate (Q.r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (x i) = 0 := by
    have eq := Endpoint.projected_derivative_store h ambient last sumRead derivativeRead dslot idx
      (Q.Z.anchors.point (v i)) (Q.Z.anchors.admissible _)
    exact eq.symm.trans (zero _ (Q.Z.anchors.admissible _))
  have bound : ∀ᶠ i in atTop, Y.history.value ((PacketFormula.base (Fin.last Y.d)).centerSum z Q.r Q.multiple (Q.r-1)) (x i)
      ≤ (alongFloor Q.θ v hv).value i ^ (2*(2*Q.multiple)) := by
    filter_upwards [hv.tendsto_atTop.eventually (negligible (2*(2*Q.multiple)))] with i hi
    have get := h.stored ((PacketFormula.base (Fin.last Y.d)).centerSum z Q.r Q.multiple (Q.r-1)) sumRead Q.j
      (slot'.trans slot) (Q.Z.anchors.point (v i)) (Q.Z.anchors.admissible _)
    change Q.Z.samples Q.j (v i) = Y.history.value _ (x i) at get
    rw [← get]
    change Q.Z.samples Q.j (v i) ≤ Q.θ.value (v i) ^ (2*(2*Q.multiple))
    exact (le_abs_self _).trans hi
  have hInput (i : ℕ) : derivativeValues Y z Q.r (s i) = Q.w (v i) := by
    rw [read (v i)]
    congr 1
    apply Y.history.strict.injective
    calc Y.index (s i) = Q.Z.index (v i) := (congrFun h.index_eq (v i)).symm
      _ = J.index (J.indexAt Q.Z pick (v i)) := congrFun pick.index_eq _
      _ = W.index (W.indexAt J step (J.indexAt Q.Z pick (v i))) := congrFun step.index_eq _
      _ = Y.index (Y.indexAt W start (W.indexAt J step (J.indexAt Q.Z pick (v i)))) := congrFun start.index_eq _
  obtain ⟨c,hc,lim⟩ := signed_limit_of_projected_line axis.2.2.1 Q.large multiple lpos s sStrict x track inside same
    (alongFloor Q.θ v hv) gap bound (Q.w ∘ v) (fun i => (Q.transverse.1 (v i)).symm) hInput
  let hX := axis.1.trans h
  have sameClock (i : ℕ) : Q.X.indexAt Q.Z hX i = Q.clock i := by
    apply Q.X.history.strict.injective
    exact (congrFun hX.index_eq i).symm.trans (clock i)
  obtain ⟨nz,factor⟩ := axis_factor axis
  have exactFactor (i : ℕ) : Q.X.samples Q.i (Q.clock (v i)) = Q.X.leadingSize Q.i nz (Q.clock (v i)) * Y.samples (Fin.last Y.d) (s i) := by
    have eq := factor (s i)
    have readClock : Q.X.indexAt Y axis.1 (s i) = Q.clock (v i) := by
      apply Q.X.history.strict.injective
      calc Q.X.index (Q.X.indexAt Y axis.1 (s i)) = Y.index (s i) := (congrFun axis.1.index_eq (s i)).symm
        _ = Q.Z.index (v i) := (congrFun h.index_eq (v i)).symm
        _ = Q.X.index (Q.clock (v i)) := clock (v i)
    rwa [readClock] at eq

  refine ⟨nz,c,hc,lim.congr fun i => ?_⟩
  change Y.samples (Fin.last Y.d) (s i) / Q.w (v i)^Q.r =
    (Q.X.samples Q.i (Q.clock (v i)) / Q.X.leadingSize Q.i nz (Q.clock (v i))) / Q.w (v i)^Q.r
  have leadNZ : Q.X.leadingSize Q.i nz (Q.clock (v i)) ≠ 0 := Real.exp_ne_zero _
  rw [exactFactor,mul_div_cancel_left₀ _ leadNZ]

#print axioms original_signed_limit

end Hilbert16.CleanRoom.InductionCases.PromotionCall
