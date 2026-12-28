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
import Hilbert16.CleanRoom.Tools.ProjectedTaylorLimit
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionNumericalExit
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The negligible-center Taylor exit on the original clock

All quantities in the numerical Taylor formula are read in the
original normalized chart, at the physical point and its actual
projected center. Select the sign of the nonzero derivative before
applying that formula. Source: `05-elimination.tex:836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The selected original physical hits of a center call already satisfy the nonzero
Taylor limit with the transverse width as denominator. -/
theorem _root_.Hilbert16.CleanRoom.InductionCases.numeric_limit_of_center {X Z : Endpoint origin.prepared}
    {i : Fin (X.d+1)} {r : ℕ} {mode : Mode} {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    {θ : NumericalWidth} (center : centerCall X i r mode Z j l s w θ)
    (negligible : FloorNegligible θ (Z.samples j))
    (transverse : _root_.Hilbert16.CleanRoom.InductionCases.transverse mode s w θ) (large : 1 < r) :
    ∃ (v : ℕ → ℕ), StrictMono v ∧ ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero)
      (G : ℕ → ℝ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun a => G a / θ.value (v a) ^ r) atTop (𝓝 c) ∧
      ∀ a, X.samples i (s (v a)) = X.leadingSize i nz (s (v a)) * G a := by
  obtain ⟨_,hs,clock,lpos,multiple,_,raw⟩ := center.1
  have nzW (a : ℕ) : w a ≠ 0 := by
    intro eq
    have pos := θ.positive a
    rw [transverse.1 a,eq,abs_zero] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨v,hv,sign,signNZ,signed⟩ := signed_absolute_selection w nzW
  apply Reached.elim raw
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  intro J hJ
  obtain ⟨z,j₀,a,b,u,start,step,pick,axis,center,dim,ambient,slot,slot',stored,sectionEq,⟨tail,tailEq,only⟩,read⟩ := hJ
  let h := (start.trans step).trans pick
  let sY := Y.indexAt Z h ∘ v
  have sStrict : StrictMono sY := (Endpoint.indexAt_strictMono h).comp hv
  let x := Y.inputAt Z h ∘ Z.anchors.point ∘ v
  have t := h.tracks_anchors
  have track : Tracks Y.anchors.point Y.b x sY :=
    ⟨t.1.comp hv.tendsto_atTop,t.2.1.comp hv.tendsto_atTop,fun ε he => hv.tendsto_atTop.eventually (t.2.2 ε he)⟩
  have inside : ∀ᶠ i in atTop, x i ∈ Y.field.core.realDomain := Eventually.of_forall fun i => h.inside _ (Z.anchors.admissible _)
  obtain ⟨noAdjust,keep⟩ := projected_suffix_keeps b u start step pick stored sectionEq tail tailEq only
  have last : z.val = a := by have := axis.2.2.2.1; omega
  have same (i : ℕ) (j : Fin (Y.n+Y.k)) (ne : j ≠ Fin.castAdd Y.k z) : x i j = Y.anchors.point (sY i) j :=
    projected_pullback_off_axis h ambient last noAdjust keep (v i) j ne
  have allInstructions : Z.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ++ [.restrict a] ++ tail := by
    rw [tailEq,sectionEq,stored]
  have sumRead : Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.singleton_append]
    rfl
  have derivativeRead : Z.instructions[Y.instructions.length+1]? = some (.absorb
      ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right (by omega : Y.instructions.length ≤ Y.instructions.length+1),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨dslot,idx,zero⟩ := Endpoint.projected_center_derivative_zero b u step pick stored sectionEq
  have gap (i : ℕ) : ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (x i) = 0 := by
    have eq := Endpoint.projected_derivative_store h ambient last sumRead derivativeRead dslot idx
      (Z.anchors.point (v i)) (Z.anchors.admissible _)
    exact eq.symm.trans (zero _ (Z.anchors.admissible _))
  have bound : ∀ᶠ i in atTop, Y.history.value ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) (x i)
      ≤ (alongFloor θ v hv).value i ^ (2*(2*l)) := by
    filter_upwards [hv.tendsto_atTop.eventually (negligible (2*(2*l)))] with i hi
    have get := h.stored ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) sumRead j
      (slot'.trans slot) (Z.anchors.point (v i)) (Z.anchors.admissible _)
    change Z.samples j (v i) = Y.history.value _ (x i) at get
    rw [← get]
    change Z.samples j (v i) ≤ θ.value (v i) ^ (2*(2*l))
    exact (le_abs_self _).trans hi
  have hInput (i : ℕ) : derivativeValues Y z r (sY i) = w (v i) := by
    rw [read (v i)]
    congr 1
    apply Y.history.strict.injective
    calc Y.index (sY i) = Z.index (v i) := (congrFun h.index_eq (v i)).symm
      _ = J.index (J.indexAt Z pick (v i)) := congrFun pick.index_eq _
      _ = W.index (W.indexAt J step (J.indexAt Z pick (v i))) := congrFun step.index_eq _
      _ = Y.index (Y.indexAt W start (W.indexAt J step (J.indexAt Z pick (v i)))) := congrFun start.index_eq _
  have input : Tendsto (fun i => derivativeValues Y z r (sY i) / (alongFloor θ v hv).value i) atTop (𝓝 sign) := by
    apply tendsto_const_nhds.congr
    intro i
    rw [hInput]
    change sign = w (v i) / θ.value (v i)
    rw [transverse.1]
    exact (signed i).symm
  obtain ⟨c,hc,lim⟩ := normalized_limit_of_projected_line axis.2.2.1 large multiple lpos sY sStrict x track inside same
    (alongFloor θ v hv) gap bound signNZ input
  let hX := axis.1.trans h
  have sameClock (i : ℕ) : X.indexAt Z hX i = s i := by
    apply X.history.strict.injective
    exact (congrFun hX.index_eq i).symm.trans (clock i)
  obtain ⟨nz,factor⟩ := axis_factor axis
  refine ⟨v,hv,nz,fun a => Y.samples (Fin.last Y.d) (sY a),c,hc,lim,fun i => ?_⟩
  have eq := factor (sY i)
  have readClock : X.indexAt Y axis.1 (sY i) = s (v i) := by
    apply X.history.strict.injective
    calc X.index (X.indexAt Y axis.1 (sY i)) = Y.index (sY i) := (congrFun axis.1.index_eq (sY i)).symm
      _ = Z.index (v i) := (congrFun h.index_eq (v i)).symm
      _ = X.index (s (v i)) := clock (v i)
  rwa [readClock] at eq

/-- The selected original physical hits already satisfy the nonzero
Taylor limit with the transverse width as denominator. -/
theorem original_numeric_limit (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) :
    ∃ (v : ℕ → ℕ), StrictMono v ∧ ∃ (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
      (G : ℕ → ℝ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun a => G a / Q.θ.value (v a) ^ Q.r) atTop (𝓝 c) ∧
      ∀ a, Q.X.samples Q.i (Q.clock (v a)) = Q.X.leadingSize Q.i nz (Q.clock (v a)) * G a := by
  exact numeric_limit_of_center (origin := origin) Q.center negligible Q.transverse Q.large

/-- The nonzero transverse, negligible-center case cannot have
exact zeros on the original sequence. -/
theorem zeros_impossible (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) (mode : Q.mode = .zeros) : False := by
  obtain ⟨v,hv,nz,G,c,hc,lim,factor⟩ := Q.original_numeric_limit negligible
  have atZero : asks Q.X Q.i .zeros := mode ▸ Q.active.1
  obtain ⟨a,ha⟩ := (lim.eventually_ne hc).exists
  have hG : G a ≠ 0 := fun eq => ha (by rw [eq,zero_div])
  exact (mul_ne_zero (show Q.X.leadingSize Q.i nz (Q.clock (v a)) ≠ 0 from Real.exp_ne_zero _) hG)
    ((factor a).symm.trans (atZero _))

/-- The exact and coarse modes of the negligible-center promotion
case follow from the numerical Taylor limit on the original clock. -/
theorem answer_nonvisible (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j))
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (nonvisible : ∀ δ, Q.mode ≠ .visible δ) : answer Q.X Q.i Q.mode := by
  obtain ⟨v,hv,nz,G,c,hc,lim,factor⟩ := Q.original_numeric_limit negligible
  exact Q.answer_of_original_limit insert room nonvisible v hv nz G hc lim (Eventually.of_forall factor)

#print axioms numeric_limit_of_center
#print axioms original_numeric_limit
#print axioms zeros_impossible
#print axioms answer_nonvisible

end Hilbert16.CleanRoom.InductionCases.PromotionCall
