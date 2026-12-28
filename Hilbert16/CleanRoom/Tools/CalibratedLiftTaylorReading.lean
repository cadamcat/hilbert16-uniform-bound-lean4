import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.ChosenBoundedGerm
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.PhysicalPositiveJets
import Hilbert16.CleanRoom.Tools.PhysicalRegularCurve
import Hilbert16.CleanRoom.Tools.PhysicalRegularTaylor
import Hilbert16.CleanRoom.Tools.PhysicalTaylorJetRead
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNonzero
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.Tools.UniformPositiveDerivativeSegments
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The finite Taylor reading of an actual calibrated thickness lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Hilbert16.FlagSequences Polynomial
open scoped Topology ContDiff Polynomial

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {X Y W U E Z J D : Endpoint source}
  {S : Segment Z J D} {L : Layout S 0 r} {V : Segment W U E}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 13000000 in
/-- On the exact physical hits of a calibrated thickness lift, the
prescribed normalized scalar has the differentiated center
polynomial as its finite directional jet. The scalar is nonzero
as a packet. Uniform ordinary boundedness of this prescribed
quotient then identifies its first exponent and Taylor reading. -/
theorem calibrated_lift_taylor_reading_with_identity
    {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}
    (axisH : axis X i p Y z) (high : 1 < p)
    (prior : Y.Earlier W) (C : Segment X X W) (plain : C.Plain) (Ch : C.Hits)
    (R : LiftRequest W U L) (chron : R.Chronological V) (hits : V.Hits)
    (pure : R.width.unit = .const 1) (calculus : Packages.FormulaPacketClosure source)
    (clock : ℕ → ℕ) (hclock : StrictMono clock)
    (physical : ∀ a, Y.inputAt W prior (W.anchors.point a) = Y.anchors.point (clock a))
    (regular : ∀ x ∈ W.field.core.realDomain,
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W prior x) = x R.center.transverseIndex)
    (retained : ∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
      ∃ j : Fin (W.n+W.k), j ≠ R.center.transverseIndex ∧ ∀ x, Y.inputAt W prior x i = x j)
    (trans : R.retention.position R.center.transverseIndex = R.augmented.transverseIndex)
    {ρ : ℕ → ℝ} {power accuracy : ℕ} (compare : R.compareAt V D E ρ power (p-1) accuracy)
    (fresh : R.mode.fresh=1) (j : Fin E.n) (first : j.val=0) (large : p < accuracy)
    (positive : ∀ a, 0 < V.hitScale ρ a) (decay : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (width : Tendsto (fun a => R.width.current U (V.atStart (E.anchors.point a)) / V.hitScale ρ a) atTop (𝓝 1))
    (equation : ∀ x ∈ E.field.core.realDomain,
      V.atStart x R.augmented.transverseIndex = R.width.current U (V.atStart x) * x (Fin.castAdd E.k j))
    (top : ℝ) (nonzero : top ≠ 0) (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (topLimit : Tendsto (fun a =>
      ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (clock (V.index a)))) atTop (𝓝 top))
    (limits : ∀ q < p, Tendsto (fun a => (top⁻¹)^q *
      ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (clock (V.index a))) / V.hitScale ρ a ^ (p-q))
      atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    let slot := V.outputSlot (C.outputSlot i Ch.slots) hits.slots
    ∃ (ν : Space E.m) (nz : ¬ (E.slots slot).core.tree.array.IsZero)
      (nzOriginal : ¬ (X.slots i).core.tree.array.IsZero),
      ν = extendScaleCoefficient V.oldNodeEmbedding
        (extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nzOriginal))) +
          p • (R.width.exponent ∘ Fin.cast V.sameFlag.symm) ∧
      (∀ x ∈ E.field.core.realDomain,
        E.history.value (.mul (.base slot) (.monomial (-ν))) x =
          (Y.slots (Fin.last Y.d)).value (Y.inputAt W prior (V.input x)) /
            R.width.current U (V.atStart x)^p) ∧
      (∀ q < p, Tendsto (fun a => ambientJet (List.replicate q (Fin.castAdd E.k j))
        (E.history.value (.mul (.base slot) (.monomial (-ν)))) (E.anchors.point a))
        atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) ∧
      (PacketFormula.BoundedNear E.anchors.point E.b
          (E.history.value (.mul (.base slot) (.monomial (-ν)))) →
        E.firstExponent slot nz = exponentOfCoordinates E.m ν ∧
        Nonempty (BoundedTaylorReading E slot p)) := by
  dsimp only
  let slot := V.outputSlot (C.outputSlot i Ch.slots) hits.slots
  let σ := V.hitScale ρ
  let dir : Space (E.n+E.k) := Pi.single (Fin.castAdd E.k j) 1
  let line (a : ℕ) (τ : ℝ) := E.anchors.point a + τ • dir
  let gx (a : ℕ) := Y.inputAt W prior ∘ V.input ∘ line a
  let wx (a : ℕ) := R.width.current U ∘ V.atStart ∘ line a
  let G := (Y.slots (Fin.last Y.d)).value
  let F₀ := ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) G
  let poly := VisibleCenter.polynomial p top top⁻¹ γ
  let δ (q : ℕ) := (top^q) * ((Polynomial.derivative^[q]) poly).eval u
  obtain ⟨base,⟨K,hK,small⟩,front⟩ := R.physical_regular_curve calculus chron hits z prior clock hclock
    physical regular retained trans compare fresh j first (by omega)
    (Eventually.of_forall positive) decay width equation
  have lineZero (a : ℕ) : line a 0 = E.anchors.point a := by simp [line]
  have lineAn (a : ℕ) : AnalyticAt ℝ (line a) 0 := by
    change AnalyticAt ℝ (fun τ : ℝ => E.anchors.point a+((ContinuousLinearMap.id ℝ ℝ).smulRight dir) τ) 0
    exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  have wPos (a : ℕ) : 0 < wx a 0 := by
    change 0 < R.width.current U (V.atStart (line a 0))
    rw [Width.current_of_pure pure]
    exact Real.exp_pos _
  have wAn (a : ℕ) : AnalyticAt ℝ (wx a) 0 := by
    have read := V.earlier.analytic_input _ (E.anchors.admissible a)
    have wide := U.pure_width_analyticAt R.width pure _ (V.earlier.inside _ (E.anchors.admissible a))
    have joined := wide.comp read
    rw [← lineZero a] at joined
    exact joined.comp (lineAn a)
  have GAn (a : ℕ) : AnalyticAt ℝ G (gx a 0) := by
    have point : gx a 0 = Y.anchors.point (clock (V.index a)) := (base a).2
    rw [point]
    apply (Y.slots (Fin.last Y.d)).analytic
    rw [Y.history.ready.2.2.2]
    exact Y.anchors.admissible _
  have sample : (fun a => gx a 0) = Y.anchors.point ∘ clock ∘ V.index :=
    funext fun a => (base a).2
  have track : Tracks Y.anchors.point Y.b (fun a => gx a 0) (clock ∘ V.index) := by
    rw [sample]
    exact Tracks.self (hclock.comp hits.strict).tendsto_atTop Y.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, gx a 0 ∈ Y.field.core.realDomain := by
    exact Eventually.of_forall fun a => by
      have point : gx a 0 = Y.anchors.point (clock (V.index a)) := (base a).2
      rw [point]
      exact Y.anchors.admissible _
  obtain ⟨KG,hKG,boundedG⟩ :=
    Y.history.positive_jets_tracking (.base (Fin.last Y.d)) rfl (Y.history.positive _) track inside (p-1)
  let f : Y.Expression := .base (Fin.last Y.d)
  let word := List.replicate (p-1) (Fin.castAdd Y.k z)
  have F_read : ambientJet word (Y.history.value f) = F₀ := rfl
  obtain ⟨KF,hKF,boundedF⟩ := Y.history.positive_derivative_jets_tracking f rfl
    (Y.history.positive _) word (p-1) track inside
  rw [F_read] at boundedF
  let B := max K (max KG KF)
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  have raw (q : ℕ) (hq : q ≤ p-1) : Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd Y.k z)) G (gx a 0) / σ a ^ (p-q)) atTop (𝓝 (δ q)) := by
    refine ((limits q (by omega)).const_mul (top^q)).congr fun a => ?_
    have point : gx a 0 = Y.anchors.point (clock (V.index a)) := (base a).2
    rw [point,← mul_div_assoc,← mul_assoc,← mul_pow,mul_inv_cancel₀ nonzero,one_pow,one_mul]
  have actualTop : Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd Y.k z)) G (gx a 0)) atTop (𝓝 top) :=
    topLimit.congr fun a => by
      have point : gx a 0 = Y.anchors.point (clock (V.index a)) := (base a).2
      rw [point]
  have normalized := normalized_regular_taylor G gx wx (Fin.castAdd Y.k z) σ p (p-1) accuracy
    (by omega) (by omega) large positive decay wPos (fun a => (base a).1) wAn GAn top nonzero δ B hB raw actualTop
    (boundedG.mono fun a h q le => (h.2 q le).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (boundedF.mono fun a h q le => (h.2 q le).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun q hq le => (front q hq le).1)
    (small.mono fun a h q hq le => by
      have hb := h q hq le
      change ‖iteratedDeriv q (gx a) 0 -
        iteratedDeriv q (fun t => gx a t (Fin.castAdd Y.k z)) 0 • Pi.single (Fin.castAdd Y.k z) 1‖ ≤ K * σ a^accuracy at hb
      let F : Space (Y.n+Y.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.castAdd Y.k z)
      have readJet : iteratedDeriv q (fun t => gx a t (Fin.castAdd Y.k z)) 0 =
          iteratedDeriv q (gx a) 0 (Fin.castAdd Y.k z) :=
        iteratedDeriv_linear_postcomp (gx a) F q (show AnalyticAt ℝ (gx a) 0 from (base a).1).contDiffAt
      rw [readJet] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (show K≤B from le_max_left K (max KG KF))
        (pow_nonneg (positive a).le accuracy)))
    (width.congr fun a => by change _ = R.width.current U (V.atStart (line a 0)) / σ a; rw [lineZero])
    (fun q hq le => (front q hq le).2)
  obtain ⟨nzOriginal,ν,read,jets⟩ := physical_taylor_jet_read axisH prior C plain Ch V hits R.width pure j
  have jetLimits (q : ℕ) (hq : q < p) : Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd E.k j))
        (E.history.value (.mul (.base slot) (.monomial (-ν)))) (E.anchors.point a))
        atTop (𝓝 (((Polynomial.derivative^[q]) poly).eval u)) := by
    have coefficient : δ q * (top⁻¹)^q = ((Polynomial.derivative^[q]) poly).eval u := by
      unfold δ
      rw [mul_comm (top^q),mul_assoc,← mul_pow,mul_inv_cancel₀ nonzero,one_pow,mul_one]
    have lim := normalized q (by omega)
    rw [coefficient] at lim
    exact lim.congr fun a => (jets a q).symm
  have nz := not_zero_of_polynomial_jet_limits E slot ν p high j top nonzero γ survives u jetLimits
  obtain ⟨nzOriginal',ν',read',value⟩ := physical_taylor_normalization axisH prior C plain Ch V hits R.width pure
  have eqν : ν=ν' := read.trans read'.symm
  rw [← eqν] at value
  refine ⟨ν,nz,nzOriginal,read,value,jetLimits,fun bounded => ?_⟩
  exact BoundedTaylorReading.of_chosen_jet_limits calculus slot nz ν _ rfl bounded p high j top nonzero γ survives u jetLimits

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 13000000 in
theorem calibrated_lift_taylor_reading
    {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}
    (axisH : axis X i p Y z) (high : 1 < p)
    (prior : Y.Earlier W) (C : Segment X X W) (plain : C.Plain) (Ch : C.Hits)
    (R : LiftRequest W U L) (chron : R.Chronological V) (hits : V.Hits)
    (pure : R.width.unit = .const 1) (calculus : Packages.FormulaPacketClosure source)
    (clock : ℕ → ℕ) (hclock : StrictMono clock)
    (physical : ∀ a, Y.inputAt W prior (W.anchors.point a) = Y.anchors.point (clock a))
    (regular : ∀ x ∈ W.field.core.realDomain,
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W prior x) = x R.center.transverseIndex)
    (retained : ∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
      ∃ j : Fin (W.n+W.k), j ≠ R.center.transverseIndex ∧ ∀ x, Y.inputAt W prior x i = x j)
    (trans : R.retention.position R.center.transverseIndex = R.augmented.transverseIndex)
    {ρ : ℕ → ℝ} {power accuracy : ℕ} (compare : R.compareAt V D E ρ power (p-1) accuracy)
    (fresh : R.mode.fresh=1) (j : Fin E.n) (first : j.val=0) (large : p < accuracy)
    (positive : ∀ a, 0 < V.hitScale ρ a) (decay : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (width : Tendsto (fun a => R.width.current U (V.atStart (E.anchors.point a)) / V.hitScale ρ a) atTop (𝓝 1))
    (equation : ∀ x ∈ E.field.core.realDomain,
      V.atStart x R.augmented.transverseIndex = R.width.current U (V.atStart x) * x (Fin.castAdd E.k j))
    (top : ℝ) (nonzero : top ≠ 0) (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (topLimit : Tendsto (fun a =>
      ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (clock (V.index a)))) atTop (𝓝 top))
    (limits : ∀ q < p, Tendsto (fun a => (top⁻¹)^q *
      ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (clock (V.index a))) / V.hitScale ρ a ^ (p-q))
      atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    let slot := V.outputSlot (C.outputSlot i Ch.slots) hits.slots
    ∃ (ν : Space E.m) (nz : ¬ (E.slots slot).core.tree.array.IsZero),
      (∀ q < p, Tendsto (fun a => ambientJet (List.replicate q (Fin.castAdd E.k j))
        (E.history.value (.mul (.base slot) (.monomial (-ν)))) (E.anchors.point a))
        atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) ∧
      (PacketFormula.BoundedNear E.anchors.point E.b
          (E.history.value (.mul (.base slot) (.monomial (-ν)))) →
        E.firstExponent slot nz = exponentOfCoordinates E.m ν ∧
        Nonempty (BoundedTaylorReading E slot p)) := by
  obtain ⟨ν,nz,_,_,_,jets,reading⟩ :=
    calibrated_lift_taylor_reading_with_identity axisH high prior C plain Ch R chron hits pure calculus
      clock hclock physical regular retained trans compare fresh j first large positive decay width equation
      top nonzero γ survives u topLimit limits
  exact ⟨ν,nz,jets,reading⟩

#print axioms calibrated_lift_taylor_reading_with_identity
#print axioms calibrated_lift_taylor_reading

end Hilbert16.CleanRoom.InductionCases
