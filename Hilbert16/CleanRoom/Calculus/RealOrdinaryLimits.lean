import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PositiveTargetValue
import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.Calculus.RealOrdinaryJetErrors
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.EliminationCenterPackages.Pending.CommonRefinement
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The real ordinary limits of the actual positive determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem derivative_as_context (P : RealPacketField Tag F n b)
    {S : OwningDerivativeSymbols P.core} {slot : ComplexDerivativeSlot (n + k)}
    (D : IndependentDerivativePacket P.core S slot) : PacketRestriction D.core P.core where
  backgroundAtlas := D.restriction.backgroundAtlas.symm
  background := D.restriction.background.symm
  logarithm := D.restriction.logarithm.symm
  lift := D.restriction.lift.symm
  real_subset := D.room
  cofinal := fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall fun a =>
    D.restriction.real_subset (T.point_admissible a)⟩

private theorem valueConvergence_to_zeroJet (P : RealPacketField Tag F n b) (f : Space n → ℝ)
    {R : PacketRequest m n k b} (T : PacketTargets P.core R)
    (value : Tendsto (fun q => P.value (T.point q) - f (P.ordinaryInput (T.point q))) atTop (𝓝 0)) :
    Tendsto (fun q => P.ordinaryJet 0 (T.point q) -
      iteratedFDeriv ℝ 0 f (P.ordinaryInput (T.point q))) atTop (𝓝 0) := by
  apply squeeze_zero_norm' ?_ (by simpa only [norm_zero] using value.norm)
  apply Eventually.of_forall
  intro q
  let t := P.ordinaryInput (T.point q)
  let w := P.freeInput (T.point q)
  have read : Fin.append t w = T.point q := Fin.append_castAdd_natAdd
  have asConstant : P.ordinaryJet 0 (T.point q) - iteratedFDeriv ℝ 0 f t =
      iteratedFDeriv ℝ 0 (fun _ : Space n => P.value (T.point q) - f t) t := by
    ext word
    change (iteratedFDeriv ℝ 0 (fun v => P.value (Fin.append v w)) t -
      iteratedFDeriv ℝ 0 f t) word = _
    simp only [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply, read]
  rw [asConstant, norm_iteratedFDeriv_zero]

/-- Every actual ordinary jet has the given exponent-zero limit, after
one finite refinement. The inductive step differentiates the actual
packet and applies separation to the derivative packet itself.
Source: `04-calculus.tex:356–402,540–586`. -/
theorem realOrdinaryTargetJets (order : ℕ) :
    ∀ (P : RealPacketField Tag F n b) (datum : PacketData P.core), P.Positive →
      ∀ (value : Space n → ℝ) (analytic : AnalyticAt ℝ value b),
        (∀ sign, (P.core.tree.array sign).coeff 0 = realCoefficientGerm value analytic) →
        ∀ request : PacketRequest m n k b,
          ∃ working : PacketRequest m n k b, request.Refines working ∧
            ∀ T : PacketTargets P.core working,
              Tendsto (fun q => P.ordinaryJet order (T.point q) -
                iteratedFDeriv ℝ order value (P.ordinaryInput (T.point q))) atTop (𝓝 0) := by
  induction order with
  | zero =>
      intro P datum positive g analytic coeff request
      obtain ⟨working, refineR, converge⟩ := realPositiveTarget_value P positive g analytic (coeff true)
        (realZeroSeparation datum) (realLeadingSeparation datum) request
      exact ⟨working, refineR, fun T => valueConvergence_to_zeroJet P g T (converge T)⟩
  | succ order ih =>
      intro P datum positive g analytic coeff request
      classical
      have bands : 0 < m := Nat.zero_lt_of_lt P.core.firstBand.isLt
      let J (i : Fin n) :=
        JointGrowth.retainedKeptPacket bands P.core datum (Fin.castAdd k i, false)
      let D (i : Fin n) := derivativeRealField P (J i)
      let limit (i : Fin n) := ambientJet [i] g
      have split (i : Fin n) : AnalyticAt ℝ (limit i) b :=
        Hilbert16.EliminationCharts.analyticAt_ambientJet analytic [i]
      let claim := fun (i : Fin n) (R : PacketRequest m n k b) => ∀ T : PacketTargets (D i).core R,
        Tendsto (fun q => (D i).ordinaryJet order (T.point q) -
          iteratedFDeriv ℝ order (limit i) ((D i).ordinaryInput (T.point q))) atTop (𝓝 0)
      have covered (i : Fin n) (R : PacketRequest m n k b) :
          ∃ R' : PacketRequest m n k b, R.Refines R' ∧ claim i R' := by
        exact ih (D i) (J i).data ((J i).positive positive) (limit i) (split i)
          (fun sign => derivativeRealField_zero_coefficient P i (J i) positive g analytic sign (coeff sign)) R
      have monotone i R₁ R₂ (refines : R₁.Refines R₂) (pay : claim i R₁) : claim i R₂ :=
        fun T => pay (T.weaken refines)
      obtain ⟨O, refined, payoff⟩ :=
        Hilbert16.EliminationCenterPackages.request_common_refinement claim monotone covered request
      obtain ⟨V, localAnalytic, openV, contains⟩ := _root_.mem_nhds_iff.mp analytic.eventually_analyticAt
      obtain ⟨working, narrow, room⟩ :=
        Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood O V openV contains
      refine ⟨working, refined.trans narrow, fun T => ?_⟩
      let mismatch := fun i a => ‖(D i).ordinaryJet order (T.point a) -
        iteratedFDeriv ℝ order (limit i) (P.ordinaryInput (T.point a))‖
      have vanish (i : Fin n) : Tendsto (mismatch i) atTop (𝓝 0) := by
        let lifted := PacketTargets.ofRestriction (derivative_as_context P (J i)) narrow T
        have h := (payoff i lifted).norm
        rw [norm_zero] at h
        change Tendsto (mismatch i) atTop (𝓝 0) at h
        exact h
      have sumVanish : Tendsto (fun a => ∑ i : Fin n, mismatch i a) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => vanish i)
      apply squeeze_zero_norm' ?_ sumVanish
      apply Eventually.of_forall
      intro a
      exact ordinaryJetError_succ P order D (fun i => (J i).restriction.real_subset)
        (fun i _ h => derivativeRealField_value P (J i) h) g (T.point a)
        (T.point_admissible a) (fun i => (J i).room (T.point_admissible a))
        (localAnalytic (room _ (T.ordinary_range a)))

/-- The selected exponent-zero germ is the ordinary limit of the actual
positive scalar with all independent derivatives.
Source: `04-calculus.tex:540–586`. -/
def realOrdinaryLimit (P : RealPacketField Tag F n b) (datum : PacketData P.core) (positive : P.Positive)
    (value : Space n → ℝ) (analytic : AnalyticAt ℝ value b)
    (coeff : ∀ sign, (P.core.tree.array sign).coeff 0 = realCoefficientGerm value analytic) :
    OrdinaryPacketLimit P := by
  classical
  have near : ∀ᶠ t in 𝓝 b, t ∈ P.core.ordinaryDomain :=
    P.core.ordinaryDomain_open.mem_nhds P.core.ordinary_contains
  let h := Metric.mem_nhds_iff.mp (near.and analytic.eventually_analyticAt)
  let r := h.choose
  have pos := h.choose_spec.1
  have member := h.choose_spec.2
  refine {
    value := value
    analytic_at := analytic
    room := r
    room_positive := pos
    analytic := fun t ht => (member ht).2
    room_inside := fun _ ht => (member ht).1
    zero_coefficient := coeff
    convergence := ?_
  }
  intro order request
  obtain ⟨O, growing, tends⟩ := realOrdinaryTargetJets order P datum positive value analytic coeff request
  obtain ⟨working, grows, inside⟩ := Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood
    O (ball b r) isOpen_ball (mem_ball_self pos)
  exact ⟨working, growing.trans grows, inside, fun T => tends (T.weaken grows)⟩

#print axioms realOrdinaryTargetJets
#print axioms realOrdinaryLimit

end Hilbert16.CleanRoom
