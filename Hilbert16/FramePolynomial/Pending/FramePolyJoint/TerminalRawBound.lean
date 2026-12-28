import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalJetAgreement
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
/-!
# Uniform terminal raw bounds on the ordinary coefficient room

Source: 03-separation.tex:62–92; 04-calculus.tex:95–109,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T context source bands

/-- All terminal jets at requested occurrences have a common bound.
The ordinary room includes the compact coefficient domain for every
terminal label and every terminal use.
Source: 04-calculus.tex:95–109,245–313,407–429. -/
theorem framePolyLeafRaw_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ι) (sign : Bool) (ν : Space m),
      R.RequestedMainLabel sign (PacketLabel.leaf m ν) → ∀ word ∈ R.derivatives, ∀ z : ℂ,
      z ∈ (Output i).domain sign (PacketLabel.leaf m ν) →
      logPlusNorm (((Output i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  classical
  let Rc := polyTransitionClosure A p R
  let K : Set (ComplexSpace n) :=
    Metric.closedBall (fun j => (b j : ℂ)) (2 * polySourceRadius A p Rc)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hlargerK : (polyOrdinarySourceRoom A p Rc).larger ⊆ K :=
    polyOrdinarySourceRoom_larger_subset_closedBall A p Rc
  have hOK : ∀ w ∈ O.ordinary.larger, w ∈ K := fun w hw =>
    hlargerK ((hsrc.trans hXO).2.2.2.2.2.2.2.2.2.2.2.2.1 hw)
  have hKdom : ∀ (sign : Bool) (α : PacketLabel m) (hα : α.1.val = m), R.RequestedMainLabel sign α →
      K ⊆ (polyTerminalCoefficient A p sign (castLeaf α hα)).domain := by
    intro sign α hα hν w hw
    rcases hν with hν | ⟨v,hv,hbg,rfl,rfl,_⟩
    · have hmem : polyLabelUse C (sign, α) ∈ polyTerminalSources C Rc :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr
          ((polyTransitionClosure_refines A p R).1 hν), rfl⟩)
      have h := closedBall_polySourceRadius_subset A p Rc
        (List.mem_append_left _ (List.mem_map_of_mem hmem)) hw
      rw [polyTerminalUseDomain_leaf A p _ rfl hα] at h
      exact h
    · have hmem : v ∈ polyTerminalSources C Rc :=
        List.mem_append_left _ ((polyTransitionClosure_refines A p R).2.2.2.1 v hv)
      have h := closedBall_polySourceRadius_subset A p Rc
        (List.mem_append_left _ (List.mem_map_of_mem hmem)) hw
      rw [polyTerminalUseDomain_leaf A p v hbg hα] at h
      exact h
  let f : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)) → ℝ := fun x =>
    if hx : R.RequestedMainLabel x.1.1 x.1.2 ∧ x.1.2.1.val = m then
      max 1 (ordinaryCoefficient_jet_bounded (k := k)
        (polyTerminalCoefficient A p x.1.1 (castLeaf x.1.2 hx.2)) hK
        (hKdom x.1.1 x.1.2 hx.2 hx.1) x.2).choose
    else 1
  have hf1 : ∀ x, 1 ≤ f x := by
    intro x
    dsimp only [f]
    split
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨∑ x ∈ polyGrowthLabels R ×ˢ R.derivatives, Real.log (f x),
    Finset.sum_nonneg fun x _ => Real.log_nonneg (hf1 x), ?_⟩
  intro i sign ν hν word hw z hd
  have hxm : (PacketLabel.leaf m ν).1.val = m := rfl
  have hzroom : ∃ j, z ∈ ((T.test i).geometry.room sign j).domain := by
    have h := hd.1.1.2
    unfold polyLabelRoom at h
    split at h
    · rename_i hlt
      exact absurd hlt (by simp [PacketLabel.leaf])
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact ⟨j, (T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hRO) hj⟩
  obtain ⟨j, hzj⟩ := hzroom
  have hordK : (T.test i).ordinary.value z ∈ K :=
    hOK _ ((T.test i).room_ordinary_range hzj).2
  have hproj : ordinaryProjection ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext j'
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  have hspec := (ordinaryCoefficient_jet_bounded (k := k)
    (polyTerminalCoefficient A p sign (castLeaf (PacketLabel.leaf m ν) hxm)) hK
    (hKdom sign _ hxm hν) word).choose_spec ((T.test i).input z) (by rw [hproj]; exact hordK)
  have hfx : f ((sign, PacketLabel.leaf m ν), word) = max 1 (ordinaryCoefficient_jet_bounded (k := k)
      (polyTerminalCoefficient A p sign (castLeaf (PacketLabel.leaf m ν) hxm)) hK
      (hKdom sign _ hxm hν) word).choose := by
    dsimp only [f]
    rw [dite_eq_left ⟨hν, hxm⟩]
  have hle : logPlusNorm (((Output i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤
      Real.log (f ((sign, PacketLabel.leaf m ν), word)) := by
    rw [framePoly_leaf_jet_eq A p (Output i) sign _ hxm word hd]
    unfold logPlusNorm
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ?_
    rw [hfx]
    exact max_le_max le_rfl hspec
  exact hle.trans (Finset.single_le_sum (f := fun x => Real.log (f x))
    (fun x _ => Real.log_nonneg (hf1 x)) (Finset.mem_product.mpr ⟨mem_polyGrowthLabels hν, hw⟩))

end Hilbert16.FramePolynomial
