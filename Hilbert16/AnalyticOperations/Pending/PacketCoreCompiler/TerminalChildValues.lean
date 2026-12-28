import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PositiveChildValues
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalInputJets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
/-! # Ordinary coefficient bounds for actual terminal transition children -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra
  Hilbert16.ExponentialMonomial Set Metric

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Any terminal label retains its exact ordinary coefficient jet. -/
theorem terminal_label_evaluation_jet_eq {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) (h : α.1.val = m)
    {z : ℂ} (hz : z ∈ E.domain sign α)
    (ho : T.ordinary.value z ∈ (C.coefficient sign (castLeaf α h)).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign α).jet word z = complexIndependentJet word
      (fun y => (C.coefficient sign (castLeaf α h)).value (ordinaryProjection y)) (T.input z) := by
  have hleaf : α = PacketLabel.leaf m (castLeaf α h) := by
    rcases α with ⟨d, c⟩
    have hd : d = Fin.last m := Fin.ext h
    subst hd
    rfl
  exact (congrArg (fun β => (E.raw sign β).jet word z) hleaf).trans
    (terminal_evaluation_jet_eq E sign (castLeaf α h) (hleaf ▸ hz) ho word)

/-- The finite ordinary leaves used by a planned terminal transition,
including its zero child whether or not that child is retained. -/
def plannedTerminalLeaves (P : PlannedPacketRequest C R) : Finset (Bool × Space m) := by
  classical
  exact P.working.transitions.toFinset.attach.biUnion fun q =>
    if hlast : q.val.band.val + 1 = m then
      (insert 0 (P.truncation q.val (List.mem_toFinset.mp q.property)).terms).image
        (fun a => (q.val.sign, castLeaf
          (PacketLabel.child q.val.band q.val.prefixValues a) hlast))
    else ∅

/-- Every retained terminal child, and the zero child, belongs to the
finite coefficient request before any controlled family is selected. -/
theorem mem_plannedTerminalLeaves (P : PlannedPacketRequest C R)
    (t : TransitionRequest m) (ht : t ∈ P.working.transitions)
    (hlast : t.band.val + 1 = m) (a : ℝ)
    (ha : a = 0 ∨ a ∈ (P.truncation t ht).terms) :
    (t.sign, castLeaf (PacketLabel.child t.band t.prefixValues a) hlast) ∈
      plannedTerminalLeaves P := by
  classical
  apply Finset.mem_biUnion.mpr
  let q : ↥P.working.transitions.toFinset := ⟨t, List.mem_toFinset.mpr ht⟩
  refine ⟨q, Finset.mem_attach _ _, ?_⟩
  rw [dif_pos hlast]
  exact Finset.mem_image.mpr ⟨a, Finset.mem_insert.mpr ha, rfl⟩

/-- Original terminal evaluation jets have a common finite bound near the
ordinary germ. Their original evaluation domains remain explicit. -/
theorem planned_terminal_child_jet_bounds (P : PlannedPacketRequest C R)
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ radius M : ℝ, 0 < radius ∧ 0 < M ∧
      ∀ {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
        (E : PacketEvaluation C T) (t : TransitionRequest m) (ht : t ∈ P.working.transitions)
        (hlast : t.band.val + 1 = m) (a : ℝ),
        (a = 0 ∨ a ∈ (P.truncation t ht).terms) → ∀ word ∈ words, ∀ z,
        z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a) →
        dist (T.ordinary.value z) (fun j => (b j : ℂ)) < radius →
        ‖(E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet word z‖ ≤ M := by
  obtain ⟨radius, M, hradius, hM, hdom, hbound⟩ :=
    exists_finite_terminal_jet_bounds (fun _ : Unit => C) (plannedTerminalLeaves P) words
  refine ⟨radius, M, hradius, hM, ?_⟩
  intro Q T E t ht hlast a ha word hw z hz hord
  have hl := mem_plannedTerminalLeaves P t ht hlast a ha
  have hzball : T.ordinary.value z ∈ closedBall (fun j => (b j : ℂ)) radius :=
    mem_closedBall.mpr hord.le
  rw [terminal_label_evaluation_jet_eq E t.sign _ hlast hz (hdom () _ _ hl hzball) word]
  apply hbound () _ _ hl word hw
  have hproj : ordinaryProjection (T.input z) = T.ordinary.value z := by
    funext j
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  rwa [hproj]

/-- A bounded terminal child pays its full original support gap. No
next-band growth or side-weight demand is needed at the last band. -/
theorem terminal_weighted_child_value_bound {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (a c M : ℝ) (hgap : c ≤ a) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hchild : ‖(E.raw sign (PacketLabel.child j α a)).jet [] z‖ ≤ M) :
    ‖weightedRawChildJet E sign j α a [] z‖ ≤
      M * Real.exp (-c * ((T.geometry.determination sign j).scale j z).re) := by
  rw [weightedRawChildJet_nil E sign j α a hz, norm_mul, Complex.norm_exp]
  have hre : (-(a : ℂ) * (T.geometry.determination sign j).scale j z).re =
      -a * ((T.geometry.determination sign j).scale j z).re := by simp
  rw [hre, mul_comm]
  have hphase := ((T.geometry.scale_re_positive le_rfl hz)).le
  have hM : 0 ≤ M := (norm_nonneg _).trans hchild
  exact (mul_le_mul_of_nonneg_right hchild (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM)

end Hilbert16.AnalyticOperations
