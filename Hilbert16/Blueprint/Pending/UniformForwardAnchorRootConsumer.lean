import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagCalculus.RealAnchorInterpolation
import Hilbert16.RootTargets.RootJoint
import Hilbert16.Blueprint.FlagCalculus.CompatibleContourProofs
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.FlagCalculus.InterpolantRealBounds
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.OneScaleReanchoring
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.FlagCalculus.BandCompatibilityWitness
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.Blueprint.FlagCalculus.GeometryPathTransport
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.Blueprint.FlagCalculus.InterpolantStripReturn
import Hilbert16.PacketCalculus.CoveredSourceDomain
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.Pending.UniformAnchorLogBound
namespace Hilbert16.Blueprint

/-- Joint G1+G4 root consumer: from the packet data's own uniform forward anchor
production at the root request (whose backstep was fixed in advance from the
production's real rate constant) and a target sequence `T`, construct
`S : RootAnchorSupply D T` and `J : RootJointFamily S` on the SAME original
family `I`, returning the request/family/evaluation/index identities together
with `UniformAnchorGeometry S.tests` and `S.tests.family.UniformForwardThresholds`
(and `J.A.UniformForwardThresholds`).
Source: 03-separation.tex:78–112,1335–1374; 04-calculus.tex:34–77. -/
theorem root_joint_family_of_uniform_forward_anchor_production
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C)
    (T : PacketTargets C
      (D.plan (Hilbert16.RootTargets.rootRequest D)).working) :
    ∃ (S : Hilbert16.RootTargets.RootAnchorSupply D T)
      (J : Hilbert16.RootTargets.RootJointFamily S),
      J.Rq = (D.plan (Hilbert16.RootTargets.rootRequest D)).working ∧
      HEq J.A S.tests.family ∧ HEq J.E S.tests.evaluation ∧ J.idx = id ∧
      Nonempty (UniformAnchorGeometry S.tests) ∧
      S.tests.family.UniformForwardThresholds ∧
      J.A.UniformForwardThresholds := by
  open Hilbert16.RootTargets in
  obtain ⟨I, ⟨B⟩, ⟨G⟩, hforward, hrate, _, history, hhist⟩ :=
    D.uniform_forward_anchors.produce (rootRequest D) T
  let S : RootAnchorSupply D T := {
    tests := I
    history := history
    request := fun q => (hhist q).1
    test_heq := fun q => (hhist q).2.1
    lift_eq := fun q => (hhist q).2.2.1
  }
  have hfb : C.firstBand = T.firstBand :=
    Fin.ext (C.firstBand_zero.trans T.firstBand_zero.symm)
  let J : RootJointFamily S := {
    Rq := (D.plan (rootRequest D)).working
    idx := id
    idx_strict := strictMono_id
    A := I.family
    E := I.evaluation
    B := B
    polylogPower := G.polylogPower
    polylog_bound := G.polylog_bound
    bufferPower := G.bufferPower
    buffer_bound := G.buffer_bound
    sideWeight := G.sideWeight
    side_weight_bound := G.side_weight_bound
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    epsilon_fixed := G.epsilon_fixed
    rateConstant := D.uniform_forward_anchors.rateConstant
    rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
    rate_bound := hrate
    backstep_gap := rootRequest_working_gap_unit D
    hlabel := fun sign => emptyJoinRoot_working_label D sign
    hzeroth := emptyJoinRoot_working_zeroth D
    hfirst := fun slot => emptyJoinRoot_working_first D slot
    hsideweight := emptyJoinRoot_working_sideWeight D
    hjetorder := emptyJoinRoot_working_jetOrder D
    anchor_eq := fun _ => rfl
    input_eq := fun _ => rfl
    lift_eq := fun _ => rfl
    anchor_room := fun q sign => hfb ▸ I.anchor_room q sign
    target_room := fun q => T.ordinary_range (I.subsequence q)
  }
  exact ⟨S, J, rfl, HEq.rfl, HEq.rfl, rfl, ⟨G⟩, hforward, hforward⟩

end Hilbert16.Blueprint
