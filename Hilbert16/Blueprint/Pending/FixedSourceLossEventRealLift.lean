import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftMechanismIndices
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.RealLiftSourceLossData
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

/-- The copied source uses the original mechanism, read back in the new core.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
private theorem packetSourceIndex_reselect_mechanism
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {L : Space (n + k) → Tag}
    {hL : Set.EqOn L C.realLift C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (U.reselectRealLift C L hL)) :
    s.term.mechanism =
      ((s.toOriginalRealLift C L hL).term.mechanism).reselectRealLift C L hL :=
  rfl

/-- The selected join index is unchanged by copying the mechanism.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
private theorem packetSourceIndex_reselect_joinIndex
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {L : Space (n + k) → Tag}
    {hL : Set.EqOn L C.realLift C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (U.reselectRealLift C L hL)) :
    s.term.mechanism.joinIndex =
      (s.toOriginalRealLift C L hL).term.mechanism.joinIndex :=
  (sourceMechanism_reselect_indices C L hL
    (s.toOriginalRealLift C L hL).term.mechanism).2

/-- A cutoff certificate on the copied mechanism is that same cutoff on the
original mechanism. Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
private theorem packetSourceIndex_reselect_cutoff
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {L : Space (n + k) → Tag}
    {hL : Set.EqOn L C.realLift C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (U.reselectRealLift C L hL))
    {c r hr hd hl cos hc}
    (hmech : s.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc) :
    (s.toOriginalRealLift C L hL).term.mechanism =
      (SourceMechanism.cutoff c r hr hd hl cos hc).toOriginalRealLift C L hL :=
  (sourceMechanism_reselect_indices C L hL
      (s.toOriginalRealLift C L hL).term.mechanism).1.symm.trans
    (congrArg (SourceMechanism.toOriginalRealLift C L hL)
      ((packetSourceIndex_reselect_mechanism s).symm.trans hmech))

/-- An active point of a copied source is active for the original source: the atom is read
back with the same demands, and the values agree.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
private theorem packetSourceIndex_reselect_active
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {L : Space (n + k) → Tag}
    {hL : Set.EqOn L C.realLift C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (U.reselectRealLift C L hL)) {z : ℂ} (hz : z ∈ s.active) :
    z ∈ (s.toOriginalRealLift C L hL).active := by
  refine ⟨⟨hz.1.1, ?_⟩, hz.2⟩
  have hd := hz.1.2
  change (A.test s.member).SourceDemandAt (s.atom.toOriginalRealLift C L hL) z
  revert hd
  generalize s.atom = a
  intro hd
  cases a <;> exact hd

/-- Copied sources keep all ten numerical loss bounds at the same level,
constant and threshold. Jets, active sets, costs, precision and selected join
costs are the original data.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,147–158,407–489. -/
private def NumericalSourceLossBounds.reselectRealLift
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    {D : FixedSourceLossData A E U} {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds A E U D epsilon K H) :
    NumericalSourceLossBounds A (fun i => (E i).reselectRealLift C L hL)
      (U.reselectRealLift C L hL) (D.reselectRealLift C L hL) epsilon K H where
  cost_large := fun s z hz hready =>
    B.cost_large (s.toOriginalRealLift C L hL) z (packetSourceIndex_reselect_active s hz) hready
  cutoff_raw_loss := fun s hjoin sign α word hw z hz hready hdem hdom =>
    B.cutoff_raw_loss (s.toOriginalRealLift C L hL)
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      sign α word hw z (packetSourceIndex_reselect_active s hz) hready hdem hdom
  cutoff_background_raw_loss := fun s hjoin sign j α l hl word hw z hz hready hdem hdom =>
    B.cutoff_background_raw_loss (s.toOriginalRealLift C L hL)
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      sign j α l hl word hw z (packetSourceIndex_reselect_active s hz) hready hdem hdom
  cutoff_background_loss := fun s hjoin l word hw z hz hready =>
    B.cutoff_background_loss (s.toOriginalRealLift C L hL)
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      l word hw z (packetSourceIndex_reselect_active s hz) hready
  cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hw z hz hready =>
    B.cutoff_rule_loss (s.toOriginalRealLift C L hL) c r hr hd hl cos hc
      (packetSourceIndex_reselect_cutoff s hmech) word hw z
      (packetSourceIndex_reselect_active s hz) hready
  cutoff_normalization_loss := fun s hjoin r hr hband word hw z hz hready =>
    B.cutoff_normalization_loss (s.toOriginalRealLift C L hL)
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      r hr hband word hw z (packetSourceIndex_reselect_active s hz) hready
  cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom =>
    B.cutoff_scale_loss (s.toOriginalRealLift C L hL)
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      sign j l hjl z (packetSourceIndex_reselect_active s hz) hready hroom
  join_normalization_loss := fun s j hjoin r hr hband word hw z hz hready hcol =>
    B.join_normalization_loss (s.toOriginalRealLift C L hL) j
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      r hr hband word hw z (packetSourceIndex_reselect_active s hz) hready hcol
  later_join_normalization_loss := fun s j hjoin r hr hlt word hw z hz hready hdom =>
    B.later_join_normalization_loss (s.toOriginalRealLift C L hL) j
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      r hr hlt word hw z (packetSourceIndex_reselect_active s hz) hready hdom
  join_factor_loss := fun s j hjoin z hz hready =>
    B.join_factor_loss (s.toOriginalRealLift C L hL) j
      ((packetSourceIndex_reselect_joinIndex s).symm.trans hjoin)
      z (packetSourceIndex_reselect_active s hz) hready

/-- Reuse each numerical loss event at the same positive level, additive
constant and threshold. Read every copied source index in the original core;
its member, active set, cost, precision and numerical jets are unchanged.
The mechanism-index certificate transports cutoff and selected-join guards.
The fixed normalization, join weight and reserve were copied before the level.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,147–158,407–489. -/
theorem fixedSourceLossEvent_reselectRealLift
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    (h : FixedSourceLossEvent A E U D) :
    FixedSourceLossEvent A (fun i => (E i).reselectRealLift C L hL)
      (U.reselectRealLift C L hL) (D.reselectRealLift C L hL) := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, htail⟩ := h epsilon hε
  refine ⟨K₀, H₀, hallowed, ?_⟩
  intro K H hK hH
  obtain ⟨hKnn, hbounds⟩ := htail K H hK hH
  refine ⟨hKnn, ?_⟩
  intro hcmp
  exact (hbounds hcmp).reselectRealLift C L hL

end Hilbert16.Blueprint
