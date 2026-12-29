import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
/-!
# Bounds and sources under equality of packet cores
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Core equality preserves the numerical raw jets of an evaluation. -/
@[simp] theorem evaluationCastCore_raw_jet {T : PacketTest F n b R}
    (h : D = C) (E : PacketEvaluation D T) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((evaluationCastCore h E).raw sign α).jet word z = (E.raw sign α).jet word z := by
  subst D
  rfl

/-- Core equality preserves the raw defect in either direction. -/
@[simp] theorem evaluationCastCore_raw_defect {T : PacketTest F n b R}
    (h : D = C) (E : PacketEvaluation D T) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) (z : ℂ) :
    liftedDefect ((evaluationCastCore h E).raw sign α) word direction z =
      liftedDefect (E.raw sign α) word direction z := by
  subst D
  rfl

/-- Read differentiated bounds on an equal core. -/
def boundsCastCore (h : D = C) {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation D (T.test i)} (B : DifferentiatedPacketBounds T E) :
    DifferentiatedPacketBounds T (fun i => evaluationCastCore h (E i)) := by
  subst D
  exact B

@[simp] theorem boundsCastCore_threshold (h : D = C) {ι : Type}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation D (T.test i)}
    (B : DifferentiatedPacketBounds T E) : (boundsCastCore h B).threshold = B.threshold := by
  subst D
  rfl

/-- Return a transported source index to its original core, keeping its position literally. -/
def sourceIndexUncastCore (h : D = C) {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation D (T.test i)} (B : DifferentiatedPacketBounds T E)
    (src : PacketSourceIndex (boundsCastCore h B).toUniformPacketBounds) :
    PacketSourceIndex B.toUniformPacketBounds where
  member := src.member
  sign := src.sign
  band := src.band
  atom := h.symm ▸ src.atom
  requested := by subst D; exact src.requested
  word := src.word
  word_requested := src.word_requested
  direction := src.direction
  index := by subst D; exact src.index

/-- Returning to the original core changes neither activity nor numerical source data. -/
theorem sourceIndexUncastCore_data (h : D = C) {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation D (T.test i)} (B : DifferentiatedPacketBounds T E)
    (src : PacketSourceIndex (boundsCastCore h B).toUniformPacketBounds) :
    (sourceIndexUncastCore h B src).active = src.active ∧
    (sourceIndexUncastCore h B src).term.value = src.term.value ∧
    (sourceIndexUncastCore h B src).term.cost = src.term.cost ∧
    (sourceIndexUncastCore h B src).term.costLower = src.term.costLower ∧
    (sourceIndexUncastCore h B src).term.precision = src.term.precision ∧
    (sourceIndexUncastCore h B src).term.prefactor = src.term.prefactor ∧
    (sourceIndexUncastCore h B src).term.mechanism.joinIndex = src.term.mechanism.joinIndex := by
  subst D
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Uniform source constants are unchanged by a core cast. -/
theorem boundsCastCore_source_data (h : D = C) {ι : Type}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation D (T.test i)}
    (B : DifferentiatedPacketBounds T E) :
    (boundsCastCore h B).sourcePrecision = B.sourcePrecision ∧
    (boundsCastCore h B).sourceCount = B.sourceCount ∧
    (boundsCastCore h B).constant = B.constant ∧
    (boundsCastCore h B).joinReserve = B.joinReserve := by
  subst D
  exact ⟨rfl, rfl, rfl, rfl⟩

end Hilbert16.FramePolynomial
