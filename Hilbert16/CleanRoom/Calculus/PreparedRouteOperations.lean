import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationFromPreparedRecord
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The recorded output of a formula operation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {X : Fin (s + 1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}
  {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop} {K : PacketCore Tag F n b}

/-- A completed operation has its calculated value and coefficient rule
on the returned room. Its operand recuts and the new final member form
one recorded list. Source: `04-calculus.tex:185–241,407–432,561–586,623–652`. -/
def RouteOperationDone (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (X : Fin (s + 1) → PacketCore Tag F n b) (A : PacketRegimeWitness (X 0))
    (v : Space (n + k) → ℝ) (spec : PacketCore Tag F n b → Prop) (K : PacketCore Tag F n b) : Prop :=
  PacketRestriction (X 0) K ∧
    (∃ h : ∀ i, Inside (X i) K.ordinaryDomain K.freeDomain,
      JointGrowth.RecordedAppend X K h ∨
      PreparedRecorded LaterWords (recut (X 0) K.ordinaryDomain K.freeDomain (h 0))
        (Fin.snoc (fun i => recut (X i) K.ordinaryDomain K.freeDomain (h i)) K)) ∧
    (∀ x ∈ K.realDomain, K.realFunction x = (v x : ℂ)) ∧
    (PacketFormula.BoundedNear A.point b v → K.tree.array.IsPositive) ∧ spec K

variable {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The old completed operation keeps its actual append and cut. -/
theorem RouteOperationDone.of_legacy (old : Done X A v spec K) : RouteOperationDone LaterWords X A v spec K := by
  obtain ⟨cut, ⟨inside, record⟩, actual, positive, rule⟩ := old
  exact ⟨cut, ⟨inside, Or.inl record⟩, actual, positive, rule⟩

/-- The formed record and the real formula agree on the same returned room. -/
theorem RouteOperationDone.of_prepared (cut : PacketRestriction (X 0) K)
    (inside : ∀ i, Inside (X i) K.ordinaryDomain K.freeDomain)
    (record : PreparedRecorded LaterWords (recut (X 0) K.ordinaryDomain K.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) K.ordinaryDomain K.freeDomain (inside i)) K))
    (actual : ∀ x ∈ K.realDomain, K.realFunction x = (v x : ℂ))
    (positive : PacketFormula.BoundedNear A.point b v → K.tree.array.IsPositive) (rule : spec K) :
    RouteOperationDone LaterWords X A v spec K :=
  ⟨cut, ⟨inside, Or.inr record⟩, actual, positive, rule⟩

/-- Realization reads the complex test laws of the actual final member. -/
theorem RouteOperationDone.output (done : RouteOperationDone LaterWords X A v spec K) : UniformDatumLaw K := by
  obtain ⟨_, ⟨inside, record⟩, _⟩ := done
  rcases record with old | prepared
  · simpa only [Fin.snoc_last] using old.1.uniform (Fin.last (s + 1))
  · simpa only [Fin.snoc_last] using prepared.uniform (Fin.last (s + 1))

theorem RouteOperationDone.complex (done : RouteOperationDone LaterWords X A v spec K) : ComplexDatumLaw K := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := done.output
  exact ⟨datum, path, start, rebase, growth⟩

/-- A completed operation gives the selected real field on its own room. -/
def RouteOperationDone.field (done : RouteOperationDone LaterWords X A v spec K) :
    RealPacketField Tag F n b :=
  realize K done.complex fun x hx => by rw [done.2.2.1 x hx, Complex.ofReal_im]

theorem RouteOperationDone.field_value (done : RouteOperationDone LaterWords X A v spec K) :
    EqOn done.field.value v K.realDomain :=
  fun x hx => (congrArg Complex.re (done.2.2.1 x hx)).trans (Complex.ofReal_re _)

#print axioms RouteOperationDone.of_legacy
#print axioms RouteOperationDone.of_prepared
#print axioms RouteOperationDone.output
#print axioms RouteOperationDone.field_value

end Hilbert16.CleanRoom.Calculation
