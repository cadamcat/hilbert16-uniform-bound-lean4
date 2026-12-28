import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.SelectedOldAngularEstimates
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawSelections
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RawStorage
import Hilbert16.CleanRoom.RawSubsystem
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StackClosure
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.CleanRoom.Tools.JointLawStackReader
/-! # The graph and angular inputs of the finite stack calculation

On a list indexed by a positive history, the simultaneous pullbacks of its old raw
expressions solve each regular square, and the angular estimates of the stored slots are
the estimates of each positive result once that result is stored. A list which indexes no
positive history keeps the same two cases as separate inputs.
Source: `04-calculus.tex:197–241,494–605,825–1105`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StackCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open JointGrowth (ListedJoint)

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (source : RootCertificate P A)

/-- One graph is selected for a regular square before any list of old raw expressions. Every
list is evaluated once and pulled back on it with one joint law, the stored slots have the
calculated coefficients, and the new chart serves its frame.
Source: `04-calculus.tex:210–241,825–1105`; `05-elimination.tex:710–735`. -/
def JointPullbacks : Prop :=
  ∀ {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx), H.RawSolve idx reg

/-- Angular estimates of the stored slots of a positive history.
Source: `04-calculus.tex:197–205,494–605`. -/
def Angular : Prop :=
  ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    (H : StageHistory source Y B), SelectedOldAngularEstimates H

/-- Angular estimates of a positive formula on a list which indexes no positive history.
Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
def ExtraAngular : Prop :=
  ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    (H : RawStack source Y B), ¬ Nonempty (StageHistory source Y B) →
    ∀ f, Stage.wellFormed Y B f → ∀ ok : (H.packet f).isSome,
      ((H.packet f).get ok).Positive → AngularDatumLaw ((H.packet f).get ok).core

/-- The graph of a positive subsystem of a list which indexes no positive history, with the
remaining operands carried on that graph.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
def ExtraSolve : Prop :=
  ∀ {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B),
    ¬ Nonempty (StageHistory source Y B) →
    ∀ (idx : Fin q → Fin (d + 1)) (pos : ∀ i, (Y (idx i)).Positive)
      (reg : Stage.Regular (Stage.subsystem Y idx) Fin.succ),
      Stage.RawStep Y B idx (H.subsystem_ready idx pos) reg

variable {source}

/-- The simultaneous pullbacks give the regular systems of every positive history.
Source: `04-calculus.tex:210–241,943–1105`. -/
theorem regularSystems_of_pullbacks (pull : JointPullbacks source)
    {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B) : H.RegularSystems :=
  H.regular_of_raw (pull H)

/-- Every regular positive subsystem of a retained list is solved, with the whole list carried.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem systems_of_pullbacks (pull : JointPullbacks source) (extra : ExtraSolve source)
    {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B) : H.Systems := by
  refine H.systems_iff.mpr fun idx pos reg => ?_
  by_cases old : Nonempty (StageHistory source Y B)
  · obtain ⟨J⟩ := old
    have regular : Stage.Regular Y idx := reg
    exact pull J idx regular
  · exact extra H old idx pos reg

/-- A positive result has the angular estimates. On a positive history it is first stored,
and the estimate is read at its own slot of the enlarged history.
Source: `04-calculus.tex:197–241,494–605,1068–1105`. -/
theorem angular_of_slots (stage : Angular source) (extra : ExtraAngular source)
    {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    (H : RawStack source Y B) (f : PacketFormula (d + 1) N M K)
    (wf : Stage.wellFormed Y B f) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) : AngularDatumLaw ((H.packet f).get ok).core := by
  by_cases old : Nonempty (StageHistory source Y B)
  · obtain ⟨J⟩ := old
    obtain ⟨cut, _⟩ := H.storage f ok
    have result := stage (J.absorb f wf ok pos cut) (Fin.last (d + 1))
    let Q := (H.packet f).get ok
    have last : Stage.stored Y B f ok (Fin.last (d + 1)) = Q :=
      Fin.snoc_last (α := fun _ => RealPacketField Tag G N c) _ _
    have self (D : RealPacketField Tag G N c) (same : D = Q)
        (inside : Inside D.core Q.core.ordinaryDomain Q.core.freeDomain) :
        recut D.core Q.core.ordinaryDomain Q.core.freeDomain inside = Q.core := by
      subst D
      exact recut_self _ _
    have eq : (Stage.store Y B f ok cut (Fin.last (d + 1))).core = Q.core :=
      self _ last (cut.choose _)
    rw [eq] at result
    exact result
  · exact extra H old f wf ok pos

/-- The four graph and angular inputs complete the cases of the stack calculation, given the
local formation of the nonpolynomial operations and the ordinary moves.
Source: `04-calculus.tex:185–241,494–605,825–1105`. -/
theorem otherCases_of_graphs
    (formation : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack source Y B → PacketFormula.OtherFormation Y B)
    (moves : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack source Y B → ∀ {l : ℕ} {c' : Space l} (M : Move c c'), M.RawPull Y)
    (pull : JointPullbacks source) (stage : Angular source)
    (extraAngular : ExtraAngular source) (extraSolve : ExtraSolve source) : OtherCases source where
  localFormation := formation
  angular := angular_of_slots stage extraAngular
  ordinary H := H.ordinary_of_pull (moves H)
  solve := systems_of_pullbacks pull extraSolve

/-- The formula calculation of an origin whose prepared source has these inputs.
Source: `04-calculus.tex:141–158,185–241,1068–1105`; `05-elimination.tex:48–67,120–131`. -/
theorem closure_of_graphs {root : RootCertificate P A} (joint : ListedJoint)
    (formation : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack root.prepared Y B → PacketFormula.OtherFormation Y B)
    (moves : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack root.prepared Y B → ∀ {l : ℕ} {c' : Space l} (M : Move c c'), M.RawPull Y)
    (pull : JointPullbacks root.prepared) (stage : Angular root.prepared)
    (extraAngular : ExtraAngular root.prepared) (extraSolve : ExtraSolve root.prepared) :
    Packages.FormulaPacketClosure root :=
  closure joint (otherCases_of_graphs formation moves pull stage extraAngular extraSolve)

#print axioms regularSystems_of_pullbacks
#print axioms systems_of_pullbacks
#print axioms angular_of_slots
#print axioms otherCases_of_graphs
#print axioms closure_of_graphs

end Hilbert16.CleanRoom.StackCases
