import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.PacketComplexTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.InverseGraph
import Hilbert16.CleanRoom.Calculus.RequestedMainRaw
/-! # Selected old tail data at numerical owning inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {K : SheetComparisonTubeConstruction P branch.value}
  {T : PacketComplexTrialConstruction S room branch K}

/-- Read an original coefficient-tail entry from an actual history of
its own finite datum, using the retained mark and actual independent
input. Its selected tail evaluation must be defined at this point,
whether the use is an inner request or an outer owning use.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,971–1048,1068–1105`. -/
def SelectedOwningOldRead (L : OldImplicitTailLibrary S tails basis) (i : L.Index)
    (demand : PacketRequest m (n + q) k (Fin.append b u))
    (sign : Bool) (mark : Tag) (x : ComplexSpace ((n + q) + k)) : Prop :=
  let D := L.data i
  ∃ (h : D.availability.History) (w : ℂ),
    let state := D.availability.state h
    let T := state.family.test ()
    let ev := D.history_tail h ()
    demand.Refines state.request ∧
    RequestedMainRawAt T sign ⟨L.start i, 0⟩ w ∧ w ∈ ev.domain sign ⟨L.start i, 0⟩ ∧
    T.input w = x ∧ (ev.raw sign ⟨L.start i, 0⟩).lift = mark

/-- Coverage of finite operand tails on the very pairs admitted to the
fixed graph. Old demands are fixed before the source family. Both old
inputs are read on the numerical pair's own determinations, including a
terminal outer root, before forming a scalar pullback.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,971–1048,1068–1105`. -/
def OwningPairsCarryOperands
    (graph : LiftedImplicitGraph S room branch)
    (rooms : FiniteOwningRoomConstruction S room branch K T)
    (L : OldImplicitTailLibrary S tails basis)
    (tail : ∀ (_ : Fin s) (p : Fin (m + 1)), Space p.val → {j : L.Index // L.start j = p}) : Prop :=
  ∀ (request : PacketRequest m n k b) (budget : ℝ) (N : ℕ), K.order < N →
    ∃ demand : Fin s → PacketRequest m (n + q) k (Fin.append b u),
    ∀ (ι : Type) (tests : ControlledPacketTests F b
      (K.plan (T.prepare (rooms.prepare request budget) N)).working ι),
    tests.Covers (K.plan (T.prepare (rooms.prepare request budget) N)).comparisons →
    ∀ reference : RealImplicitReferenceFamily S room.problem branch tests,
    ∀ radius : ℝ, 0 < radius →
      ∃ (far : RateThreshold m) (M L₀ C p : ℝ) (start : ι → ℝ),
        1 ≤ M ∧ 1 ≤ L₀ ∧ 0 < C ∧ 0 < p ∧
        (∀ i, max (reference.start i) (tests.test i).workingAnchor ≤ start i) ∧
        (∀ e ∈ far.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
        ∀ i sign band z, z ∈ ((tests.test i).geometry.room sign band).fringe →
        start i < z.re → 0 < signedHeight sign z →
        tests.threshold.Ready (tests.test i).path z.re → far.Ready (tests.test i).path z.re →
        ∃ V : ActualFiniteOwningPair S room branch (tests.test i) sign band z budget
            (rooms.selected request budget sign band) N request.jetOrder K.tubeOrder M L₀ radius C p,
          Nonempty (ActualGraphRoomRepresentation graph V) ∧
          ∀ j : Fin s,
            (∀ α : Space band.val, (sign, (⟨band.castSucc, α⟩ : PacketLabel m)) ∈ request.labels →
              SelectedOwningOldRead L (tail j band.castSucc α).val (demand j)
                sign V.inner.chart.lift
                (ordinaryGraphInput ((tests.test i).input z) (V.innerRoot.value ((tests.test i).input z)))) ∧
            ∀ β : Space (owningTailStart band).val,
              ((sign, (⟨owningTailStart band, β⟩ : PacketLabel m)) ∈ request.labels ∨
                ∃ use ∈ request.domainUses, use.backgroundNode = none ∧ use.sign = sign ∧
                  use.owner = band ∧ use.label = ⟨owningTailStart band, β⟩) →
              SelectedOwningOldRead L (tail j (owningTailStart band) β).val (demand j)
                sign V.outer.lift
                (ordinaryGraphInput ((tests.test i).input z) (V.outer.outerRoot.value ((tests.test i).input z)))

/-- The numerically paid operand family also supplies the underlying
owning graph rooms, using precisely its selected pairs.
Source: `04-calculus.tex:971–1048,1068–1105`. -/
theorem OwningPairsCarryOperands.admission {graph : LiftedImplicitGraph S room branch}
    {rooms : FiniteOwningRoomConstruction S room branch K T}
    {L : OldImplicitTailLibrary S tails basis}
    {tail : ∀ (_ : Fin s) (p : Fin (m + 1)), Space p.val → {j : L.Index // L.start j = p}}
    (paid : OwningPairsCarryOperands graph rooms L tail) :
    ImplicitGraphRoomConstruction graph rooms := by
  constructor
  intro request budget N order ι tests covers reference radius positive
  obtain ⟨_, families⟩ := paid request budget N order
  obtain ⟨far, M, L₀, C, p, start, hM, hL, hC, hp, anchors, expressions, samples⟩ :=
    families ι tests covers reference radius positive
  refine ⟨far, M, L₀, C, p, start, hM, hL, hC, hp, anchors, expressions, ?_⟩
  intro i sign band z inside later height ready farther
  obtain ⟨pair, represented, _⟩ := samples i sign band z inside later height ready farther
  exact ⟨pair, represented⟩

#print axioms SelectedOwningOldRead
#print axioms OwningPairsCarryOperands
#print axioms OwningPairsCarryOperands.admission

end Hilbert16.CleanRoom
