import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawAnchor
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawRegime
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RawSubsystem
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The common chart and retained sequence of each raw operation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d q s : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
  {Z : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
  {W : PacketRegimeWitness (Z 0).core}

/-- There is no separate requirement on the reference sequences
of a raw substitution. The constructed common product gives the
subsequence, with all original free inputs retained.
Source: `04-calculus.tex:223–241,1068–1105,1121–1133`. -/
theorem RawStack.ordinary_iff (H : RawStack source Y B) :
    H.Ordinary ↔
      (∀ {l' : ℕ} {b' : Space l'} (M : Move c b'), M.RawPull Y) ∧
      ∀ (U : Set (Space l)) (V : Set (Space K)), Inside (Y 0).core U V →
        (∀ a, B.point a ∈ productSet U V) → Stage.cuttable Y U V := by
  constructor
  · intro h
    exact ⟨fun {_ _} M => (h.1 M).choose,h.2⟩
  · rintro ⟨built,cut⟩
    exact ⟨fun {_ _} M => ⟨built M,(built M).selected_regime B⟩,cut⟩

/-- Only the next graph calculation on the selected subsystem
remains. The previous stack supplies the positive problem and the
pullbacks select the next real regime.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem RawStack.systems_iff (H : RawStack source Z W) :
    H.Systems ↔ ∀ (idx : Fin q → Fin (d+1)) (pos : ∀ j, (Z (idx j)).Positive)
      (reg : Stage.Regular (Stage.subsystem Z idx) Fin.succ),
      Stage.RawStep Z W idx (H.subsystem_ready idx pos) reg := by
  constructor
  · intro h idx pos reg
    exact (h idx pos reg).choose_spec.choose
  · intro built idx pos reg
    refine ⟨H.subsystem_ready idx pos,built idx pos reg,?_⟩
    intro size fs formed
    exact ((built idx pos reg).library fs formed).selected_regime W

theorem StageHistory.carried_regime (H : StageHistory source Z W)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Z idx)
    (ok : (Stage.solveWithRaws Z W idx H.ready reg).isSome)
    (fs : Fin s → PacketFormula (d+1) (l+q) M K) (formed : (Stage.evaluateList Z W fs).isSome) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      RegimeAt ((H.rawLibrary idx reg ok fs formed).slots 0).core
        (fun a => eraseGraphState (W.point (sub a))) :=
  (H.rawLibrary idx reg ok fs formed).selected_regime W

#print axioms RawStack.ordinary_iff
#print axioms RawStack.systems_iff
#print axioms StageHistory.carried_regime

end Hilbert16.CleanRoom
