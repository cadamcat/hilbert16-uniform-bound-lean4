import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Selecting the independent inputs of the solved chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T S : Type} {m k n l : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {C : PacketCore T F n b}

/-- Only a tail need enter the room of the graph or the ordinary
substitution. The old independent free values suffice to select
a regime there. Source: `04-calculus.tex:223–241,675–687,943–953`. -/
theorem regimeAt_of_free_tail (A : PacketRegimeWitness C) (D : PacketCore S F l c)
    (x : ℕ → Space (l + k)) (inside : ∀ᶠ a in atTop, x a ∈ D.realDomain)
    (ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 c))
    (free : ∀ a i, x a (Fin.natAdd l i) = A.point a (Fin.natAdd n i)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D (x ∘ s) := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp inside
  let shift := fun a => a + N
  have grow : StrictMono shift := fun _ _ hab => Nat.add_lt_add_right hab _
  obtain ⟨s,strict,reg⟩ := regimeAt_of_free (reindex A shift grow) D (x ∘ shift)
    (fun a => tail _ (Nat.le_add_left _ _)) (ord.comp grow.tendsto_atTop)
    (fun a => free (shift a))
  exact ⟨shift ∘ s,grow.comp strict,reg⟩

variable {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {y : Space N} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append y u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The real branch is evaluated on the independent inputs of
the old anchors. The old unknown need not be a solution at these
points. Source: `04-calculus.tex:675–687,943–953`. -/
theorem Stage.Solution.selected_regime {indices : Fin q → Fin (d + 1)}
    {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}
    (J : Stage.Solution Y indices ready reg) (B : PacketRegimeWitness (Y 0).core) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt (J.scalar 0).core
      (fun a => eraseGraphState (B.point (s a))) := by
  refine regimeAt_of_free_tail B (J.scalar 0).core
    (fun a => eraseGraphState (B.point a)) (J.domain_tail B) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [eraseGraphState,Fin.append_left] using
      tendsto_pi_nhds.mp B.ordinary_converges (Fin.castAdd q i)
  · intro a i
    exact Fin.append_right _ _ _

/-- The selected graph with its simultaneous raw pullbacks gives
the entire regular-system arm, including the reindexed regime.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem StageHistory.regular_of_raw (H : StageHistory source Y B)
    (raw : ∀ (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices),
      H.RawSolve indices reg) : H.RegularSystems := by
  intro indices reg
  have h := raw indices reg
  have ok := H.solve_of_raw indices reg h
  exact ⟨h,ok,((Stage.solveWithRaws Y B indices H.ready reg).get ok).selected_regime B⟩

#print axioms Stage.Solution.selected_regime
#print axioms StageHistory.regular_of_raw

end Hilbert16.CleanRoom
