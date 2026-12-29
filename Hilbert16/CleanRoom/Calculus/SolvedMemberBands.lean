import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
/-! # The nodes of the bands of one member at an old answer

The node of one band of a member is paid at an old answer when its demands lie in some old items whose nodes are paid, the labels which
the node reads are among the old items, and the steps it reads are paid: those of the owning symbols at the zero prefix and of the
equations at the zero prefix at budget one, and those of the old transitions of its demands at the budgets of the node. The steps are
paid where the old members ask their transitions.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004,1009–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

/-- The zero labels of the owning symbols of one band. -/
def ownerLabels (j : Fin m) : Finset (Source m q × FlagExponent m) := by
  classical
  exact Finset.univ.image fun y : Fin q × Bool => (Source.symbol j y.1 y.2, 0)

theorem mem_ownerLabels {j : Fin m} {y : Source m q × FlagExponent m} (h : y ∈ ownerLabels j) :
    ∃ (i : Fin q) (im : Bool), y = (Source.symbol j i im, 0) := by
  classical
  obtain ⟨⟨i, im⟩, -, rfl⟩ := Finset.mem_image.mp h
  exact ⟨i, im, rfl⟩

theorem transitionLabels_empty : transitionLabels (∅ : Finset (OldItem m q)) = ∅ := by
  classical
  unfold transitionLabels
  exact Finset.biUnion_empty

theorem eq_of_mem_transitionLabels_singleton {x : OldItem m q} {y : Source m q × FlagExponent m} (h : y ∈ transitionLabels {x}) :
    ∃ B, x = .transition y.1 y.2 B := by
  classical
  unfold transitionLabels at h
  rw [Finset.singleton_biUnion] at h
  cases x with
  | raw s ν => exact absurd h (Finset.notMem_empty _)
  | transition s ν B =>
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨B, rfl⟩

variable {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

namespace SheetService

variable {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

end SheetService

end Hilbert16.CleanRoom.Series
