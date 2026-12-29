import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.SourcePayments
/-! # What the old answer pays for one atlas, from the payments of the packets

The packets of all sources and the zero prefixes of the backgrounds are paid on the served trials, each at its own threshold and
constants. Together they are what the old answer pays for one atlas, at one threshold.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

section Jets

variable {sign : Bool} {j : Fin m}

/-- The transitions of a node with some derivatives hold with fewer. -/
theorem NodeTransitions.mono_jets {g : GraphNode G sign j} {Z : Finset (Source m q × FlagExponent m)} {β : ℝ} {N₀ N₁ : ℕ} {K : ℝ}
    (h : NodeTransitions symbols A₀ clean g Z β N₁ K) (le : N₀ ≤ N₁) : NodeTransitions symbols A₀ clean g Z β N₀ K :=
  fun x hx at' hν => by
    obtain ⟨T, between, smooth, bound⟩ := h x hx at' hν
    exact ⟨T, between, smooth, fun w hw => bound w (hw.trans le)⟩

end Jets

end Hilbert16.CleanRoom.Series
