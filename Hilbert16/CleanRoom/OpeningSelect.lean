import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.WidthSlots
import Mathlib.Analysis.Calculus.Deriv.Pi
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.FreeInputs
/-! # The opening along prescribed anchors of the start

Between the reverse Taylor block and the thickness change the anchors are
restricted to a subsequence that runs through prescribed indices of the
anchors of the start. The rooms and the scale bound are then needed only
at those indices, and every later anchor of the opening sits over one of
them. Source: `05-elimination.tex:233–302,319–332,495–506`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

namespace PacketFormula

theorem BoundedNear.comp {n k : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
    {v : Space (n + k) → ℝ} (h : BoundedNear a b v) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    BoundedNear (a ∘ s) b v := by
  obtain ⟨r, M, hr, hM, ev⟩ := h
  exact ⟨r, M, hr, hM, hs.eventually ev⟩

/-- Admissibility is tested along the anchors, so it holds along every
subsequence. -/
theorem Admissible.comp {count n m k : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
    {base : Fin count → Space (n + k) → ℝ} {scale : Space (n + k) → Space m}
    {sel : ℕ → ℕ} (hs : Tendsto sel atTop atTop) (f : PacketFormula count n m k)
    (h : f.Admissible a b base scale) : f.Admissible (a ∘ sel) b base scale := by
  induction f with
  | base _ => trivial
  | ordinary _ => trivial
  | const _ => trivial
  | monomial _ => trivial
  | add f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | mul f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | deriv _ f ih => exact ih h
  | freeDeriv _ f ih => exact ih h
  | analytic r G U args ih =>
    obtain ⟨hU, hG, hreal, hargs, hbound, z, hz, lim⟩ := h
    exact ⟨hU, hG, hreal, fun i => ih i (hargs i), fun i => (hbound i).comp hs, z, hz,
      lim.comp hs⟩

end PacketFormula

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

section plain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (H : StageHistory source Y B)

end plain

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

end StageHistory

end Hilbert16.CleanRoom
