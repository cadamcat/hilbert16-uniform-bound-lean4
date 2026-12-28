import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Histories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.TailStates
/-! # Rational and scalar-profiled passive histories -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One retained old history and an actual controlled scalar-profile lift.
Source: 03-separation.tex:108–112,1211–1287; 04-calculus.tex:704–790. -/
structure PassiveProfileHistory (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan) where
  /-- The exact retained old history. Source: 03-separation.tex:106–112. -/
  old : V₀.History
  /-- The selecting finite request. Source: 04-calculus.tex:34–39. -/
  request : PacketRequest m (n + q) k (Fin.append b r)
  /-- The full ordinary target, including the passive coordinates.
  Source: 04-calculus.tex:725–729,777–779. -/
  target : Space (n + q)
  /-- The scalar selected at this finite request's order.
  Source: 04-calculus.tex:717–722,746–784. -/
  scalar : OrdinaryTest 1 (0 : Space 1) request.jetOrder
  /-- Controls at every finite order from a fixed onset for this scalar. -/
  scalar_controls : ∃ start, ScalarForwardRealControls (fun _ : Unit => scalar) start
  /-- The actual lifted state retains this scalar's value and domain.
  Source: 04-calculus.tex:46–77,746–784. -/
  tail : PassiveProfileTailState P q r (V₀.state old) request target scalar

/-- Read a profile history's lifted state.
Source: 04-calculus.tex:46–77,101–127,704–790. -/
def PassiveProfileHistory.state {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {V₀ : PacketAvailability P.core P.data.plan} (h : PassiveProfileHistory P q r V₀) :
    PacketPathState (passiveCore P q r) := h.tail.toState

/-- Both fixed rational paths and fixed scalar-profile paths can be retained.
Source: 04-calculus.tex:40–42,704–790,1089–1144. -/
inductive PassiveStoredHistory (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
  | rational (history : PassiveHistory P q r V₀)
  | profile (history : PassiveProfileHistory P q r V₀)

namespace PassiveStoredHistory

variable {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
  {V₀ : PacketAvailability P.core P.data.plan}

/-- The exact old history of either path representation.
Source: 03-separation.tex:106–112. -/
def old : PassiveStoredHistory P q r V₀ → V₀.History
  | .rational h => h.old
  | .profile h => h.old

/-- The selecting finite request of either path representation.
Source: 04-calculus.tex:34–39. -/
def request : PassiveStoredHistory P q r V₀ →
    PacketRequest m (n + q) k (Fin.append b r)
  | .rational h => h.request
  | .profile h => h.request

/-- The actual lifted state of either path representation.
Source: 04-calculus.tex:46–77,101–127. -/
def state : PassiveStoredHistory P q r V₀ → PacketPathState (passiveCore P q r)
  | .rational h => h.state
  | .profile h => h.state

/-- The selected working anchor, read from the actual tail.
Source: 03-separation.tex:1211–1287; 04-calculus.tex:46–54. -/
def anchor : PassiveStoredHistory P q r V₀ → ℝ
  | .rational h => h.tail.anchor
  | .profile h => h.tail.anchor

end PassiveStoredHistory

end Hilbert16.OrdinaryPacketPackages
