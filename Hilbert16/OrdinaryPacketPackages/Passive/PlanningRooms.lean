import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
/-! # Monotone ordinary planning rooms for a passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set
open Hilbert16.Blueprint

variable {n q : ℕ} {b : Space n}

/-- The original smaller slice, independent of its stored slack certificate.
It is also contained in the auxiliary half-slack tube.
Source: 04-calculus.tex:34–77,1089–1144. -/
def passivePlanningLarger (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    Set (ComplexSpace n) := passivePushSmaller r O

/-- A fixed half homothety of the original smaller slice about the germ.
Its closure stays inside the planning larger set. Both sets are monotone
under inclusion of original smaller sets, independently of stored slack.
Source: 04-calculus.tex:34–77,1089–1144. -/
def passivePlanningSmaller (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    Set (ComplexSpace n) :=
  (fun t : ComplexSpace n => fun i => (b i : ℂ) + 2 * (t i - (b i : ℂ))) ⁻¹'
    passivePlanningLarger r O

/-- Open convex planning sets retain the same germ.
Source: 04-calculus.tex:46–58,67–77. -/
def PassivePlanningRegularity (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) : Prop :=
  IsOpen (passivePlanningSmaller r O) ∧ IsOpen (passivePlanningLarger r O) ∧
  Convex ℝ (passivePlanningSmaller r O) ∧ Convex ℝ (passivePlanningLarger r O) ∧
  (fun i => (b i : ℂ)) ∈ passivePlanningSmaller r O

/-- The fixed inner homothety has compact closure inside the larger slice.
Source: 04-calculus.tex:46–58,67–77. -/
def PassivePlanningCompactness (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) : Prop :=
  IsCompact (closure (passivePlanningSmaller r O)) ∧
    closure (passivePlanningSmaller r O) ⊆ passivePlanningLarger r O

end Hilbert16.OrdinaryPacketPackages
