import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
/-! # Simultaneous scalar profiles for ordinary value offsets -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- One scalar profile acts on the whole affine displacement.
Source: 04-calculus.tex:717–729,743–744,777–779. -/
def profiledOrdinaryValue {d : ℕ} (b target : Space d) (theta : ℂ) : ComplexSpace d :=
  fun j => (b j : ℂ) + theta * ((target j : ℂ) - (b j : ℂ))

/-- A scalar profile preserves every affine equation through the germ.
Source: 04-calculus.tex:725–729,743–744; 05-elimination.tex:724–727. -/
def ProfiledOrdinaryConstraintStatement : Prop :=
  ∀ (d p : ℕ) (b target : Space d) (M : Fin p → Fin d → ℝ),
    OrdinaryConstraint b M (fun j => (target j : ℂ)) →
    ∀ theta : ℂ, OrdinaryConstraint b M (profiledOrdinaryValue b target theta)

/-- The same profile controls the full affine offset on the complex rooms.
Source: 04-calculus.tex:775–779. -/
def ProfiledOrdinaryRangeStatement : Prop :=
  ∀ (d : ℕ) (b target : Space d) (rho : ℝ) (theta : ℂ),
    ‖fun j => (target j : ℂ) - (b j : ℂ)‖ ≤ rho → ‖theta‖ ≤ 2 →
    dist (profiledOrdinaryValue b target theta) (fun j => (b j : ℂ)) ≤ 2 * rho

/-- All components use the same scalar family, on its original forward
regions. Cutting its ordinary domain at the named forward start makes every
common real-jet estimate apply on the complete retained ordinary domain.
Source: 04-calculus.tex:746–784. -/
structure ProfiledOrdinaryFamily {ι : Type} {d N M m : ℕ} (b : Space d)
    (target : ι → Space d) (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (region : ι → Bool → Fin m → Set ℂ) (forward anchor : ι → ℝ) where
  /-- Ordinary vector tests. Source: 04-calculus.tex:717–729,743–750. -/
  test : ι → OrdinaryTest d b N
  /-- The retained ordinary domain. Source: 04-calculus.tex:746–750,768–775. -/
  domain : ∀ i, (test i).domain = (scalar i).domain ∩ {z | forward i < z.re}
  /-- The prescribed forward ray is retained. Source: 04-calculus.tex:768–775. -/
  start : ∀ i, (test i).start = max (scalar i).start (forward i)
  /-- The scalar strip width is retained. Source: 04-calculus.tex:746–750. -/
  halfWidth : ∀ i, (test i).halfWidth = (scalar i).halfWidth
  /-- The actual complex values use the selected scalar globally.
  Source: 04-calculus.tex:725–729,743–744. -/
  value : ∀ i z, (test i).value z =
    profiledOrdinaryValue b (target i) ((scalar i).value z 0)
  /-- The same real reference supplies all path jets.
  Source: 04-calculus.tex:725–729,746–784. -/
  reference : ∀ i u j, (test i).real_reference u j =
    b j + (scalar i).real_reference u 0 * (target i j - b j)
  /-- Common Taylor bounds and vanishing positive jets on the same regions.
  Source: 04-calculus.tex:746–784. -/
  control : OrdinaryTaylorControlData test region forward anchor M

/-- Bounded anchor offsets and common scalar Taylor controls give the vector
family before any sample is selected. There is no common return time.
Source: 04-calculus.tex:717–729,743–784. -/
def ProfiledOrdinaryFamilyStatement : Prop :=
  ∀ (ι : Type) (d N M m : ℕ) (b : Space d) (target : ι → Space d)
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (region : ι → Bool → Fin m → Set ℂ) (forward anchor : ι → ℝ) (K : ℝ),
    0 ≤ K → (∀ i, ‖target i - b‖ ≤ K) →
    OrdinaryTaylorControlData scalar region forward anchor M →
      Nonempty (ProfiledOrdinaryFamily (M := M) b target scalar region forward anchor)

end Hilbert16.OrdinaryPacketPackages
