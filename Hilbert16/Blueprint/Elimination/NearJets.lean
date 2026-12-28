import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-!
# Jets near the anchors, one order at a time

Two certificates read near the anchors of a regime, one jet order at a time:
bounded jets of the backgrounds of a field, and power bounds of the jets of the
logarithm of a positive function in the logarithm of its size. The rooms may
depend on the order, as for every finite request of the packet calculus.
Source: `05-elimination.tex:116–131,156–171`;
`04-calculus.tex:154–158,216–220,227–228`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Background jets of a field near a point sequence, one order at a time: for
each order, on an ordinary room about the points, with a free room that may
depend on the point, the field is defined and the backgrounds of its dependent
nodes have their jets of that order bounded. The rooms may depend on the order,
as for every finite request of the packet calculus.
Source: `05-elimination.tex:118–131`; `04-calculus.tex:154–158,216–220,227–228`. -/
def NearBackgroundJets {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (pt : ℕ → Space (n + k)) : Prop :=
  ∀ order : ℕ, ∃ (room K : ℝ) (freeRoom : ℕ → ℝ), 0 < room ∧ 0 < K ∧
    (∀ q, 0 < freeRoom q) ∧ ∀ᶠ q in atTop, ∀ x, dist x (pt q) < room →
      dist (P.freeInput x) (P.freeInput (pt q)) < freeRoom q →
      x ∈ P.core.realDomain ∧ ∀ i : Fin m, i ∉ Set.range F.freeNode →
        ‖iteratedFDeriv ℝ order (fun y => P.core.realBackgroundFunction y i) x‖ ≤ K

/-- Logarithmic jets of a function on the room of a field near a point
sequence, one order at a time: every jet of positive order of its logarithm is
bounded by a power of one plus the absolute value of the logarithm, on an
ordinary room about the points and a free room that may depend on the point.
For a monomial of nonnegative order this is the power bound of every fixed
derivative of its logarithm in the logarithm of its own size.
Source: `05-elimination.tex:116–131,156–171`. -/
def NearLogJets {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (f : Space (n + k) → ℝ) (pt : ℕ → Space (n + k)) : Prop :=
  ∀ order : ℕ, 1 ≤ order → ∃ (room K : ℝ) (N : ℕ) (freeRoom : ℕ → ℝ), 0 < room ∧ 0 < K ∧
    (∀ q, 0 < freeRoom q) ∧ ∀ᶠ q in atTop, ∀ x ∈ P.core.realDomain, dist x (pt q) < room →
      dist (P.freeInput x) (P.freeInput (pt q)) < freeRoom q →
      ‖iteratedFDeriv ℝ order (fun y => Real.log (f y)) x‖ ≤
        K * (1 + |Real.log (f x)|) ^ N

/-- Logarithmic jets of a family of functions on the room of a field near a point
sequence, one order at a time, with common rooms: for each order the ordinary room,
the free room about each point and the index threshold are chosen before the member,
and only the constant and the power after it. The rooms of the sensitivity bound are
those on which the saturated comparisons and the bounded background jets hold, so
they are fixed by the flag and its backgrounds; a member enters only through the
index from which its largest nonzero scale controls its logarithm, and the finitely
many earlier boxes are bounded boxes of the field's room, where every fixed jet is
bounded, so they are absorbed in the member's constant.
Source: `05-elimination.tex:116–131,156–171`. -/
def NearLogJetsFamily {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {ι : Type} (P : RealPacketField Tag F n b) (S : ι → Prop) (f : ι → Space (n + k) → ℝ)
    (pt : ℕ → Space (n + k)) : Prop :=
  ∀ order : ℕ, 1 ≤ order → ∃ (room : ℝ) (freeRoom : ℕ → ℝ) (q₀ : ℕ), 0 < room ∧
    (∀ q, 0 < freeRoom q) ∧ ∀ i, S i → ∃ (K : ℝ) (N : ℕ), 0 < K ∧
      ∀ q, q₀ ≤ q → ∀ x ∈ P.core.realDomain, dist x (pt q) < room →
        dist (P.freeInput x) (P.freeInput (pt q)) < freeRoom q →
        ‖iteratedFDeriv ℝ order (fun y => Real.log (f i y)) x‖ ≤
          K * (1 + |Real.log (f i x)|) ^ N

end Hilbert16.Blueprint.Elimination
