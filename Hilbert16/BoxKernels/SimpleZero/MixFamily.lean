import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.MixRep
/-!
# Finite families of damped mixed rooms with libraries

For an orientation `κ`, the closure of the realized ordinary blocks is
compact. Every point of it carries the damped mixed spec centred there, a
room below the spec's fixed library room and its library; finitely many of
the parameter balls of these rooms cover the realized ordinary blocks.
Source: 10-terminal.tex:220–252; 08-mixed.tex:209–343.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The realized ordinary blocks. -/
def physOrd (Fm : SimpleZeroForm N) : Set (Space N.factor.ordinaryCount) :=
  {ω | ∃ x ∈ Fm.supp, ω = N.factor.ordinary (fun i => x (Fin.castAdd 2 i))}

theorem physOrd_closure_compact (Fm : SimpleZeroForm N) :
    IsCompact (closure (physOrd Fm)) := by
  obtain ⟨K, hK, -, hphys⟩ := Fm.phys_dom
  have hc : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      argOrd w) := continuous_pi fun i => continuous_apply _
  have hKω : IsCompact ((fun w => argOrd w) '' K) := hK.image hc
  refine hKω.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hKω.isClosed
  rintro ω ⟨x, hx, rfl⟩
  exact ⟨_, hphys x hx, argOrd_boxArg _ _⟩

/-- A finite family of damped rooms with libraries covering the realized
ordinary blocks. -/
structure MixFamily (Fm : SimpleZeroForm N) (κ : ℝ) where
  count : ℕ
  ω0 : Fin count → Space N.factor.ordinaryCount
  hω0 : ∀ q, ∃ x ∈ Fm.supp,
    ‖ω0 q - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4
  M : ∀ q, DampedRoom (simpleZeroSpec Fm κ (ω0 q) (hω0 q))
  lib : ∀ q, RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm κ (ω0 q) (hω0 q))
    ((M q).certificate rfl))
  cover : ∀ x ∈ Fm.supp, ∃ q,
    ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω0 q‖ < (M q).pSlack

end Hilbert16.BoxKernels
