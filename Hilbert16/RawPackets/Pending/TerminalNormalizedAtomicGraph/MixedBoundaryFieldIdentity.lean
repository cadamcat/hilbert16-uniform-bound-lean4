import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryShiftedRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundarySpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
/-! # Exact independent field and domain identities under the boundary clock shear -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable (S : MixedSpec) (q ε : ℚ)
  (hl : ∀ j, 0 ≤ (mixedBoundaryRates S.left q ε).intercept j ∧
    ((mixedBoundaryRates S.left q ε).intercept j = 0 → 0 < (mixedBoundaryRates S.left q ε).slope j))
  (hr : ∀ j, 0 ≤ (mixedBoundaryRates S.right q ε).intercept j ∧
    ((mixedBoundaryRates S.right q ε).intercept j = 0 → 0 < (mixedBoundaryRates S.right q ε).slope j))
  (hfl : ∀ j ∈ S.left.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.left q ε).intercept j : ℝ))
  (hfr : ∀ j ∈ S.right.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.right q ε).intercept j : ℝ))

local notation "T" => mixedBoundarySpec S q ε hl hr hfl hfr

theorem mixedBoundaryFiniteArgument (hε : ε = 1 ∨ ε = -1) (p : MixedFiniteParameters S) (t z : ℝ) :
    mixedFiniteArgument T (mixedBoundaryArguments S q ε p,t,z) = mixedFiniteArgument S (p,t,z) := by
  change Fin.append (Fin.append (Fin.append
    (mixedFiniteProfiles (mixedBoundaryRates S.left q ε) p.1 ((ε : ℝ)*(p.2.1-(q : ℝ)*p.1)) t p.2.2.1)
    (mixedFiniteProfiles (mixedBoundaryRates S.right q ε) p.1 ((ε : ℝ)*(p.2.1-(q : ℝ)*p.1)) (1-t) p.2.2.2.1))
    (fun _ : Fin 1 => z+S.stateCenter)) p.2.2.2.2.2 = _
  rw [mixedBoundaryProfiles q ε S.left hε,mixedBoundaryProfiles q ε S.right hε]
  rfl

theorem mixedBoundaryFiniteDomain (hε : ε = 1 ∨ ε = -1) (p : MixedFiniteParameters S) (t z : ℝ) :
    (mixedBoundaryArguments S q ε p,t,z) ∈ mixedFiniteDomain T ↔ (p,t,z) ∈ mixedFiniteDomain S := by
  change complexify (mixedFiniteArgument T (mixedBoundaryArguments S q ε p,t,z)) ∈ S.field.domain ↔ _
  rw [mixedBoundaryFiniteArgument S q ε hl hr hfl hfr hε]
  rfl

/-- The generator is unchanged on the whole independent field domain,
with its original state and ordinary copies, before any graph substitution.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixedBoundaryFiniteField (hdamp : S.damped = false) (hε : ε = 1 ∨ ε = -1)
    (p : MixedFiniteParameters S) (t z : ℝ) :
    mixedFiniteField T (mixedBoundaryArguments S q ε p,t,z) = mixedFiniteField S (p,t,z) := by
  have harg := mixedBoundaryFiniteArgument S q ε hl hr hfl hfr hε p t z
  change (if false = true then _ else 0)+p.1*S.field.realValue
      (mixedFiniteArgument T (mixedBoundaryArguments S q ε p,t,z)) = _
  rw [if_neg Bool.false_ne_true,harg]
  simp only [mixedFiniteField,hdamp,Bool.false_eq_true,ite_false]

/-- The same entire old trajectory solves the shifted field in the same
broad analytic domain. No new admission condition on an incoming state
or profile tuple is assumed.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixedBoundary_original_path (hdamp : S.damped = false) (hε : ε = 1 ∨ ε = -1)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (x : Space a) (hx : x ∈ K.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x u-S.stateCenter)
      (mixedFiniteField T (mixedBoundaryArguments S q ε (C.layout x),t,K.solution x t-S.stateCenter)) t ∧
    (mixedBoundaryArguments S q ε (C.layout x),t,K.solution x t-S.stateCenter) ∈ mixedFiniteDomain T := by
  rw [mixedBoundaryFiniteField S q ε hl hr hfl hfr hdamp hε,
    mixedBoundaryFiniteDomain S q ε hl hr hfl hfr hε]
  exact ⟨mixedFiniteField_original_derivative C x hx t ht,
    mixedFiniteField_original_domain C x hx t _ ht (C.trajectory_room x hx t ht)⟩

end Hilbert16.RawPackets
