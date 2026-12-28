import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Real jet and Taylor controls on scalar domains -/

namespace Hilbert16.Blueprint

/-- Finite real jets and Taylor errors on the entire actual scalar domain. -/
structure ScalarFullRealControlData {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N) (M : ℕ) where
  constant : ℝ
  constant_positive : 0 < constant
  smallJets : VanishingModulus
  real_jet_bound : ∀ i a, a ≤ M → ∀ u : ℝ,
    (u : ℂ) ∈ (scalar i).domain →
      ‖realJet a (fun v => ((scalar i).real_reference v 0 : ℂ)) u‖ ≤ constant
  positive_jet_small : ∀ i a, 0 < a → a ≤ M → ∀ u : ℝ,
    (u : ℂ) ∈ (scalar i).domain →
      ‖realJet a (fun v => ((scalar i).real_reference v 0 : ℂ)) u‖ ≤ smallJets.value u
  comparison : ∀ i (u v : ℝ),
    (u : ℂ) + Complex.I * v ∈ (scalar i).domain →
    ‖(scalar i).value ((u : ℂ) + Complex.I * v) 0 -
        realTaylor M (fun w => ((scalar i).real_reference w 0 : ℂ)) u v‖ ≤
      constant * |v| ^ (M + 1)

def ScalarFullRealControls {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N) : Prop :=
  ∀ M : ℕ, Nonempty (ScalarFullRealControlData scalar M)

/-- Finite real jets and Taylor errors of scalar tests on each member's forward range, from a
given start on: one bound for the real jets, one vanishing modulus for the positive-order jets and
one constant for the Taylor errors, at the points of the scalar domain at or after the start.
Source: 04-calculus.tex:50–57,766–784; 03-separation.tex:1157–1163. -/
structure ScalarForwardRealControlData {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N) (forward : ι → ℝ) (M : ℕ) where
  constant : ℝ
  constant_positive : 0 < constant
  smallJets : VanishingModulus
  real_jet_bound : ∀ i a, a ≤ M → ∀ u : ℝ,
    (u : ℂ) ∈ (scalar i).domain → forward i ≤ u →
      ‖realJet a (fun v => ((scalar i).real_reference v 0 : ℂ)) u‖ ≤ constant
  positive_jet_small : ∀ i a, 0 < a → a ≤ M → ∀ u : ℝ,
    (u : ℂ) ∈ (scalar i).domain → forward i ≤ u →
      ‖realJet a (fun v => ((scalar i).real_reference v 0 : ℂ)) u‖ ≤ smallJets.value u
  comparison : ∀ i (u v : ℝ),
    (u : ℂ) + Complex.I * v ∈ (scalar i).domain → forward i ≤ u →
    ‖(scalar i).value ((u : ℂ) + Complex.I * v) 0 -
        realTaylor M (fun w => ((scalar i).real_reference w 0 : ℂ)) u v‖ ≤
      constant * |v| ^ (M + 1)

/-- Forward real controls at every finite order. -/
def ScalarForwardRealControls {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N) (forward : ι → ℝ) : Prop :=
  ∀ M : ℕ, Nonempty (ScalarForwardRealControlData scalar forward M)

/-- Controls on the entire scalar domain give them on every forward range. -/
def ScalarFullRealControlData.toForward {ι : Type} {N : ℕ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N} {M : ℕ}
    (C : ScalarFullRealControlData scalar M) (forward : ι → ℝ) :
    ScalarForwardRealControlData scalar forward M where
  constant := C.constant
  constant_positive := C.constant_positive
  smallJets := C.smallJets
  real_jet_bound i a ha u hu _ := C.real_jet_bound i a ha u hu
  positive_jet_small i a ha hM u hu _ := C.positive_jet_small i a ha hM u hu
  comparison i u v huv _ := C.comparison i u v huv

theorem ScalarFullRealControls.toForward {ι : Type} {N : ℕ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N} (h : ScalarFullRealControls scalar)
    (forward : ι → ℝ) : ScalarForwardRealControls scalar forward :=
  fun M => (h M).map fun C => C.toForward forward

/-- Forward controls from given starts hold from any later starts. -/
def ScalarForwardRealControlData.mono {ι : Type} {N : ℕ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N} {forward forward' : ι → ℝ} {M : ℕ}
    (C : ScalarForwardRealControlData scalar forward M) (h : ∀ i, forward i ≤ forward' i) :
    ScalarForwardRealControlData scalar forward' M where
  constant := C.constant
  constant_positive := C.constant_positive
  smallJets := C.smallJets
  real_jet_bound i a ha u hu hf := C.real_jet_bound i a ha u hu ((h i).trans hf)
  positive_jet_small i a ha hM u hu hf := C.positive_jet_small i a ha hM u hu ((h i).trans hf)
  comparison i u v huv hf := C.comparison i u v huv ((h i).trans hf)

theorem ScalarForwardRealControls.mono {ι : Type} {N : ℕ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N} {forward forward' : ι → ℝ}
    (C : ScalarForwardRealControls scalar forward) (h : ∀ i, forward i ≤ forward' i) :
    ScalarForwardRealControls scalar forward' :=
  fun M => (C M).map fun D => D.mono h

end Hilbert16.Blueprint
