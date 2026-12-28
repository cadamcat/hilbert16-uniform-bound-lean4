import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Linear readings of independent primitive arguments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The same independent argument slots, as a fixed linear map. -/
def primitiveArgumentLinear {d : ℕ} (P : PrimitiveCall d) :
    Space d →L[ℝ] Space P.argumentCount := ordinaryCoordinateProjection P.slot

@[simp] theorem primitiveArgumentLinear_apply {d : ℕ} (P : PrimitiveCall d) (x : Space d) :
    primitiveArgumentLinear P x = P.arguments x := rfl

/-- Clock extraction is linear in the actual independent model layout.
Source: 10-terminal.tex:846–945; 11-counting.tex:838–854. -/
def primitiveClockLinear {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
    (j : Fin 2) : Space a →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := model.clock j
  map_add' := by
    intro x y
    cases model <;> simp [PrimitiveCertificate.clock, map_add] <;> split_ifs <;> simp
  map_smul' := by
    intro c x
    cases model <;> simp [PrimitiveCertificate.clock, map_smul] <;> split_ifs <;> simp }

@[simp] theorem primitiveClockLinear_apply {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) (j : Fin 2) (x : Space a) :
    primitiveClockLinear model j x = model.clock j x := rfl

/-- Erasing the clocks retains a fixed linear reading of all other actual
independent model arguments. Source: 11-counting.tex:838–854. -/
def primitiveWithoutClocksLinear {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) : Space a →L[ℝ] Space a := LinearMap.toContinuousLinearMap {
  toFun := model.withoutClocks
  map_add' := by
    intro x y
    cases model with
    | additiveA S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_add] <;> ext <;> rfl
    | additiveB S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_add] <;> ext <;> rfl
    | layer S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_add] <;> ext <;> rfl
    | stable S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_add] <;> ext <;> rfl
    | mixed S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_add] <;> ext <;> rfl
  map_smul' := by
    intro r x
    cases model with
    | additiveA S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_smul] <;> ext <;> rfl
    | additiveB S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_smul] <;> ext <;> rfl
    | layer S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_smul] <;> ext <;> rfl
    | stable S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_smul] <;> ext <;> rfl
    | mixed S c =>
      apply c.layout.injective
      simp [PrimitiveCertificate.withoutClocks, map_smul] <;> ext <;> rfl }

@[simp] theorem primitiveWithoutClocksLinear_apply {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) (x : Space a) :
    primitiveWithoutClocksLinear model x = model.withoutClocks x := rfl

end Hilbert16.RawPackets
