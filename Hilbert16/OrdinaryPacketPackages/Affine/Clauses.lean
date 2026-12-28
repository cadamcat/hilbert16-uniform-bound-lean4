import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Core clauses of the affine ordinary transport
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- The core clauses of the affine transport: every clause of
`AffineOrdinaryPacketTransport` that only concerns the packet core, together
with the real function and real scales at the transported point. -/
def AffineCoreClauses {b : Space n} (P : RealPacketField Tag F n b) (c : Space n)
    (L : Space n ≃L[ℝ] Space n) (C : PacketCore Tag F n c) : Prop :=
  let input := affinePacketInput k b c L
  let pull := fun f : LiftedFunction Tag (n + k) =>
    f.smoothPullback (complexAffinePacketInput k b c L) (complexAffinePacketInput_smooth b c L)
  let germ := ComplexOrdinaryGerm.pullback (affineOrdinaryMap b c L)
    (affineOrdinaryMap_analytic b c L c) (affineOrdinaryMap_base b c L)
  C.freeDomain = P.core.freeDomain ∧
  C.ordinaryDomain = affineOrdinaryMap b c L ⁻¹' P.core.ordinaryDomain ∧
  (∀ x, x ∈ C.realDomain ↔ input x ∈ P.core.realDomain) ∧
  C.central = pull P.core.central ∧
  (∀ sign α, C.raw sign α = pull (P.core.raw sign α)) ∧
  (∀ sign j l, C.background sign j l = pull (P.core.background sign j l)) ∧
  (∀ sign j l, C.logarithm sign j l = pull (P.core.logarithm sign j l)) ∧
  (∀ l sign α, (C.backgroundAtlas l).raw sign α =
    pull ((P.core.backgroundAtlas l).raw sign α)) ∧
  (∀ sign ν, (C.tree.array sign).coeff ν = germ ((P.core.tree.array sign).coeff ν)) ∧
  (∀ l sign ν, ((C.backgroundAtlas l).tree.array sign).coeff ν =
    germ (((P.core.backgroundAtlas l).tree.array sign).coeff ν)) ∧
  (∀ x ∈ C.realDomain, C.realLift x = P.core.realLift (input x)) ∧
  (∀ x ∈ C.realDomain, C.realFunction x = P.core.realFunction (input x)) ∧
  (∀ x ∈ C.realDomain, C.realScaleFunction x = P.core.realScaleFunction (input x)) ∧
  C.PrimitiveLift = P.core.PrimitiveLift ∧
  (∀ t, HEq (C.primitiveLift t) (P.core.primitiveLift t)) ∧
  (∀ sign j α, C.tree.children sign j α = P.core.tree.children sign j α) ∧
  (∀ l sign j α, (C.backgroundAtlas l).tree.children sign j α =
    (P.core.backgroundAtlas l).tree.children sign j α) ∧
  (∃ cutoff : C.Cutoff ≃ P.core.Cutoff, ∀ r, C.cutoff r = pull (P.core.cutoff (cutoff r))) ∧
  (P.core.tree.array.IsPositive ↔ C.tree.array.IsPositive)

/-- The real values of the transported core are real. -/
theorem affineCore_real_imaginary {b : Space n} {P : RealPacketField Tag F n b} {c : Space n}
    {L : Space n ≃L[ℝ] Space n} {C : PacketCore Tag F n c} (hC : AffineCoreClauses P c L C) :
    ∀ x ∈ C.realDomain, (C.realFunction x).im = 0 := by
  intro x hx
  obtain ⟨-, -, hdom, -, -, -, -, -, -, -, -, hfun, -⟩ := hC
  have hxP := (hdom x).mp hx
  rw [hfun x hx, ← P.core.realFunction_identity _ hxP, P.actual _ hxP, Complex.ofReal_im]

end Hilbert16.OrdinaryPacketPackages
