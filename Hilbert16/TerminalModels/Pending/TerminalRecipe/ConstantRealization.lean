import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.EmptyTuple
/-! # Literal constant fields as their own polynomial output -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Build a mapped PolynomialPacket with the given P.core,
P.data and P.path_supply, identity prepared map, and identity restriction.
For local_identity use the original central representative's open domain;
the input representative family is empty. The actual hypothesis also gives
real_identity. The supplied formal identity is the packet's formal field.
Source: `04-calculus.tex:245–313`; `11-counting.tex:838–879`. -/
/-- A literal constant central function and the same constant on both formal
signs certify an empty polynomial operation on this exact core and data. -/
theorem constantPolynomialRealization {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (c : ℝ)
    (actual : ∀ r x, x ∈ P.core.central.domain r → P.core.central.value r x = (c : ℂ))
    (formal : ∀ sign, (P.core.tree.array sign).toHahnSeries =
      (PacketPolynomial.constant (c : ℂ) : PacketPolynomial 0).series
        (Fin.elim0 : Fin 0 → Retest.CoefficientArray m (ComplexOrdinaryGerm b))) :
    Nonempty (PolynomialRealization (emptyPacketTuple P.core)
      (PacketPolynomial.constant (c : ℂ)) P.core P.data) := by
  let restriction : PacketRestriction P.core P.core := {
    backgroundAtlas := rfl
    background := rfl
    logarithm := rfl
    lift := rfl
    real_subset := Set.Subset.rfl
    cofinal := fun R => ⟨R, R.refines_refl, fun T =>
      Filter.Eventually.of_forall (fun q => T.point_admissible q)⟩ }
  let poly : PolynomialPacket (emptyPacketTuple P.core) (PacketPolynomial.constant (c : ℂ)) := {
    core := P.core
    data := P.data
    path_supply := P.path_supply
    evaluationMap := PreparedPacketEvaluationMap.identity P.core
    free_domain := rfl
    actual := {
      restriction := restriction
      input_room := fun i => Fin.elim0 i
      local_identity := by
        intro r x hx
        refine ⟨P.core.central.domain r, fun i => Fin.elim0 i,
          P.core.central.domain_open r, hx, Set.Subset.rfl,
          fun i => Fin.elim0 i, ?_⟩
        intro y hy
        dsimp [PacketPolynomial.eval]
        exact actual r y hy
      real_identity := by
        intro x hx
        dsimp [PacketPolynomial.eval]
        exact actual (P.core.realCentral x hx).representative
          (fun j => (x j : ℂ)) (P.core.realCentral x hx).contains }
    formal := by
      intro sign
      exact formal sign }
  exact ⟨PolynomialRealization.mapped poly⟩

end Hilbert16.TerminalModels.TerminalRecipe
