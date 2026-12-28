import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthFormation
/-! # Numerical widths at the retained reference inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source} {w : StageWidth X}

theorem current_product (X : Endpoint source) (w : StageWidth X) (x : Space (X.n + X.k)) :
    w.current X x = X.history.value w.unit x *
      X.field.monomial (exponentOfCoordinates X.m w.exponent) x := by
  simp only [current, formula, StageHistory.value, PacketFormula.value, PacketFormula.eval,
    RealPacketField.monomial, exponentCoordinates_ofCoordinates, Endpoint.field]

/-- At the selected inputs the regular unit is eventually positive,
and the strict current monomial tends to zero with the actual scales.
Source: `05-elimination.tex:48–58,233–241,403–408`. -/
theorem Regular.vanishes (h : w.Regular X) :
    (∀ᶠ a in atTop, 0 < w.current X (X.anchors.point a)) ∧
    Tendsto (w.current X ∘ X.anchors.point) atTop (𝓝 0) := by
  obtain ⟨c,pos,unit⟩ := h.2.2
  have decay := strict_monomial_decay X.field X.anchors w.strict
  constructor
  · filter_upwards [unit.eventually (lt_mem_nhds pos)] with a ha
    rw [current_product]
    exact mul_pos ha (Real.exp_pos _)
  · have eq := unit.mul decay
    rw [mul_zero] at eq
    exact eq.congr fun a => (current_product X w _).symm

/-- Only the starting index is changed to satisfy the width
normalization used by the local inverse estimate.
Source: `05-elimination.tex:184–201,383–400`. -/
theorem Regular.numerical (h : w.Regular X) :
    ∃ (N : ℕ) (δ : NumericalWidth),
      ∀ a, δ.value a = w.current X (X.anchors.point (a + N)) := by
  obtain ⟨pos,lim⟩ := h.vanishes
  obtain ⟨N,tail⟩ := eventually_atTop.mp (pos.and (lim.eventually (gt_mem_nhds zero_lt_one)))
  have shift : StrictMono (fun a : ℕ => a + N) :=
    fun _ _ hab => Nat.add_lt_add_right hab _
  exact ⟨N, ⟨fun a => w.current X (X.anchors.point (a + N)),
    fun a => (tail _ (Nat.le_add_left N a)).1, fun a => (tail _ (Nat.le_add_left N a)).2.le,
    lim.comp shift.tendsto_atTop⟩, fun _ => rfl⟩

#print axioms Regular.vanishes
#print axioms Regular.numerical

end Hilbert16.CleanRoom.Width
