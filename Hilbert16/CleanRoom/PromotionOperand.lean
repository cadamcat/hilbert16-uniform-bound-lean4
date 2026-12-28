import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.PromotionUnit
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthPositions
/-! # The operand at the first instruction of a replayed promotion

The ordinary coefficients of the old log remainder, the actual
correction and the monomial charge are read at the same store.
The position in the interval is determined by the change itself.
Source: `05-elimination.tex:103–115,264–269,295–317,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k t d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y J D : Endpoint source}
  {C : Segment Y J D} {a : Space l} {p : Promotion l J.m J.k}
  {v : Option (PacketFormula d (l + 1) J.m J.k)}

theorem promotion_operand (hc : C.changes[t]? = some (.promotion d a p v))
    (valid : C.validChange t (.promotion d a p v)) :
    ∃ (q : Position source (D.n + D.k)) (mem : q ∈ C.interval (C.structuralIndex t))
      (w : StageWidth q.before) (u : Space q.before.n) (prior : Option q.before.Expression),
      q.before = C.stage t ∧ q.instruction = .absorb w.formula ∧
      Instruction.absorb w.formula = .absorb (p.width.corrected v).formula ∧
      w.Regular q.before ∧ HEq w.exponent p.exponent ∧ HEq u p.remainder ∧
      HEq prior v ∧ Correction q.before prior ∧
      w.unit = (Width.corrected
        (⟨w.exponent, w.strict, .logUnit p.constant u⟩ : StageWidth q.before) prior).unit ∧
      w.exponent ∘ Fin.cast (Segment.interval_path mem).2.2.current.choose.symm ∈
        Factors.inventory J.F J.instructions C.changes := by
  obtain ⟨q, mem, before, read⟩ := promotion_first hc
  obtain ⟨corr, raw, ξ, z, same, _, _, reg, _⟩ := valid
  have exp_eq : (p.width.corrected v).exponent = p.exponent := by cases v <;> rfl
  have cost : (p.width.corrected v).exponent ∈
      Factors.widthCosts J.F (.promotion d a p v) := by
    rw [exp_eq]
    exact List.mem_cons_self
  obtain ⟨w, regular, store, exp, charged⟩ :=
    width_at_position hc mem before read cost ⟨raw, same, reg⟩
  rw [← before] at corr
  have eq := store.symm.trans read
  obtain ⟨u, prior, hu, prior_eq, correction, form⟩ :=
    w.log_at_store p.constant p.remainder p.exponent p.strict v corr eq
  exact ⟨q, mem, w, u, prior, before, store, eq, regular, exp.trans (heq_of_eq exp_eq),
    hu, prior_eq, correction, form, charged⟩

#print axioms promotion_operand

end Hilbert16.CleanRoom.Segment
