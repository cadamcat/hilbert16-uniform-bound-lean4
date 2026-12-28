import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The factors of a retested calibrated change

The width is the last literal in its actual first store. The
matched instruction compares that literal using the retained
node map. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281,792–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem LiftedInstruction.restrict_of_restrict {e M K l : ℕ} {i : Instruction}
    (pair : LiftedInstruction source e M K i (.restrict l)) : ∃ j, i = .restrict j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,step,_,_⟩ := pair
  rcases step with ⟨_,_,bad⟩ | ⟨_,_,_,_,_,bad,_⟩ | ⟨_,_,_,bad⟩ |
    ⟨j,_,_,_,old,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,_,bad,_,_⟩ | ⟨_,bad⟩ | ⟨_,bad⟩ <;> try cases bad
  exact ⟨j,old⟩

private theorem Change.restrict_of_restrict_instruction {M K l : ℕ} (c : Change M K)
    (h : Instruction.restrict l ∈ c.instructions) : c = .restrict l := by
  cases c <;> simp_all [Change.instructions, Replacement.regular, Replacement.withFresh,
    Replacement.system, Replacement.promotion, Replacement.thickness]

/-- A matched list cannot introduce an instruction restricting an
independent ordinary coordinate. -/
theorem Change.noRestriction_of_matched_instructions {m k e M K : ℕ}
    {cs : List (Change m k)} {ds : List (Change M K)} {R : Change m k → Change M K → Prop}
    (pairs : List.Forall₂ R cs ds)
    (literal : ∀ {c d}, R c d → List.Forall₂ (LiftedInstruction source e M K) c.instructions d.instructions)
    (whole : ∀ l, .restrict l ∉ cs) : ∀ l, .restrict l ∉ ds := by
  intro l mem
  obtain ⟨j,hj,read⟩ := List.mem_iff_getElem.mp mem
  have old := pairs.length_eq.symm ▸ hj
  have pair := literal ((List.forall₂_iff_get.mp pairs).2 j old hj)
  change List.Forall₂ (LiftedInstruction source e M K) (cs[j]'old).instructions (ds[j]'hj).instructions at pair
  rw [read,Change.instructions] at pair
  have eq := pair.length_eq
  have h : 0 < (cs[j]'old).instructions.length := by simpa using Nat.lt_of_lt_of_eq Nat.zero_lt_one eq.symm
  have first := (List.forall₂_iff_get.mp pair).2 0 h (by simp)
  change LiftedInstruction source e M K ((cs[j]'old).instructions[0]'h) (.restrict l) at first
  obtain ⟨i,hi⟩ := first.restrict_of_restrict
  have ins : .restrict i ∈ (cs[j]'old).instructions := hi ▸ List.getElem_mem h
  have shape := (cs[j]'old).restrict_of_restrict_instruction ins
  exact whole i (shape ▸ List.getElem_mem old)

/-- The selected replay retains absence of restriction. -/
theorem LiftedChange.noRestriction {m k e M K : ℕ} {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (LiftedChange source e) cs ds)
    (whole : ∀ l, .restrict l ∉ cs) : ∀ l, .restrict l ∉ ds :=
  Change.noRestriction_of_matched_instructions pairs (fun p => p.1) whole

/-- The actual width exponent is the zero extension of the exponent
of the corresponding calibrated store. -/
theorem lifted_thickness_exponent {m k M K d l D L : ℕ}
    {b : Space l} {u : Space 1} {f : ThicknessFloor d l m k}
    {b' : Space L} {u' : Space 1} {f' : ThicknessFloor D L M K} (q : Fin m ↪o Fin M)
    (matchStore : List.Forall₂ (fun i j => j.literalExponents M =
      (i.literalExponents m).map (extendScaleCoefficient q))
      (Change.thickness b u f).instructions (Change.thickness b' u' f').instructions) :
    f'.width.exponent = extendScaleCoefficient q f.width.exponent := by
  have first := (List.forall₂_iff_get.mp matchStore).2 0
    (by simp [Change.instructions, Replacement.thickness, Replacement.withFresh])
    (by simp [Change.instructions, Replacement.thickness, Replacement.withFresh])
  change (Instruction.absorb f'.width.formula).literalExponents M =
    ((Instruction.absorb f.width.formula).literalExponents m).map (extendScaleCoefficient q) at first
  have last := congrArg (fun (es : List (Space M)) => es.reverse.head?) first
  simpa [Instruction.literalExponents, Width.formula, PacketFormula.literalExponents,
    List.map_append, List.reverse_append] using last

/-- At a width store only the principal exponent needs a moderate
bound. Every row charge follows at the same actual flag sequence. -/
theorem Segment.charges_from_literal_and_width_exponents {X I E : Endpoint source} (V : Segment X I E)
    (ρ : ℕ → ℝ)
    (unit : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (literal : ∀ γ ∈ V.literalFactors, Factors.upper γ
      (fun a => I.field.scale (V.atStart (E.anchors.point a))) (V.hitScale ρ))
    (allowed : ∀ c ∈ V.changes, c.StructuralOrThickness)
    (width : ∀ {d l} (b : Space l) (u : Space 1) (f : ThicknessFloor d l I.m I.k),
      Change.thickness b u f ∈ V.changes → Factors.moderate f.width.exponent
        (fun a => I.field.scale (V.atStart (E.anchors.point a))) (V.hitScale ρ)) :
    V.chargesAtHits ρ := by
  apply V.charges_from_literals ρ unit literal
  intro c hc γ cost
  have kind := allowed c hc
  cases c <;> simp only [Factors.widthCosts, List.not_mem_nil] at cost
  all_goals try exact (show False from kind).elim
  case thickness b u f =>
    have principal := width b u f hc
    change γ ∈ f.width.exponent :: Factors.rows I.F f.width.exponent at cost
    rcases List.mem_cons.mp cost with rfl | row
    · exact principal
    · obtain ⟨hm, scales⟩ := V.earlier.scale_positions
      exact principal.rows E.anchors.flag hm scales row

#print axioms Change.noRestriction_of_matched_instructions
#print axioms LiftedChange.noRestriction
#print axioms lifted_thickness_exponent
#print axioms Segment.charges_from_literal_and_width_exponents

end Hilbert16.CleanRoom
