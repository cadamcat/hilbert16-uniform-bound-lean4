import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Jets of strict operands near the anchors

A derivative of a packet whose arrays have only positive exponents again
has only positive exponents. Every independent jet of a strict positive
operand therefore tends to zero along every regime, so it is as small as
required on a fixed ordinary ball about the base, at the room points whose
free inputs lie within a fixed distance of those of the anchors.
Source: `04-calculus.tex:197–205,356–402,561–605`, `05-elimination.tex:283–302`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The derivative of a strict packet is strict. -/
theorem Calculation.derivative_strict {X₀ : Fin (d + 1) → PacketCore T F n b}
    {A : PacketRegimeWitness (X₀ 0)}
    {X Z : RealPacketField T F n b} {v : Space (n+k) → ℝ} {i : Fin (n+k)}
    (strict : ∀ sign ν, (X.core.tree.array sign).coeff ν ≠ 0 → 0 < ν)
    (ok : run X₀ A v (derivativeStep X.core i) = some Z) :
    ∀ sign ν, (Z.core.tree.array sign).coeff ν ≠ 0 → 0 < ν := by
  obtain ⟨law, eq⟩ := (run_spec _ _ _ _ ok).1.2.2.2.2
  rw [eq]
  exact (selectedDerivative _ law i).strict_positive strict

namespace StageHistory

variable {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

open private PacketFormula.operation_done from Hilbert16.CleanRoom.PacketFormula

include ok pos in
/-- The selected word of derivatives of a strict operand is strict. -/
theorem strict_jet
    (strict : ∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν)
    (word : List (Fin (N+K))) (good : (H.packet (f.jet word)).isSome) :
    ∀ sign ν, (((H.packet (f.jet word)).get good).core.tree.array sign).coeff ν ≠ 0 → 0 < ν := by
  let S := PacketFormula.CurrentState.initial Y B
  have actual : (H.packet (f.jet word)) = some ((H.packet (f.jet word)).get good) :=
    (Option.some_get good).symm
  obtain ⟨out, computed, read⟩ := Option.map_eq_some_iff.mp actual
  rw [← read]
  clear actual read good
  induction word generalizing out with
  | nil =>
    have eq : H.packet f = some (out.result S) := by
      change Option.map (PacketFormula.CurrentState.Execution.result S)
        (PacketFormula.interpretOn Y f S) = some (out.result S)
      change PacketFormula.interpretOn Y f S = some out at computed
      rw [computed]
      rfl
    have same := Option.some.inj ((Option.some_get ok).trans eq)
    rwa [← same]
  | cons i rest ih =>
    induction i using Fin.addCases with
    | left j =>
      rw [PacketFormula.jet, Fin.addCases_left, PacketFormula.interpretOn] at computed
      obtain ⟨op, hOp, finish⟩ := PacketFormula.from_bind computed
      obtain ⟨last, hLast, next⟩ := PacketFormula.from_bind finish
      cases Option.some.inj next
      obtain ⟨Q, done, rfl, _⟩ := PacketFormula.operation_done hLast
      obtain ⟨law, eq⟩ := done.2.2.2.2
      change ∀ sign ν, (((op.change.next.append Q done).result op.change.next).core.tree.array sign).coeff ν ≠ 0 → 0 < ν
      rw [PacketFormula.CurrentState.append_result, Calculation.Done.field_core, eq]
      exact (Calculation.selectedDerivative _ law _).strict_positive (ih op hOp)
    | right j =>
      rw [PacketFormula.jet, Fin.addCases_right, PacketFormula.interpretOn] at computed
      obtain ⟨op, hOp, finish⟩ := PacketFormula.from_bind computed
      obtain ⟨last, hLast, next⟩ := PacketFormula.from_bind finish
      cases Option.some.inj next
      obtain ⟨Q, done, rfl, _⟩ := PacketFormula.operation_done hLast
      obtain ⟨law, eq⟩ := done.2.2.2.2
      change ∀ sign ν, (((op.change.next.append Q done).result op.change.next).core.tree.array sign).coeff ν ≠ 0 → 0 < ν
      rw [PacketFormula.CurrentState.append_result, Calculation.Done.field_core, eq]
      exact (Calculation.selectedDerivative _ law _).strict_positive (ih op hOp)

include ok pos in
/-- Every independent jet of a strict positive operand is as small as
required on a fixed ordinary ball about the base, at the points of its
room whose free inputs lie within a fixed distance of those of the
anchors. -/
theorem jets_small_on_field
    (strict : ∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν)
    (word : List (Fin (N+K))) (E ε : ℝ) (hε : 0 < ε) :
    let Q := H.jetField f ok word
    PacketRestriction (Y 0).core Q.core ∧
      ∃ (r : ℝ), 0 < r ∧ ∀ᶠ a in atTop, ∀ y ∈ Q.core.realDomain,
      (∀ j, dist (y (Fin.castAdd K j)) (c j) < r) →
      (∀ i, |y (Fin.natAdd N i) - B.point a (Fin.natAdd N i)| ≤ E) →
      |ambientJet word (H.value f) y| ≤ ε := by
  let Q := H.jetField f ok word
  obtain ⟨law, positive, cut, value, strictQ⟩ := H.positive_jet_field f ok pos word
  obtain ⟨lim⟩ := limit_of_positive Q law positive
  have zero : Germ.value ((Q.core.tree.array true).coeff 0 : Germ (𝓝 c) ℂ) = 0 := by
    have e : (Q.core.tree.array true).coeff 0 = 0 := by
      by_contra ne
      exact lt_irrefl _ (strictQ strict true 0 ne)
    rw [e]
    rfl
  obtain ⟨r, hr, box⟩ := ordinary_free_box B
    (fun y => y ∈ Q.core.realDomain → |ambientJet word (H.value f) y| ≤ ε)
    (fun W => by
      have conv := limit_at_anchors (P := Y 0) (A := W) cut lim true
      rw [zero] at conv
      filter_upwards [packetRestriction_eventually_mem_regime cut W
          (PacketRequest.nonempty M N K c).some,
        conv.norm.eventually (gt_mem_nhds (by simpa using hε))] with j hj hq _
      rw [← value hj, ← Real.norm_eq_abs, ← Complex.norm_real]
      exact le_of_lt hq) E
  refine ⟨cut, r, hr, ?_⟩
  filter_upwards [box] with a ha y hy near₁ near₂
  exact ha y (cut.real_subset hy) near₁ near₂ hy

end StageHistory

#print axioms Calculation.derivative_strict
#print axioms StageHistory.strict_jet
#print axioms StageHistory.jets_small_on_field

end Hilbert16.CleanRoom
