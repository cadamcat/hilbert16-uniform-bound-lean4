import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedCriterion
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.CanonicalPositive
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The operands of an analytic operation are positive

An argument of an analytic operation is bounded on an ordinary ball along the regime
(`PacketFormula.Admissible`). A listed field on the frame of the context, with a datum and with this value on its
real room, is then bounded along the regime of the context, which is a regime of the field
(`regimeOfShared`), so it is positive (`positive_of_local_bound`, with the leading separation of its datum). So the
operands at their slots are positive, as the analytic step asks of its inputs and as the members' trees are used at
the last band (`PacketFormula.analytic_operands_positive`).
Source: `04-calculus.tex:197–209,557–615,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A field on the frame of a core, with a datum, whose real room contains the core's and whose value agrees on it
with a function bounded on an ordinary ball along a regime of the core, is positive. -/
theorem positive_of_frameAtom_bound {C : PacketCore Tag F n b} (Z : FrameAtom C) (X : RealPacketField Tag F n b)
    (hX : X.core = Z.core) (room : C.realDomain ⊆ X.core.realDomain) (D : PacketData X.core)
    (W : PacketRegimeWitness C) {f : Space (n + k) → ℝ} (bounded : PacketFormula.BoundedNear W.point b f)
    (agree : EqOn X.value f X.core.realDomain) : X.Positive := by
  have hlog : X.core.logarithm = C.logarithm := by rw [hX]; exact Z.logarithm_frame
  have hbackground : X.core.background = C.background := by rw [hX]; exact Z.background_frame
  have hlift : ∀ q, X.core.realLift (W.point q) = C.realLift (W.point q) := fun q => by rw [hX, Z.realLift_frame]
  obtain ⟨r, M, hr, hM, hb⟩ := bounded
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.mp X.core.ordinaryDomain_open b X.core.ordinary_contains
  let W' := regimeOfShared C X.core W hlog hbackground hlift (fun q => room (W.admissible q))
  refine positive_of_local_bound X W' ⟨min r r', M, lt_min hr hr', hM, ?_⟩
    fun nonzero => realLeadingSeparation D nonzero
  filter_upwards [hb] with q hq t ht
  have hmem : Fin.append t (fun j => W.point q (Fin.natAdd n j)) ∈ X.core.realDomain := by
    rw [X.core.real_domain_product]
    refine ⟨?_, ?_⟩
    · have hleft : (fun j => Fin.append t (fun j => W.point q (Fin.natAdd n j)) (Fin.castAdd k j)) = t :=
        funext fun j => Fin.append_left _ _ _
      rw [hleft]
      exact hball (Metric.ball_subset_ball (min_le_right _ _) ht)
    · have hright : (fun j => Fin.append t (fun j => W.point q (Fin.natAdd n j)) (Fin.natAdd n j)) =
          fun j => W.point q (Fin.natAdd n j) :=
        funext fun j => Fin.append_right _ _ _
      rw [hright]
      exact ((X.core.real_domain_product _).mp (room (W.admissible q))).2
  change |X.value (Fin.append t (fun j => W.point q (Fin.natAdd n j)))| ≤ M
  rw [agree hmem]
  exact hq t (Metric.ball_subset_ball (min_le_left _ _) ht)

namespace PacketFormula

variable {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- A bound along the original anchors gives positivity on a selected tail
when the operand is read on its own real room.
Source `04-calculus.tex:197–209,557–615,623–652`. -/
theorem analytic_operand_positive_on_tail {C : PacketCore Tag F n b}
    {initial : ℕ → Space (n + k)} {skipped : ℕ} (current : PacketRegimeWitness C)
    (anchors : ∀ a, current.point a = initial (a + skipped))
    (X : RealPacketField Tag F n b) (atom : FrameAtom C) (same : atom.core = X.core)
    (room : C.realDomain ⊆ atom.core.realDomain) (datum : PacketData X.core)
    {f : Space (n + k) → ℝ} (bounded : BoundedNear initial b f) (agree : EqOn X.value f X.core.realDomain) :
    X.Positive := by
  obtain ⟨r, M, hr, hM, hb⟩ := bounded
  have strict : StrictMono (fun a : ℕ => a + skipped) := fun _ _ h => Nat.add_lt_add_right h _
  have shifted : BoundedNear current.point b f := by
    refine ⟨r, M, hr, hM, (strict.tendsto_atTop.eventually hb).mono fun a ha t ht => ?_⟩
    rw [anchors a]
    exact ha t ht
  have inside : C.realDomain ⊆ X.core.realDomain := same ▸ room
  exact positive_of_frameAtom_bound atom X same.symm inside datum current shifted agree

/-- Positivity of an analytic operand uses the datum and room of its selected slot.
Source: `04-calculus.tex:197–209,557–615,623–652`. -/
theorem analytic_operand_positive_at_slot (P : (CurrentState.initial Y B).Change) {s : ℕ} {g : ComplexSpace s → ℂ}
    {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (P.next.count + 1))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain)
    (i : Fin s) (atom : FrameAtom (P.next.cores 0)) (same : atom.core = P.next.cores (atSlot i))
    (room : (P.next.cores 0).realDomain ⊆ atom.core.realDomain)
    (datum : PacketData (P.next.cores (atSlot i))) : (P.next.field (atSlot i)).Positive := by
  obtain ⟨-, -, -, -, bounded, -⟩ := wf
  exact analytic_operand_positive_on_tail P.next.regime P.points (P.next.field (atSlot i)) atom same
    room datum (bounded i) (hv i)

/-- **The operands of an analytic operation are positive.** At a change of the stage whose fields are listed on the
context, the fields at the slots of the arguments of an admitted analytic operation, with the values of the
arguments on their real rooms, are positive. -/
theorem analytic_operands_positive (P : (CurrentState.initial Y B).Change)
    (listed : JointGrowth.Listed (P.next.cores 0) P.next.cores) {s : ℕ} {g : ComplexSpace s → ℂ}
    {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (P.next.count + 1))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain)
    (i : Fin s) : (P.next.field (atSlot i)).Positive := by
  obtain ⟨_, Z, index, same, room, D, -, -⟩ := listed
  exact analytic_operand_positive_at_slot P wf atSlot hv i (Z (index (atSlot i))) (same (atSlot i))
    (room (index (atSlot i))) (same (atSlot i) ▸ D (index (atSlot i)))

/-- The tuple read by the analytic rule selects the same cores as the formula slots. Its members
have positive trees, as required for their terminal transition estimates. -/
theorem analytic_jointOperands_positive (P : (CurrentState.initial Y B).Change)
    {t s : ℕ} {Z : Fin t → FrameAtom (P.next.cores 0)} (joint : JointGrowth.JointLaw (P.next.cores 0) Z)
    (index : Fin (P.next.count + 1) → Fin t) (same : ∀ i, (Z (index i)).core = P.next.cores i)
    (rooms : ∀ i, (P.next.cores 0).realDomain ⊆ (Z i).core.realDomain)
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (P.next.count + 1))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain) :
    let operands := CanonicalList.jointOperands joint (index ∘ atSlot)
    operands.core = P.next.cores ∘ atSlot ∧ ∀ e, (operands.core e).tree.array.IsPositive := by
  refine ⟨funext fun e => same (atSlot e), fun e => ?_⟩
  have listed : JointGrowth.Listed (P.next.cores 0) P.next.cores := ⟨t, Z, index, same, rooms, joint⟩
  change (Z (index (atSlot e))).core.tree.array.IsPositive
  rw [same (atSlot e)]
  exact analytic_operands_positive P listed wf atSlot hv e

/-- Along the selected tail the limits of the positive operands agree
with the zero coefficients at the original base.
Source `04-calculus.tex:197–209,557–615,623–652`. -/
theorem analytic_operand_limits_mem_on_tail {s t : ℕ}
    (fields : Fin (t + 1) → RealPacketField Tag F n b) (current : PacketRegimeWitness (fields 0).core)
    {skipped : ℕ} (anchors : ∀ q, current.point q = B.point (q + skipped))
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (t + 1))
    (hv : ∀ i, EqOn (fields (atSlot i)).value (value Y (args i)) (fields (atSlot i)).core.realDomain)
    (atoms : Fin s → FrameAtom (fields 0).core) (same : ∀ i, (atoms i).core = (fields (atSlot i)).core)
    (room : ∀ i, (fields 0).core.realDomain ⊆ (atoms i).core.realDomain)
    (laws : ∀ i, ComplexDatumLaw (fields (atSlot i)).core) (positive : ∀ i, (fields (atSlot i)).Positive) :
    (fun i => ((fields (atSlot i)).core.coefficient true 0).value (fun j => (b j : ℂ))) ∈ U := by
  obtain ⟨-, -, -, -, -, target, inU, limit⟩ := wf
  have advance : StrictMono (fun q : ℕ => q + skipped) := fun _ _ h => Nat.add_lt_add_right h _
  have agrees (i : Fin s) : (((fields (atSlot i)).core).coefficient true 0).value (fun j => (b j : ℂ)) = target i := by
    let X := fields (atSlot i)
    let atom := atoms i
    have sameCore : atom.core = X.core := same i
    have inside : (fields 0).core.realDomain ⊆ X.core.realDomain := sameCore ▸ room i
    let W := regimeOfShared (fields 0).core X.core current
      (sameCore ▸ atom.logarithm_frame) (sameCore ▸ atom.background_frame)
      (fun q => congrFun (sameCore ▸ atom.realLift_frame) (current.point q))
      (fun q => inside (current.admissible q))
    obtain ⟨L⟩ := limit_of_positive X (laws i) (positive i)
    have coefficient : (L.value b : ℂ) = (X.core.coefficient true 0).value (fun j => (b j : ℂ)) := by
      have h := congrArg Germ.value ((X.core.coefficient true 0).coefficient_germ)
      have atZero := h.trans (congrArg (fun ν : Retest.FlagExponent m =>
        (((X.core.tree.array true).coeff ν : Germ (𝓝 b) ℂ)).value) (exponentOfCoordinates_zero m))
      rw [L.zero_coefficient true] at atZero
      exact atZero.symm
    have slotLimit := Complex.continuous_ofReal.continuousAt.tendsto.comp (L.tendsto_regime_value W)
    rw [coefficient] at slotLimit
    have formulaLimit := ((continuous_apply i).continuousAt.tendsto.comp limit).comp advance.tendsto_atTop
    apply tendsto_nhds_unique slotLimit
    exact formulaLimit.congr fun q => by
      change (value Y (args i) (B.point (q + skipped)) : ℂ) = (X.value (current.point q) : ℂ)
      rw [← anchors q, hv i (inside (current.admissible q))]
  exact (funext agrees).symm ▸ inU

/-- The zero coefficients of the positive operands give the limiting tuple
using their complex data and the regime of the common frame.
Source: `04-calculus.tex:197–209,557–615,623–652`. -/
theorem analytic_operand_limits_mem_of_data (P : (CurrentState.initial Y B).Change) {s : ℕ} {g : ComplexSpace s → ℂ}
    {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (P.next.count + 1))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain)
    (atoms : Fin s → FrameAtom (P.next.cores 0)) (same : ∀ i, (atoms i).core = P.next.cores (atSlot i))
    (room : ∀ i, (P.next.cores 0).realDomain ⊆ (atoms i).core.realDomain)
    (laws : ∀ i, ComplexDatumLaw (P.next.cores (atSlot i))) (positive : ∀ i, (P.next.field (atSlot i)).Positive) :
    (fun i => ((P.next.cores (atSlot i)).coefficient true 0).value (fun j => (b j : ℂ))) ∈ U := by
  exact analytic_operand_limits_mem_on_tail P.next.field P.next.regime P.points wf atSlot hv atoms same room laws positive

/-- The limiting tuple in the formation condition is the tuple of the actual zero coefficients at the selected
argument slots. The regime of the common frame reads each positive argument on its own packet. -/
theorem analytic_operand_limits_mem (P : (CurrentState.initial Y B).Change)
    (listed : JointGrowth.Listed (P.next.cores 0) P.next.cores) {s : ℕ} {g : ComplexSpace s → ℂ}
    {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (P.next.count + 1))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain) :
    (fun i => ((P.next.cores (atSlot i)).coefficient true 0).value (fun j => (b j : ℂ))) ∈ U := by
  have positive := analytic_operands_positive P listed wf atSlot hv
  have laws (i : Fin s) := listed.complex (atSlot i)
  obtain ⟨_, Z, index, same, room, _⟩ := listed
  exact analytic_operand_limits_mem_of_data P wf atSlot hv (fun i => Z (index (atSlot i)))
    (fun i => same (atSlot i)) (fun i => room (index (atSlot i))) laws positive

end PacketFormula

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.positive_of_frameAtom_bound
#print axioms Hilbert16.CleanRoom.PacketFormula.analytic_operands_positive
#print axioms Hilbert16.CleanRoom.PacketFormula.analytic_jointOperands_positive
#print axioms Hilbert16.CleanRoom.PacketFormula.analytic_operand_limits_mem

#print axioms Hilbert16.CleanRoom.PacketFormula.analytic_operand_positive_on_tail
#print axioms Hilbert16.CleanRoom.PacketFormula.analytic_operand_limits_mem_on_tail
