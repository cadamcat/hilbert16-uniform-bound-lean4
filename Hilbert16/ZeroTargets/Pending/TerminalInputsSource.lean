import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalInputsBoundaryError
import Hilbert16.ZeroTargets.Pending.TerminalInputsCollarBound
import Hilbert16.ZeroTargets.Pending.TerminalInputsCovering
import Hilbert16.ZeroTargets.Pending.TerminalInputsDefect
import Hilbert16.ZeroTargets.Pending.TerminalInputsInnerBound
import Hilbert16.ZeroTargets.Pending.TerminalInputsIsolationCons
import Hilbert16.ZeroTargets.Pending.TerminalInputsIsolationNil
import Hilbert16.ZeroTargets.Pending.TerminalInputsSources
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalIsolation
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The terminal source from explicit inputs

The terminal source of a selected prefix built from explicit inputs, with its left edge, constant,
precision and narrowing given by the inputs' definitions.
Source: 03-separation.tex:435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

namespace TerminalSourceInputs

variable {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ}
  {last : p.val + 1 = m}

/-- The terminal source of a selected prefix with explicit left edge, constant, precision and narrowing.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem exists_terminalIsolationSource_of_inputs (I : TerminalSourceInputs G a last)
    (earlier : EarlierTerminalZero G a) :
    ∃ src : TerminalIsolationSource G a last earlier,
      src.lastFree = I.lastFree ∧ src.narrowing = I.windowNarrowing ∧ src.left = I.fieldLeft ∧
        src.constant = I.fieldConstant ∧ src.precision = I.sourcePrecision := by
  obtain ⟨src, hsrc⟩ := I.exists_newSources
  have hsrc_defect : ∀ sign q z,
      (src sign q).value z = ((G.coupled.packet () sign).source q).value z * I.normalizer z := by
    intro sign q z
    have hval : (src sign q).value z = I.normalizer z * (I.oldSource sign q).value z :=
      congrFun (hsrc sign q).2.1 z
    rw [hval]
    change I.normalizer z * ((G.coupled.packet () sign).source q).value z =
      ((G.coupled.packet () sign).source q).value z * I.normalizer z
    exact mul_comm _ _
  have hBounded : ∀ sign z, z ∈ terminalCoupledDomain I.narrowing.geometry sign p →
      I.fieldLeft < z.re → ‖I.value sign z‖ ≤ I.fieldConstant := by
    intro sign z hz hzleft
    by_cases hcol : z ∈ (I.narrowing.geometry.room sign p).collar
    · exact (I.collar_bound sign z hcol (I.leftEdge_le_fieldLeft.trans_lt hzleft)).trans
        I.collar_le_fieldConstant
    · have hmemN := terminal_noncollar_mem_innerGood I.narrowing.geometry p hz hcol
      have hmem : z ∈ Hilbert16.Separation.innerGoodDomain G.test.geometry p := by
        refine ⟨?_, ?_⟩
        · simpa [TerminalSourceInputs.narrowing, terminalNarrowing, terminalNarrowGeometry] using hmemN.1
        · intro s
          have hgoodEq : (I.narrowing.geometry.room s p).good z.re =
              (G.test.geometry.room s p).good z.re := by
            change (terminalNarrowRoom G.test.geometry p s p).good z.re = _
            exact congrFun (terminalNarrowRoom_good G.test.geometry p s p) z.re
          have hlt := hmemN.2 s
          rw [hgoodEq] at hlt
          simpa [Hilbert16.Separation.innerGoodDomain, mem_ofPred_eq] using hlt
      have hzc : z ∈ coupledDomain G.test.geometry sign p := I.narrowing.coupled_subset sign hz.1
      have hval : I.value sign z =
          Hilbert16.Separation.fullCoupledValue G.coupled () z * I.normalizer z := by
        change (G.coupled.packet () sign).value z * I.normalizer z = _
        rw [Hilbert16.Separation.fullCoupledValue_eqOn G.control () sign hzc]
      have hinner := I.inner_bound z hmem hzleft
      rw [hval]
      exact hinner.trans (by unfold fieldConstant; exact le_max_right _ _)
  refine ⟨{
    lastFree := I.lastFree
    last_free := I.last_free
    narrowing := I.windowNarrowing
    domain_open := I.covering.1
    normalizer := I.normalizer
    normalizer_formula := fun z => rfl
    normalizer_holomorphic := I.covering.2.1
    value := I.value
    value_formula := fun sign z => rfl
    smooth := I.covering.2.2.1
    left := I.fieldLeft
    left_after_start := I.covering.2.2.2.1
    ready_forward := I.covering.2.2.2.2.1
    ray_covered := I.covering.2.2.2.2.2.1
    boundary_covered := I.covering.2.2.2.2.2.2
    coefficient_room := I.coefficient_room
    earlier_room := I.earlier_room
    constant := I.fieldConstant
    constant_positive := I.terminalConstant_pos.trans_le I.terminalConstant_le_fieldConstant
    precision := I.sourcePrecision
    precision_positive := I.sourcePrecision_pos
    bounded := fun sign z hz => hBounded sign z ((I.windowDomain sign).subset hz).1
    evaluation := fun sign => (I.evaluation sign).restrict fun z hz =>
      ⟨(I.windowCollar hz).1, I.inWindow_of_leftEdge
        (I.leftEdge_le_fieldLeft.trans (I.windowCollar hz).2.le)⟩
    isolation := by
      intro sign word hword z hz hzleft
      have hzleftEdge : I.leftEdge < z.re := I.leftEdge_le_fieldLeft.trans_lt hzleft
      by_cases hnil : word = []
      · exact (I.isolation_nil sign word hword hnil z (I.windowCollar hz).1 hzleftEdge).trans
          (mul_le_mul_of_nonneg_right I.terminalConstant_le_fieldConstant (Real.exp_pos _).le)
      · exact (I.isolation_cons sign word hword hnil z (I.windowCollar hz).1 hzleftEdge).trans
          (mul_le_mul_of_nonneg_right I.terminalConstant_le_fieldConstant (Real.exp_pos _).le)
    boundary_error := I.boundary_error
    source := src
    source_value := by
      intro sign q z
      rw [congrFun (hsrc sign q).2.1 z]
      change I.normalizer z * ((G.coupled.packet () sign).source q).value z =
        ((G.coupled.packet () sign).source q).value z * I.normalizer z
      exact mul_comm _ _
    source_mechanism := by
      intro sign q
      exact (hsrc sign q).1
    source_cost := by
      intro sign q
      exact (hsrc sign q).2.2.1
    source_precision := by
      intro sign q
      rw [(hsrc sign q).2.2.2.1]
    source_prefactor := by
      intro sign q
      calc
        (src sign q).prefactor = (I.oldSource sign q).prefactor * Real.exp I.sourceFactor :=
          (hsrc sign q).2.2.2.2
        _ = ((G.coupled.packet () sign).source q).prefactor * Real.exp I.sourceFactor := rfl
        _ ≤ G.coupled.commonBound * Real.exp I.sourceFactor :=
          mul_le_mul_of_nonneg_right (G.coupled.source_prefactor () sign q) (Real.exp_pos _).le
        _ ≤ I.terminalConstant := I.commonBound_le_terminalConstant
        _ ≤ I.fieldConstant := I.terminalConstant_le_fieldConstant
    exact_defect := by
      intro sign z hz hzleft
      exact I.exact_defect src hsrc_defect sign z ((I.windowDomain sign).subset hz).1 hzleft
  }, rfl, rfl, rfl, rfl, rfl⟩

end TerminalSourceInputs

end Hilbert16.ZeroTargets
