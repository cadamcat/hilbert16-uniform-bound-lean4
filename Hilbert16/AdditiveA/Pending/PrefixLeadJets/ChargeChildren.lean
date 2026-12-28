import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.PrefactorShiftLead
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The charges with prefactors are retained children at the lead -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At the outer leading node, after the zero prefix, every charge `n'` with a prefactor gives the
retained child exponent `n' A₀`.

Proof sketch: `additiveTree` is `supportPacketTree` (`ChargeChart.lean:1384`,
`OneRateLayers/FlagAtlas.lean:47`), whose children are `PacketDesign.supportNext (support ∪ shifts) j 0`
(`PacketDesign/ProductTree.lean:22`): exhibit `ν := boundedPrefactorShift hmodel X G n' π.2.1 δ`
(ordinary inner clock) or `largePrefactorShift hmodel X G r0 n' π γ δ` (primary inner clock, `cases` on
`G.clockExpression 0`) with `π ∈ X.prefactors word sign n'` (`hn`) and `γ, δ := fun _ => none`.
`exponentOfCoordinates m ν ∈ additivePrefactorShifts` (first resp. third set,
`PrefixShifts.lean:3863`), hence `∈ additivePrefactorShifts + additiveGeomShifts` (`Set.add_mem_add`
with `0 ∈ additiveGeomShifts`, `AddSubmonoid.zero_mem`, `add_zero`), hence in `additivePrefixShifts`
(`Set.mem_union_right`) = `(additivePrefixData_mk …).shifts`. `PacketLabel.takePrefix ν j = 0` and
`ν j = n' A₀` by `prefactorShift_le_lead` (`PrefactorShiftLead.lean`, `hji`).
Source: `06-additive.tex:1420–1430`; `03-separation.tex:62–76`. -/
theorem charge_mem_children_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {j : Fin m} (hji : j = additiveOuterLeadNode hmodel G) (n' : ℕ)
    (hn : (X.prefactors word sign n').Nonempty) :
    (n' : ℝ) * additiveOuterLeadCoeff hmodel G ∈
      (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children sign j 0 := by
  obtain ⟨π, hπ⟩ := hn
  subst hji
  -- the bounded prefactor shift of `π`, with no logarithmic choices
  set δ : Fin π.2.2.2 → Option (Fin m) := fun _ => none
  set ν : Space m := boundedPrefactorShift hmodel X G n' π.2.1 δ
  have hA : exponentOfCoordinates m ν ∈ additivePrefactorShifts hmodel X G word :=
    Or.inl (Or.inl ⟨sign, n', π, δ, hπ, rfl⟩)
  have hzero : (0 : Retest.FlagExponent m) ∈ additiveGeomShifts hmodel X G := by
    unfold additiveGeomShifts
    exact (AddSubmonoid.closure _).zero_mem
  have hB : exponentOfCoordinates m ν ∈ additivePrefixShifts hmodel X G word := by
    have h := Set.add_mem_add hA hzero
    rw [add_zero] at h
    exact Set.mem_union_right _ h
  unfold additiveTree supportPacketTree
  dsimp only [additivePrefixData_mk]
  unfold PacketDesign.supportNext
  rw [Set.mem_ofPred_eq]
  refine ⟨ν, Set.mem_union_right _ hB, ?_, ?_⟩
  · funext t
    have hlt : (⟨t.val, lt_trans t.isLt (additiveOuterLeadNode hmodel G).isLt⟩ : Fin m)
        < additiveOuterLeadNode hmodel G :=
      Fin.lt_def.mpr t.isLt
    have h := (prefactorShift_le_lead hmodel X G n' hlt.le).1 π.2.1 π.2.2.2 δ
    rw [ite_eq_right hlt.ne] at h
    exact h
  · have h := (prefactorShift_le_lead hmodel X G n'
      (le_refl (additiveOuterLeadNode hmodel G))).1 π.2.1 π.2.2.2 δ
    rw [ite_eq_left rfl] at h
    exact h

end Hilbert16.AdditiveA
